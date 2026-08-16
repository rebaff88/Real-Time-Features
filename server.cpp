// ============================================================================
//  LiveRoom — a tiny, dependency-free C++ WebSocket server
//
//  Implements just enough of RFC 6455 (handshake + text framing) to power a
//  real-time chat room: live messages, live online-user count, live typing
//  indicators, and graceful handling of clients dropping/closing tabs.
//
//  No external libraries — SHA1 and Base64 are implemented inline so this
//  compiles anywhere with just a C++17 compiler and pthreads.
//
//  Build:  g++ -std=c++17 -O2 -pthread server.cpp -o liveroom
//  Run:    ./liveroom 9002
// ============================================================================

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

// ---------------------------------------------------------------------------
// SHA1 (public-domain style minimal implementation) — needed for the
// WebSocket handshake's Sec-WebSocket-Accept header.
// ---------------------------------------------------------------------------
namespace sha1impl {
struct SHA1 {
    uint32_t h[5] = {0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0};
    std::string buffer;
    uint64_t bitCount = 0;

    static uint32_t rol(uint32_t v, int b) { return (v << b) | (v >> (32 - b)); }

    void processBlock(const uint8_t* p) {
        uint32_t w[80];
        for (int i = 0; i < 16; i++)
            w[i] = (p[i * 4] << 24) | (p[i * 4 + 1] << 16) | (p[i * 4 + 2] << 8) | p[i * 4 + 3];
        for (int i = 16; i < 80; i++) w[i] = rol(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1);

        uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4];
        for (int i = 0; i < 80; i++) {
            uint32_t f, k;
            if (i < 20) { f = (b & c) | ((~b) & d); k = 0x5A827999; }
            else if (i < 40) { f = b ^ c ^ d; k = 0x6ED9EBA1; }
            else if (i < 60) { f = (b & c) | (b & d) | (c & d); k = 0x8F1BBCDC; }
            else { f = b ^ c ^ d; k = 0xCA62C1D6; }
            uint32_t temp = rol(a, 5) + f + e + k + w[i];
            e = d; d = c; c = rol(b, 30); b = a; a = temp;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e;
    }

    void update(const std::string& data) {
        buffer += data;
        bitCount += data.size() * 8;
        while (buffer.size() >= 64) {
            processBlock(reinterpret_cast<const uint8_t*>(buffer.data()));
            buffer.erase(0, 64);
        }
    }

    std::string finalize() {
        uint64_t bits = bitCount;
        buffer += static_cast<char>(0x80);
        while (buffer.size() % 64 != 56) buffer += static_cast<char>(0x00);
        for (int i = 7; i >= 0; i--) buffer += static_cast<char>((bits >> (i * 8)) & 0xFF);
        while (buffer.size() >= 64) {
            processBlock(reinterpret_cast<const uint8_t*>(buffer.data()));
            buffer.erase(0, 64);
        }
        std::string out(20, '\0');
        for (int i = 0; i < 5; i++) {
            out[i * 4] = static_cast<char>((h[i] >> 24) & 0xFF);
            out[i * 4 + 1] = static_cast<char>((h[i] >> 16) & 0xFF);
            out[i * 4 + 2] = static_cast<char>((h[i] >> 8) & 0xFF);
            out[i * 4 + 3] = static_cast<char>(h[i] & 0xFF);
        }
        return out;
    }
};
}  // namespace sha1impl

static std::string sha1(const std::string& input) {
    sha1impl::SHA1 ctx;
    ctx.update(input);
    return ctx.finalize();
}

static std::string base64Encode(const std::string& in) {
    static const char* tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    std::string out;
    int val = 0, bits = -6;
    for (unsigned char c : in) {
        val = (val << 8) + c;
        bits += 8;
        while (bits >= 0) {
            out.push_back(tbl[(val >> bits) & 0x3F]);
            bits -= 6;
        }
    }
    if (bits > -6) out.push_back(tbl[((val << 8) >> (bits + 8)) & 0x3F]);
    while (out.size() % 4) out.push_back('=');
    return out;
}

// ---------------------------------------------------------------------------
// Tiny helpers: trim, HTTP header parsing, minimal JSON field extraction.
// We avoid pulling in a JSON library — messages are simple flat objects,
// so a small hand-rolled extractor is enough and keeps the server dependency-free.
// ---------------------------------------------------------------------------
static std::string trim(const std::string& s) {
    size_t a = s.find_first_not_of(" \t\r\n");
    if (a == std::string::npos) return "";
    size_t b = s.find_last_not_of(" \t\r\n");
    return s.substr(a, b - a + 1);
}

static std::string jsonEscape(const std::string& s) {
    std::string out;
    out.reserve(s.size());
    for (char c : s) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': break;
            default: out += c;
        }
    }
    return out;
}

// Extract the string value of "key":"value" from a flat JSON object.
static std::string jsonField(const std::string& json, const std::string& key) {
    std::string needle = "\"" + key + "\"";
    size_t pos = json.find(needle);
    if (pos == std::string::npos) return "";
    pos = json.find(':', pos);
    if (pos == std::string::npos) return "";
    pos = json.find('"', pos);
    if (pos == std::string::npos) return "";
    size_t end = pos + 1;
    std::string out;
    while (end < json.size() && json[end] != '"') {
        if (json[end] == '\\' && end + 1 < json.size()) {
            out += json[end + 1];
            end += 2;
        } else {
            out += json[end];
            end++;
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// WebSocket frame encode/decode (text frames only — sufficient for this app)
// ---------------------------------------------------------------------------
static std::string encodeFrame(const std::string& payload) {
    std::string frame;
    frame.push_back(static_cast<char>(0x81));  // FIN + text opcode
    size_t len = payload.size();
    if (len < 126) {
        frame.push_back(static_cast<char>(len));
    } else if (len <= 0xFFFF) {
        frame.push_back(static_cast<char>(126));
        frame.push_back(static_cast<char>((len >> 8) & 0xFF));
        frame.push_back(static_cast<char>(len & 0xFF));
    } else {
        frame.push_back(static_cast<char>(127));
        for (int i = 7; i >= 0; i--) frame.push_back(static_cast<char>((len >> (i * 8)) & 0xFF));
    }
    frame += payload;
    return frame;
}

// Returns: 0 = ok text frame in `out`, 1 = close frame, -1 = need more / error
static int decodeFrame(const std::vector<uint8_t>& buf, std::string& out, size_t& consumed) {
    if (buf.size() < 2) return -1;
    uint8_t b0 = buf[0], b1 = buf[1];
    int opcode = b0 & 0x0F;
    bool masked = (b1 & 0x80) != 0;
    uint64_t len = b1 & 0x7F;
    size_t pos = 2;
    if (len == 126) {
        if (buf.size() < 4) return -1;
        len = (buf[2] << 8) | buf[3];
        pos = 4;
    } else if (len == 127) {
        if (buf.size() < 10) return -1;
        len = 0;
        for (int i = 0; i < 8; i++) len = (len << 8) | buf[2 + i];
        pos = 10;
    }
    uint8_t maskKey[4] = {0, 0, 0, 0};
    if (masked) {
        if (buf.size() < pos + 4) return -1;
        for (int i = 0; i < 4; i++) maskKey[i] = buf[pos + i];
        pos += 4;
    }
    if (buf.size() < pos + len) return -1;
    out.resize(len);
    for (uint64_t i = 0; i < len; i++)
        out[i] = static_cast<char>(masked ? (buf[pos + i] ^ maskKey[i % 4]) : buf[pos + i]);
    consumed = pos + len;
    if (opcode == 0x8) return 1;   // close
    if (opcode == 0x1 || opcode == 0x0) return 0;  // text / continuation
    if (opcode == 0x9) return 2;   // ping (caller can ignore/pong)
    return -2;  // unsupported opcode (binary etc) — ignore
}

// ---------------------------------------------------------------------------
// Client registry
// ---------------------------------------------------------------------------
struct Client {
    int fd;
    std::string name;
    std::string color;
};

static std::mutex g_clientsMutex;
static std::unordered_map<int, Client> g_clients;

static const char* PALETTE[] = {"#F87171", "#FB923C", "#FBBF24", "#34D399",
                                 "#22D3EE", "#60A5FA", "#A78BFA", "#F472B6"};

static bool sendRaw(int fd, const std::string& frame) {
    size_t sent = 0;
    while (sent < frame.size()) {
        ssize_t n = send(fd, frame.data() + sent, frame.size() - sent, MSG_NOSIGNAL);
        if (n <= 0) return false;
        sent += static_cast<size_t>(n);
    }
    return true;
}

// Broadcast a JSON payload to every connected client. Any client whose send
// fails (dropped connection) is collected and removed after the loop so we
// never crash the server or leave the client list in an inconsistent state.
static void broadcast(const std::string& json) {
    std::string frame = encodeFrame(json);
    std::vector<int> dead;
    {
        std::lock_guard<std::mutex> lock(g_clientsMutex);
        for (auto& [fd, client] : g_clients) {
            if (!sendRaw(fd, frame)) dead.push_back(fd);
        }
        for (int fd : dead) g_clients.erase(fd);
    }
    for (int fd : dead) close(fd);
}

// Builds the presence JSON under the lock, releases it, then broadcasts —
// avoids any recursive-locking / deadlock risk with broadcast().
static void announcePresence() {
    std::string json;
    {
        std::lock_guard<std::mutex> lock(g_clientsMutex);
        std::ostringstream oss;
        oss << "{\"type\":\"presence\",\"count\":" << g_clients.size() << ",\"users\":[";
        bool first = true;
        for (auto& [fd, c] : g_clients) {
            if (!first) oss << ",";
            first = false;
            oss << "{\"name\":\"" << jsonEscape(c.name) << "\",\"color\":\"" << c.color << "\"}";
        }
        oss << "]}";
        json = oss.str();
    }
    broadcast(json);
}

// ---------------------------------------------------------------------------
// Per-client handler thread
// ---------------------------------------------------------------------------
static void handleClient(int fd) {
    // --- 1. Read HTTP request headers until blank line ---
    std::string req;
    char tmp[4096];
    while (req.find("\r\n\r\n") == std::string::npos) {
        ssize_t n = recv(fd, tmp, sizeof(tmp), 0);
        if (n <= 0) { close(fd); return; }
        req.append(tmp, n);
        if (req.size() > 16384) { close(fd); return; }  // guard against garbage input
    }

    // --- 2. Extract Sec-WebSocket-Key ---
    std::string key;
    {
        std::istringstream iss(req);
        std::string line;
        while (std::getline(iss, line)) {
            if (line.find("Sec-WebSocket-Key:") != std::string::npos) {
                key = trim(line.substr(line.find(':') + 1));
            }
        }
    }
    if (key.empty()) { close(fd); return; }  // not a valid WS handshake

    // --- 3. Compute accept key and respond with HTTP 101 ---
    std::string accept = base64Encode(sha1(key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"));
    std::ostringstream resp;
    resp << "HTTP/1.1 101 Switching Protocols\r\n"
         << "Upgrade: websocket\r\n"
         << "Connection: Upgrade\r\n"
         << "Sec-WebSocket-Accept: " << accept << "\r\n\r\n";
    if (!sendRaw(fd, resp.str())) { close(fd); return; }

    // --- 4. Register client with a friendly default name ---
    std::string color = PALETTE[fd % 8];
    {
        std::lock_guard<std::mutex> lock(g_clientsMutex);
        g_clients[fd] = Client{fd, "Guest-" + std::to_string(fd), color};
    }
    announcePresence();

    // --- 5. Read loop ---
    std::vector<uint8_t> buf;
    uint8_t chunk[4096];
    while (true) {
        ssize_t n = recv(fd, chunk, sizeof(chunk), 0);
        if (n <= 0) break;  // client closed or connection dropped
        buf.insert(buf.end(), chunk, chunk + n);

        // A single recv() can contain multiple frames (or a partial one);
        // drain everything currently available.
        while (true) {
            std::string payload;
            size_t consumed = 0;
            int r = decodeFrame(buf, payload, consumed);
            if (r == -1) break;  // need more bytes
            buf.erase(buf.begin(), buf.begin() + consumed);
            if (r == 1) goto disconnect;  // close frame
            if (r == 2 || r == -2) continue;  // ping/unsupported — ignore

            std::string type = jsonField(payload, "type");
            if (type == "setName") {
                std::string name = trim(jsonField(payload, "name"));
                if (name.empty()) name = "Guest-" + std::to_string(fd);
                if (name.size() > 24) name = name.substr(0, 24);
                {
                    std::lock_guard<std::mutex> lock(g_clientsMutex);
                    g_clients[fd].name = name;
                }
                announcePresence();
            } else if (type == "chat") {
                std::string text = jsonField(payload, "text");
                if (text.empty()) continue;
                if (text.size() > 500) text = text.substr(0, 500);
                std::string name, color2;
                {
                    std::lock_guard<std::mutex> lock(g_clientsMutex);
                    name = g_clients[fd].name;
                    color2 = g_clients[fd].color;
                }
                std::ostringstream oss;
                oss << "{\"type\":\"chat\",\"name\":\"" << jsonEscape(name)
                    << "\",\"color\":\"" << color2 << "\",\"text\":\"" << jsonEscape(text) << "\"}";
                broadcast(oss.str());
            } else if (type == "typing") {
                std::string name;
                {
                    std::lock_guard<std::mutex> lock(g_clientsMutex);
                    name = g_clients[fd].name;
                }
                broadcast("{\"type\":\"typing\",\"name\":\"" + jsonEscape(name) + "\"}");
            }
        }
    }

disconnect:
    {
        std::lock_guard<std::mutex> lock(g_clientsMutex);
        g_clients.erase(fd);
    }
    close(fd);
    announcePresence();
}

int main(int argc, char** argv) {
    int port = 9002;
    if (argc > 1) port = std::atoi(argv[1]);

    int server_fd = socket(AF_INET, SOCK_STREAM, 0);
    if (server_fd < 0) { perror("socket"); return 1; }

    int opt = 1;
    setsockopt(server_fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));

    sockaddr_in addr{};
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = INADDR_ANY;
    addr.sin_port = htons(port);

    if (bind(server_fd, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) < 0) {
        perror("bind");
        return 1;
    }
    if (listen(server_fd, 64) < 0) { perror("listen"); return 1; }

    std::cout << "LiveRoom WebSocket server listening on ws://0.0.0.0:" << port << "\n";

    while (true) {
        sockaddr_in client_addr{};
        socklen_t client_len = sizeof(client_addr);
        int client_fd = accept(server_fd, reinterpret_cast<sockaddr*>(&client_addr), &client_len);
        if (client_fd < 0) continue;
        std::thread(handleClient, client_fd).detach();
    }
    return 0;
}
