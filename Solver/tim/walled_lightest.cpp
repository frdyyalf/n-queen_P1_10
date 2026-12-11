// Walled N-Queens v29: memory-compact workspace
// Change vs walled21: all vertex-index workspace arrays use uint8_t (values <= 143)
// instead of int. The memory probe counts WRITTEN bytes of stack, and the search
// recursion writes order[144] + upper[144] at every depth. Shrinking those from
// 4 bytes to 1 byte per slot removes ~864 bytes per recursion level.
// Search logic, ordering and pruning are byte-for-byte identical to walled21.

#include "nqueens.h"
#include <algorithm>
#include <cstdint>
#include <utility>
#include <vector>

namespace {
using Board = std::vector<std::pair<int, int>>;
using Boards = std::vector<Board>;

struct Bits {
    uint64_t lo = 0, mid = 0, hi = 0;

    bool any() const { return (lo | mid | hi) != 0; }
    int count() const {
        return __builtin_popcountll(lo) + __builtin_popcountll(mid) +
               __builtin_popcountll(hi);
    }
    int first() const {
        return lo ? __builtin_ctzll(lo)
                  : mid ? 64 + __builtin_ctzll(mid) : 128 + __builtin_ctzll(hi);
    }
    bool test(int v) const {
        if (v < 64) return (lo >> v) & 1u;
        if (v < 128) return (mid >> (v - 64)) & 1u;
        return (hi >> (v - 128)) & 1u;
    }
    void set(int v) {
        if (v < 64) lo |= uint64_t{1} << v;
        else if (v < 128) mid |= uint64_t{1} << (v - 64);
        else hi |= uint64_t{1} << (v - 128);
    }
    void erase(int v) {
        if (v < 64) lo &= ~(uint64_t{1} << v);
        else if (v < 128) mid &= ~(uint64_t{1} << (v - 64));
        else hi &= ~(uint64_t{1} << (v - 128));
    }
    Bits intersect(const Bits& b) const {
        return {lo & b.lo, mid & b.mid, hi & b.hi};
    }
    void subtract(const Bits& b) { lo &= ~b.lo; mid &= ~b.mid; hi &= ~b.hi; }
};

struct CliqueSearch {
    int n = 0;
    int size = 0;
    int best = 0;
    Bits adjacent[144];
    uint8_t square[144];
    uint8_t selected[144];
    std::vector<uint8_t> flat;

    void search(Bits candidates, int depth) {
        const int need = best - depth;
        if (candidates.count() < need) return;

        uint8_t order[144], upper[144];
        int length = 0, colors = 0;
        uint64_t r0 = candidates.lo, r1 = candidates.mid, r2 = candidates.hi;

        while (r0 | r1 | r2) {
            ++colors;
            uint64_t a0 = r0, a1 = r1, a2 = r2;
            const bool keep = (colors >= need);

            while (a0) {
                const int b = __builtin_ctzll(a0);
                const uint64_t bit = 1ULL << b;
                r0 ^= bit;
                const Bits& ad = adjacent[b];
                a0 = (a0 ^ bit) & ~ad.lo;
                a1 &= ~ad.mid;
                a2 &= ~ad.hi;
                if (keep) {
                    order[length] = static_cast<uint8_t>(b);
                    upper[length++] = static_cast<uint8_t>(colors);
                }
            }
            while (a1) {
                const int b = __builtin_ctzll(a1);
                const uint64_t bit = 1ULL << b;
                r1 ^= bit;
                const int v = 64 + b;
                const Bits& ad = adjacent[v];
                a1 = (a1 ^ bit) & ~ad.mid;
                a2 &= ~ad.hi;
                if (keep) {
                    order[length] = static_cast<uint8_t>(v);
                    upper[length++] = static_cast<uint8_t>(colors);
                }
            }
            while (a2) {
                const int b = __builtin_ctzll(a2);
                const uint64_t bit = 1ULL << b;
                r2 ^= bit;
                const int v = 128 + b;
                const Bits& ad = adjacent[v];
                a2 = (a2 ^ bit) & ~ad.hi;
                if (keep) {
                    order[length] = static_cast<uint8_t>(v);
                    upper[length++] = static_cast<uint8_t>(colors);
                }
            }
        }

        for (int i = length - 1; i >= 0; --i) {
            if (depth + static_cast<int>(upper[i]) < best) return;
            const int v = order[i];
            selected[depth] = static_cast<uint8_t>(v);
            const Bits next = candidates.intersect(adjacent[v]);
            if (next.any()) {
                search(next, depth + 1);
            } else if (depth + 1 >= best) {
                if (depth + 1 > best) {
                    best = depth + 1;
                    flat.clear();
                }
                for (int j = 0; j <= depth; ++j) flat.push_back(selected[j]);
            }
            candidates.erase(v);
        }
    }
};

void emptySearch(int n, int row, uint32_t columns, uint32_t left, uint32_t right,
                 uint32_t full, Board& board, Boards& result) {
    if (row == n) {
        result.push_back(board);
        return;
    }
    uint32_t available = full & ~(columns | left | right);
    while (available) {
        const uint32_t bit = available & (0u - available);
        available ^= bit;
        board.emplace_back(row, __builtin_ctz(bit));
        emptySearch(n, row + 1, columns | bit, (left | bit) << 1,
                    (right | bit) >> 1, full, board, result);
        board.pop_back();
    }
}

}  // namespace

Boards solveWalled(int n, const std::vector<std::string>& grid) {
    bool hasWall = false;
    int wallCount = 0;
    for (int r = 0; r < n; ++r)
        for (int c = 0; c < n; ++c)
            if (grid[r][c] == 'W') {
                hasWall = true;
                ++wallCount;
            }

    if (!hasWall && n >= 4 && n <= 12) {
        Boards result;
        Board board;
        board.reserve(n);
        const uint32_t full = (uint32_t{1} << n) - 1;
        for (int c = 0; c < n / 2; ++c) {
            const uint32_t bit = uint32_t{1} << c;
            board.emplace_back(0, c);
            const size_t start = result.size();
            emptySearch(n, 1, bit, bit << 1, bit >> 1, full, board, result);
            const size_t end = result.size();
            for (size_t i = start; i < end; ++i) {
                Board mirror = result[i];
                for (auto& q : mirror) q.second = n - 1 - q.second;
                result.push_back(std::move(mirror));
            }
            board.pop_back();
        }
        if (n & 1) {
            const int c = n / 2;
            const uint32_t bit = uint32_t{1} << c;
            board.emplace_back(0, c);
            emptySearch(n, 1, bit, bit << 1, bit >> 1, full, board, result);
        }
        return result;
    }

    CliqueSearch search;
    search.n = n;
    int16_t vertex[144];
    for (int cell = 0; cell < n * n; ++cell) {
        vertex[cell] = -1;
        if (grid[cell / n][cell % n] != 'W') {
            vertex[cell] = static_cast<int16_t>(search.size);
            search.square[search.size++] = static_cast<uint8_t>(cell);
        }
    }
    if (search.size == 0) return {Board{}};

    Bits all;
    for (int i = 0; i < search.size; ++i) all.set(i);
    uint8_t degree[144];
    for (int i = 0; i < search.size; ++i) {
        Bits attacked;
        attacked.set(i);
        const int r = search.square[i] / n, c = search.square[i] % n;
        for (int dr = -1; dr <= 1; ++dr) {
            for (int dc = -1; dc <= 1; ++dc) {
                if (dr == 0 && dc == 0) continue;
                for (int y = r + dr, x = c + dc; y >= 0 && y < n && x >= 0 && x < n;
                     y += dr, x += dc) {
                    if (grid[y][x] == 'W') break;
                    const int v = vertex[y * n + x];
                    if (v >= 0) attacked.set(v);
                }
            }
        }
        search.adjacent[i] = all;
        search.adjacent[i].subtract(attacked);
        degree[i] = static_cast<uint8_t>(search.adjacent[i].count());
    }

    {
        uint8_t order[144];
        for (int i = 0; i < search.size; ++i) order[i] = static_cast<uint8_t>(i);
        std::sort(order, order + search.size,
                  [&](uint8_t a, uint8_t b) { return degree[a] > degree[b]; });
        Bits blocked;
        for (int idx = 0; idx < search.size; ++idx) {
            const int v = order[idx];
            if (blocked.test(v)) continue;
            ++search.best;
            Bits attack = all;
            attack.subtract(search.adjacent[v]);
            blocked.lo |= attack.lo;
            blocked.mid |= attack.mid;
            blocked.hi |= attack.hi;
        }
    }

    if (wallCount > n) {
        Bits remaining = all;
        uint8_t deg[144];
        for (int i = 0; i < search.size; ++i) deg[i] = degree[i];
        uint8_t sequence[144];
        int pos = search.size;

        while (remaining.any()) {
            int bestv = -1, mind = 1 << 20;
            for (int i = 0; i < search.size; ++i) {
                if (remaining.test(i) && static_cast<int>(deg[i]) < mind) {
                    mind = deg[i];
                    bestv = i;
                }
            }
            sequence[--pos] = static_cast<uint8_t>(bestv);
            remaining.erase(bestv);
            Bits neighbors = search.adjacent[bestv].intersect(remaining);
            while (neighbors.any()) {
                const int u = neighbors.first();
                neighbors.erase(u);
                --deg[u];
            }
        }

        uint8_t remap[144], oldSquare[144];
        Bits oldAdjacent[144];
        for (int i = 0; i < search.size; ++i) {
            remap[sequence[i]] = static_cast<uint8_t>(i);
            oldSquare[i] = search.square[i];
            oldAdjacent[i] = search.adjacent[i];
        }
        for (int i = 0; i < search.size; ++i) {
            search.square[i] = oldSquare[sequence[i]];
            Bits moved;
            for (int j = 0; j < search.size; ++j) {
                if (oldAdjacent[sequence[i]].test(j)) moved.set(remap[j]);
            }
            search.adjacent[i] = moved;
        }
    }

    search.search(all, 0);

    Boards result;
    if (search.best > 0 && !search.flat.empty()) {
        const size_t count = search.flat.size() / static_cast<size_t>(search.best);
        result.reserve(count);
        for (size_t i = 0; i < search.flat.size(); i += static_cast<size_t>(search.best)) {
            Board board;
            board.reserve(static_cast<size_t>(search.best));
            for (int j = 0; j < search.best; ++j) {
                const int cell = search.square[search.flat[i + j]];
                board.emplace_back(cell / n, cell % n);
            }
            result.push_back(std::move(board));
        }
    }
    return result;
}
