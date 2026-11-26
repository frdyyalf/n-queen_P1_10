// Walled case: walls block attacks, and the goal is the largest number of queens.
//
// A wall splits a row into stretches, and two queens can never share a stretch (nothing stands between them along the
// row). So one stretch holds at most one queen, and the board is searched stretch by stretch: give the stretch a queen
// on one of its cells that no queen attacks yet, or leave it empty.
//
// The cells a queen attacks are precomputed once per cell by casting the eight lines until a wall stops them, kept as
// bitmasks over the cells (144 bits, three 64-bit words). The search keeps one such mask of every cell attacked by the
// queens already placed, so a candidate cell costs one AND.
//
// Walls also cut the board into regions that cannot see each other, and two regions are independent: the largest board
// of the whole is the sum of the largest board of each region, and every combination of the regions' largest boards is a
// largest board of the whole. Each region is small, so the bound below bites early.
//
// Two passes per region: the first finds how many queens fit at most, pruning any branch that cannot beat the best
// count so far; the second walks the branches that can still reach that count and keeps every board that ends on it.
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

const int MAXN = 12;                 // the app offers the board sizes 4 to 12
const int MAXCELLS = MAXN * MAXN;     // 144 cells
const int MAXSEG = MAXN * MAXN;       // a board has at most one stretch per cell

using Board = std::vector<std::pair<int, int>>;

struct Search {
  int n;
  int cells;                  // n * n
  int segs;                   // how many stretches the walls leave
  int segStart[MAXSEG];       // a stretch is the cells segStart[s] ... segStart[s] + segLen[s] - 1 of its row
  int segLen[MAXSEG];
  std::uint64_t segMask[MAXSEG][3];   // the cells of the stretch, as bitmasks, so a stretch costs three ANDs
  std::uint64_t attack[MAXCELLS][3];  // the cells a queen on that cell attacks

  int parent[MAXCELLS];       // union-find over the cells that can see each other
  int groupSegs[MAXSEG];      // the stretches, grouped by region: region c owns groupSegs[groupFirst[c] ...]
  int groupFirst[MAXCELLS + 1];
  int groups;

  int best;                   // the largest number of queens the current region takes
  int path[MAXSEG];           // path[s] = the cell the queen of stretch s stands on, or -1
  std::vector<Board>* out;    // where the current region's largest boards go

  int find(int x) {
    while (parent[x] != x) {
      parent[x] = parent[parent[x]];
      x = parent[x];
    }
    return x;
  }

  void unite(int a, int b) {
    a = find(a);
    b = find(b);
    if (a != b) parent[a] = b;
  }

  void build(const std::vector<std::string>& grid) {
    cells = n * n;
    segs = 0;
    for (int r = 0; r < n; ++r) {
      int c = 0;
      while (c < n) {
        if (grid[r][c] == 'W') {
          ++c;
          continue;
        }
        const int start = c;
        while (c < n && grid[r][c] != 'W') ++c;
        segStart[segs] = r * n + start;
        segLen[segs] = c - start;
        segMask[segs][0] = segMask[segs][1] = segMask[segs][2] = 0;
        for (int i = r * n + start; i < r * n + c; ++i) segMask[segs][i >> 6] |= std::uint64_t{1} << (i & 63);
        ++segs;
      }
    }

    static const int DR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    static const int DC[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
    for (int i = 0; i < cells; ++i) parent[i] = i;
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c) {
        const int cell = r * n + c;
        attack[cell][0] = attack[cell][1] = attack[cell][2] = 0;
        if (grid[r][c] == 'W') continue;
        for (int d = 0; d < 8; ++d) {  // walk the line until a wall or the border stops the attack
          int rr = r + DR[d];
          int cc = c + DC[d];
          while (rr >= 0 && rr < n && cc >= 0 && cc < n && grid[rr][cc] != 'W') {
            const int other = rr * n + cc;
            attack[cell][other >> 6] |= std::uint64_t{1} << (other & 63);
            unite(cell, other);
            rr += DR[d];
            cc += DC[d];
          }
        }
      }
  }

  // Number the regions and lay the stretches out by region, so that a region is a range of groupSegs[].
  void groupByRegion() {
    int label[MAXCELLS];
    groups = 0;
    for (int cell = 0; cell < cells; ++cell) label[cell] = -1;
    for (int cell = 0; cell < cells; ++cell) {
      const int root = find(cell);
      if (label[root] < 0) label[root] = groups++;
      label[cell] = label[root];
    }
    for (int g = 0; g <= groups; ++g) groupFirst[g] = 0;
    for (int s = 0; s < segs; ++s) ++groupFirst[label[segStart[s]] + 1];
    for (int g = 0; g < groups; ++g) groupFirst[g + 1] += groupFirst[g];
    int at[MAXCELLS + 1];
    for (int g = 0; g <= groups; ++g) at[g] = groupFirst[g];
    for (int s = 0; s < segs; ++s) groupSegs[at[label[segStart[s]]]++] = s;
  }

  void countPass(int s, int end, std::uint64_t a0, std::uint64_t a1, std::uint64_t a2, int placed) {
    if (placed + (end - s) <= best) return;  // even a queen in every stretch left cannot beat the best
    if (s == end) {
      best = placed;
      return;
    }
    const int seg = groupSegs[s];
    const std::uint64_t free0 = segMask[seg][0] & ~a0;
    const std::uint64_t free1 = segMask[seg][1] & ~a1;
    const std::uint64_t free2 = segMask[seg][2] & ~a2;
    if (free0 | free1 | free2) {
      std::uint64_t bits[3] = {free0, free1, free2};
      for (int w = 0; w < 3; ++w)
        while (bits[w] != 0) {
          const std::uint64_t bit = bits[w] & (~bits[w] + 1);
          bits[w] ^= bit;
          const int i = (w << 6) + __builtin_ctzll(bit);
          countPass(s + 1, end, a0 | attack[i][0], a1 | attack[i][1], a2 | attack[i][2], placed + 1);
        }
    }
    countPass(s + 1, end, a0, a1, a2, placed);  // leaving the stretch empty
  }

  void collectPass(int s, int end, std::uint64_t a0, std::uint64_t a1, std::uint64_t a2, int placed) {
    if (placed + (end - s) < best) return;  // cannot reach the best count any more
    if (s == end) {
      if (placed != best) return;
      Board board;
      board.reserve(static_cast<std::size_t>(placed));
      for (int t = 0; t < end; ++t)
        if (path[groupSegs[t]] >= 0) {
          const int cell = path[groupSegs[t]];
          board.push_back(std::make_pair(cell / n, cell % n));
        }
      out->push_back(std::move(board));
      return;
    }
    const int seg = groupSegs[s];
    std::uint64_t bits[3] = {segMask[seg][0] & ~a0, segMask[seg][1] & ~a1, segMask[seg][2] & ~a2};
    for (int w = 0; w < 3; ++w)
      while (bits[w] != 0) {
        const std::uint64_t bit = bits[w] & (~bits[w] + 1);
        bits[w] ^= bit;
        const int i = (w << 6) + __builtin_ctzll(bit);
        path[seg] = i;
        collectPass(s + 1, end, a0 | attack[i][0], a1 | attack[i][1], a2 | attack[i][2], placed + 1);
      }
    path[seg] = -1;
    collectPass(s + 1, end, a0, a1, a2, placed);
  }
};

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  std::vector<Board> boards;
  if (n < 1 || n > MAXN || static_cast<int>(grid.size()) < n) return boards;
  if (n == 1) {  // a single cell: one queen on it unless it is a wall
    if (grid[0][0] != 'W') boards.push_back(Board(1, std::make_pair(0, 0)));
    return boards;
  }

  Search search{};
  search.n = n;
  search.build(grid);
  search.groupByRegion();
  for (int s = 0; s < search.segs; ++s) search.path[s] = -1;

  // Each region is solved alone, then the largest boards of the regions are combined: no queen of one region attacks a
  // queen of another, so a combination of largest boards is a largest board of the whole.
  std::vector<Board> whole(1);
  for (int g = 0; g < search.groups; ++g) {
    const int from = search.groupFirst[g];
    const int end = search.groupFirst[g + 1];
    if (from == end) continue;  // a region with no stretch holds no queen
    std::vector<Board> mine;
    search.out = &mine;
    search.best = 0;
    search.countPass(from, end, 0, 0, 0, 0);
    if (search.best == 0) continue;
    search.collectPass(from, end, 0, 0, 0, 0);

    std::vector<Board> combined;
    combined.reserve(whole.size() * mine.size());
    for (const Board& a : whole)
      for (const Board& b : mine) {
        Board joined = a;
        joined.insert(joined.end(), b.begin(), b.end());
        combined.push_back(std::move(joined));
      }
    whole.swap(combined);
  }
  return whole;
}
