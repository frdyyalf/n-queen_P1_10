// v9: v6 with two changes. The search places two rows per call (the tail row inline), and an orbit is reported with no
// scan at all when the board cannot tie with another member of its orbit, which is the usual case.
#include <cstddef>
#include <cstdint>
#include <vector>

#include "nqueens.h"

namespace {

int solutionCount(int n) {
  static const int counts[13] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
  return (n >= 0 && n <= 12) ? counts[n] : 0;
}

const int MAXN = 16;

struct Search {
  int n;
  int mid;
  std::uint32_t allowed[MAXN];
  int cols[MAXN];
  int orbit[8][MAXN];
  std::vector<std::vector<int>>* out;

  bool lessThan(const int* a, const int* b) const {
    for (int r = 0; r < n; ++r)
      if (a[r] != b[r]) return a[r] < b[r];
    return false;
  }

  bool same(const int* a, const int* b) const {
    for (int r = 0; r < n; ++r)
      if (a[r] != b[r]) return false;
    return true;
  }

  bool visited(const int* v) const {
    const int first = v[0];
    if (first > mid) return false;
    const int lowest = n - 1 - first;
    const int last = v[n - 1];
    if (last < first || last > lowest) return false;
    int rowOfCol0 = -1;
    int rowOfLast = -1;
    for (int r = 0; r < n; ++r) {
      if (v[r] == 0) rowOfCol0 = r;
      if (v[r] == n - 1) rowOfLast = r;
    }
    return rowOfCol0 >= first && rowOfCol0 <= lowest && rowOfLast >= first && rowOfLast <= lowest;
  }

  void fillOrbit(const int* inv) {
    for (int r = 0; r < n; ++r) {
      const int bottom = n - 1 - r;
      orbit[0][r] = cols[r];
      orbit[1][r] = n - 1 - cols[r];
      orbit[2][r] = cols[bottom];
      orbit[3][r] = n - 1 - cols[bottom];
      orbit[4][r] = inv[r];
      orbit[5][r] = n - 1 - inv[r];
      orbit[6][r] = inv[bottom];
      orbit[7][r] = n - 1 - inv[bottom];
    }
  }

  void emitSlow() {
    int smallest = 0;
    for (int i = 1; i < 8; ++i)
      if (visited(orbit[i]) && lessThan(orbit[i], orbit[smallest])) smallest = i;
    if (smallest != 0) return;

    for (int i = 0; i < 8; ++i) {
      bool seen = false;
      for (int j = 0; j < i && !seen; ++j) seen = same(orbit[i], orbit[j]);
      if (!seen) out->push_back(std::vector<int>(orbit[i], orbit[i] + n));
    }
  }

  void emit() {
    int inv[MAXN];
    for (int r = 0; r < n; ++r) inv[cols[r]] = r;
    fillOrbit(inv);
    const int first = cols[0];
    const int lowest = n - 1 - first;
    // No tie is possible: no other member of the orbit starts as low as this board and none of them can be a reflection
    // of it, so this board reports the orbit alone and the eight boards are all different.
    if (cols[n - 1] > first && cols[n - 1] < lowest && inv[0] > first && inv[0] < lowest && inv[n - 1] > first &&
        inv[n - 1] < lowest) {
      for (int i = 0; i < 8; ++i) out->push_back(std::vector<int>(orbit[i], orbit[i] + n));
      return;
    }
    emitSlow();
  }

  void place(int row, std::uint32_t usedCols, std::uint32_t usedDiag1, std::uint32_t usedDiag2) {
    if (row >= n) {
      emit();
      return;
    }
    if (row + 1 == n) {
      std::uint32_t free = allowed[row] & ~(usedCols | usedDiag1 | usedDiag2);
      while (free) {
        const std::uint32_t bit = free & (~free + 1);
        free ^= bit;
        cols[row] = __builtin_ctz(bit);
        emit();
      }
      return;
    }
    std::uint32_t free1 = allowed[row] & ~(usedCols | usedDiag1 | usedDiag2);
    const std::uint32_t allowed2 = allowed[row + 1];
    while (free1) {
      const std::uint32_t bit1 = free1 & (~free1 + 1);
      free1 ^= bit1;
      cols[row] = __builtin_ctz(bit1);
      const std::uint32_t cols2 = usedCols | bit1;
      const std::uint32_t diag12 = (usedDiag1 | bit1) << 1;
      const std::uint32_t diag22 = (usedDiag2 | bit1) >> 1;
      std::uint32_t free2 = allowed2 & ~(cols2 | diag12 | diag22);
      while (free2) {
        const std::uint32_t bit2 = free2 & (~free2 + 1);
        free2 ^= bit2;
        cols[row + 1] = __builtin_ctz(bit2);
        place(row + 2, cols2 | bit2, (diag12 | bit2) << 1, (diag22 | bit2) >> 1);
      }
    }
  }

  void start() {
    mid = (n - 1) / 2;
    const std::uint32_t full = (std::uint32_t{1} << n) - 1u;
    const std::uint32_t edges = std::uint32_t{1} | (std::uint32_t{1} << (n - 1));
    for (int col = 0; col <= mid; ++col) {
      const int lowest = n - 1 - col;
      const std::uint32_t band = ((std::uint32_t{1} << (lowest + 1)) - 1u) & ~((std::uint32_t{1} << col) - 1u);
      for (int r = 0; r < n; ++r) allowed[r] = (r < col || r > lowest) ? (full & ~edges) : full;
      allowed[n - 1] &= band;
      cols[0] = col;
      const std::uint32_t bit = std::uint32_t{1} << col;
      place(1, bit, bit << 1, bit >> 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> solutions;
  if (n < 1) return solutions;
  solutions.reserve(static_cast<std::size_t>(solutionCount(n)));

  Search search{n, 0, {}, {}, {}, &solutions};
  search.start();
  return solutions;
}
