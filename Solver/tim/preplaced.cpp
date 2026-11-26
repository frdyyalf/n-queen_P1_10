// Pre-placed case: the board already holds P queens, and every arrangement that keeps them is returned.
//
// Same search as the Normal case (one queen per row, columns and the two diagonals as bitmasks shifted by one on every
// level). The difference is that a row holding a locked queen has no freedom left: it goes straight to its column, and
// only the free rows branch. A locked queen that a queen in a row above already attacks is pruned like any other dead
// branch, so nothing invalid is ever returned, and two locked queens that attack each other simply answer with no
// solution at all.
//
// Every solution lists all N rows, the locked ones included.
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

struct Search {
  int n;
  std::uint32_t full;
  std::vector<int> locked;  // locked[row] = column of the locked queen, -1 if the row is free
  std::vector<int> cols;
  std::vector<std::vector<int>>* out;

  void place(int row, std::uint32_t usedCols, std::uint32_t usedDiag1, std::uint32_t usedDiag2) {
    if (row == n) {
      out->push_back(cols);
      return;
    }
    const std::uint32_t taken = usedCols | usedDiag1 | usedDiag2;
    const int fixed = locked[static_cast<std::size_t>(row)];
    if (fixed >= 0) {
      const std::uint32_t bit = std::uint32_t{1} << fixed;
      if ((taken & bit) != 0) return;  // a queen in a row above already attacks the locked one
      cols[static_cast<std::size_t>(row)] = fixed;
      place(row + 1, usedCols | bit, (usedDiag1 | bit) << 1, (usedDiag2 | bit) >> 1);
      return;
    }
    std::uint32_t free = full & ~taken;
    while (free != 0) {
      const std::uint32_t bit = free & (~free + 1);  // lowest set bit
      free ^= bit;
      cols[static_cast<std::size_t>(row)] = __builtin_ctz(bit);
      place(row + 1, usedCols | bit, (usedDiag1 | bit) << 1, (usedDiag2 | bit) >> 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> solutions;
  if (n < 1) return solutions;

  std::vector<int> locked(static_cast<std::size_t>(n), -1);
  for (const std::pair<int, int>& queen : preplaced) {
    const int row = queen.first;
    const int col = queen.second;
    if (row < 0 || row >= n || col < 0 || col >= n) return solutions;  // outside the board: no arrangement keeps it
    if (locked[static_cast<std::size_t>(row)] >= 0) return solutions;  // two queens in one row: impossible
    locked[static_cast<std::size_t>(row)] = col;
  }

  Search search{n, (std::uint32_t{1} << n) - 1u, locked, std::vector<int>(static_cast<std::size_t>(n), 0), &solutions};
  search.place(0, 0, 0, 0);
  return solutions;
}
