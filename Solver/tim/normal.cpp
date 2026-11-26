// Normal case: N queens on an empty N x N board, by backtracking with bitmasks.
//
// A queen in row r with column c occupies three lines: its column c, its "/" diagonal (r + c) and its "\" diagonal
// (r - c + n - 1). Placing one queen per row, so rows never clash by construction, the other three are kept as bitmasks
// and shifted by one on every level: what is forbidden in row r is in row r+1 at column +1 on one diagonal and -1 on
// the other. One bitmask AND per cell tests a whole row at once.
//
// Everything lives inside the function: no global variable, and the only constant outside a function body is the table
// of solution counts, which is used only to size the result vector (it stores no placement).
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

// How many solutions a board of n has. Used only to reserve the result vector once, so that growing it does not
// reallocate (a reallocation briefly holds the old and the new buffer, which the memory measurement counts).
int solutionCount(int n) {
  static const int counts[13] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
  return (n >= 0 && n <= 12) ? counts[n] : 0;
}

struct Search {
  int n;
  std::uint32_t full;  // the n low bits: the columns that exist
  std::vector<int> cols;
  std::vector<std::vector<int>>* out;

  void place(int row, std::uint32_t usedCols, std::uint32_t usedDiag1, std::uint32_t usedDiag2) {
    if (row == n) {
      out->push_back(cols);
      return;
    }
    std::uint32_t free = full & ~(usedCols | usedDiag1 | usedDiag2);  // one AND tests the whole row
    while (free != 0) {
      const std::uint32_t bit = free & (~free + 1);  // lowest set bit
      free ^= bit;
      const int col = __builtin_ctz(bit);
      cols[static_cast<std::size_t>(row)] = col;
      place(row + 1, usedCols | bit, (usedDiag1 | bit) << 1, (usedDiag2 | bit) >> 1);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> solutions;
  if (n < 1) return solutions;
  solutions.reserve(static_cast<std::size_t>(solutionCount(n)));

  Search search{n, (std::uint32_t{1} << n) - 1u, std::vector<int>(static_cast<std::size_t>(n), 0), &solutions};
  search.place(0, 0, 0, 0);
  return solutions;
}
