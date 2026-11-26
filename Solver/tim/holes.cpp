// Holes case: N queens on an N x N board with holes. A queen may not stand on a hole, but it attacks straight through
// one, so a hole changes only which cells are usable: every row still needs exactly one queen and every column still
// holds exactly one.
//
// So this is the Normal search with one extra mask per row: the columns whose cell is not a hole. The three lines a
// queen occupies are kept as bitmasks and shifted by one on every row, so a whole row is tested with a single AND.
//
// The symmetry trick of the Normal case is not used here: a hole grid is not symmetric in general, and a mirrored board
// would not be a solution of the same board.
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

const int MAXN = 16;  // the app offers the board sizes 4 to 12

// How many solutions a board of n has with no holes. Holes only remove boards, so this bounds the result above, which
// is enough to reserve the result vector once by.
int solutionCount(int n) {
  static const int counts[13] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
  return (n >= 0 && n <= 12) ? counts[n] : 0;
}

struct Search {
  int n;
  std::uint32_t full;           // the n low bits: the columns that exist
  std::uint32_t open[MAXN];     // open[r]: the columns of row r whose cell is not a hole
  int cols[MAXN];
  std::vector<std::vector<int>>* out;

  void place(int row, std::uint32_t usedCols, std::uint32_t usedDiag1, std::uint32_t usedDiag2) {
    if (row == n) {
      out->push_back(std::vector<int>(cols, cols + n));
      return;
    }
    std::uint32_t free = open[row] & ~(usedCols | usedDiag1 | usedDiag2);  // one AND tests the whole row
    while (free != 0) {
      const std::uint32_t bit = free & (~free + 1);  // lowest set bit
      free ^= bit;
      cols[row] = __builtin_ctz(bit);
      place(row + 1, usedCols | bit, (usedDiag1 | bit) << 1, (usedDiag2 | bit) >> 1);
    }
  }

  void run(const std::vector<std::string>& grid) {
    for (int r = 0; r < n; ++r) {
      std::uint32_t mask = 0;
      for (int c = 0; c < n; ++c)
        if (grid[r][c] != 'H') mask |= std::uint32_t{1} << c;
      open[r] = mask & full;
    }
    place(0, 0, 0, 0);
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> solutions;
  if (n < 1 || static_cast<int>(grid.size()) < n) return solutions;
  solutions.reserve(static_cast<std::size_t>(solutionCount(n)));
  Search search{n, (std::uint32_t{1} << n) - 1u, {}, {}, &solutions};
  search.run(grid);
  return solutions;
}
