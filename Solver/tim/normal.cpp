// Normal case: N queens on an empty N x N board, by backtracking with bitmasks, cut down by the symmetries of the board.
//
// A queen in row r with column c occupies three lines: its column c, its "/" diagonal (r + c) and its "\" diagonal
// (r - c + n - 1). Placing one queen per row, so rows never clash by construction, the other three are kept as bitmasks
// and shifted by one on every level: what is forbidden in row r is in row r+1 at column +1 on one diagonal and -1 on
// the other. One bitmask AND per cell tests a whole row at once.
//
// The eight symmetries of the square turn a solution into a solution, so only one board of every orbit needs to be
// searched. The one searched is the orbit's smallest board, recognised by the first element of its eight transforms:
// its first-row queen sits in the left half, the queens of column 0 and of column n-1 sit in the rows from that one to
// its mirror image, and the last row holds a queen of a column inside that band. Those rules are folded into one
// per-row mask, so a row costs a single AND, and each board found is returned with the rest of its orbit.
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

const int MAXN = 16;  // the app offers the board sizes 4 to 12

struct Search {
  int n;
  std::uint32_t full;      // the n low bits: the columns that exist
  std::uint32_t allowed[MAXN];  // allowed[r]: the columns row r may take, once the orbit rules are folded in
  int cols[MAXN];          // cols[r] = column of the queen in row r
  int orbit[8][MAXN];      // the eight boards of one orbit: this one, its mirrors and their transposes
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

  // Is this board one the search visits? It is when the rules above hold: first-row queen in the left half, queens of
  // column 0 and of column n-1 in the band, last row's queen in the band.
  bool visited(const int* v) const {
    const int first = v[0];
    if (first > (n - 1) / 2) return false;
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

  // Return this board and the rest of its orbit, once per orbit: the smallest of its visited boards reports it,
  // so the other visited boards of the same orbit stay quiet.
  void emit() {
    int inv[MAXN];  // inv[c] = row of the queen in column c: the board transposed
    for (int r = 0; r < n; ++r) inv[cols[r]] = r;
    for (int r = 0; r < n; ++r) {
      const int bottom = n - 1 - r;
      orbit[0][r] = cols[r];               // as found
      orbit[1][r] = n - 1 - cols[r];       // mirrored left-right
      orbit[2][r] = cols[bottom];          // mirrored top-bottom
      orbit[3][r] = n - 1 - cols[bottom];  // rotated 180
      orbit[4][r] = inv[r];                // transposed
      orbit[5][r] = n - 1 - inv[r];        // transposed, mirrored left-right
      orbit[6][r] = inv[bottom];           // transposed, mirrored top-bottom
      orbit[7][r] = n - 1 - inv[bottom];   // rotated 90
    }

    int smallest = 0;
    for (int i = 1; i < 8; ++i)
      if (visited(orbit[i]) && lessThan(orbit[i], orbit[smallest])) smallest = i;
    if (smallest != 0) return;

    for (int i = 0; i < 8; ++i) {
      bool seen = false;  // a board that is its own reflection appears several times in its own orbit
      for (int j = 0; j < i && !seen; ++j) seen = same(orbit[i], orbit[j]);
      if (!seen) out->push_back(std::vector<int>(orbit[i], orbit[i] + n));
    }
  }

  void place(int row, std::uint32_t usedCols, std::uint32_t usedDiag1, std::uint32_t usedDiag2) {
    if (row == n) {
      emit();
      return;
    }
    std::uint32_t free = full & allowed[row] & ~(usedCols | usedDiag1 | usedDiag2);  // one AND tests the whole row
    while (free != 0) {
      const std::uint32_t bit = free & (~free + 1);  // lowest set bit
      free ^= bit;
      cols[row] = __builtin_ctz(bit);
      place(row + 1, usedCols | bit, (usedDiag1 | bit) << 1, (usedDiag2 | bit) >> 1);
    }
  }

  // Row 0 takes the left half of the board, which fixes the band the rest of the search stays in.
  void start() {
    const int mid = (n - 1) / 2;
    for (int col = 0; col <= mid; ++col) {
      const int lowest = n - 1 - col;
      const std::uint32_t band = ((std::uint32_t{1} << (lowest + 1)) - 1u) & ~((std::uint32_t{1} << col) - 1u);
      const std::uint32_t edges = (std::uint32_t{1} | (std::uint32_t{1} << (n - 1)));
      for (int r = 0; r < n; ++r)
        allowed[r] = (r < col || r > lowest) ? (full & ~edges) : full;
      allowed[n - 1] &= band;  // the last row's queen is the board's last column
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

  Search search{n, (std::uint32_t{1} << n) - 1u, {}, {}, {}, &solutions};
  search.start();
  return solutions;
}
