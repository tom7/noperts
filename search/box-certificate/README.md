# search/box-certificate/

Certificates that a system of polynomial inequalities in at most five variables
has no solution in a box, for `proof/Minimality/BoxCert.lean`.

    ../../get-cc-lib.sh && make && ./type29-tail.exe && ./type29-needle.exe

prints the two certificates in `proof/Minimality/Type29/TailFalse.lean` and the
four in `proof/Minimality/Type29/NeedleRanges.lean`.

**The certificate** for `g_1 <= 0`, ..., `g_n <= 0` and `p > 0` in [0, 1]^5 is a
tree of boxes, each split in the middle of one variable. A leaf has integers
`lambda_i >= 0` for which all Bernstein coefficients of
`lambda_1 g_1 + ... + lambda_n g_n - p` on its box are at least 0.

**The search.** Whether a box has such numbers is a linear program with few
variables, one for each `g_i`, which the simplex algorithm solves quickly
(`box-certificate.cc`). If there are none, then the box is split in the variable
for which the two halves have the best estimate one step further. The numbers
are rounded to integers as small as possible. The arithmetic is in floating
point: Lean makes the exact test.
