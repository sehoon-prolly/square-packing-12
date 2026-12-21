# A weighted-cover criterion for packing twelve unit squares

Sehoon Kim · Lean 4 and Mathlib

Given twelve arbitrarily oriented unit squares with disjoint interiors,
how small can their containing square be? The Lean result is a **conditional
criterion** for the lower bound 993/250. Its hypotheses are visible in
[Challenge.lean](Challenge.lean). [Solution.lean](Solution.lean) proves the
criterion. The separate numerical experiment below supplies evidence for the
hypotheses outside Lean.

## The geometric argument

Take a weighted point set in a box of side 15886400/3999597. Suppose a packing
exists in a box with side below 993/250. Dilate the centers slightly and retain
the unit side lengths. The tiles now have disjoint closures because contracting
each closed tile by the reciprocal factor places it in the original interior.
It suffices to show that every closed tile in the larger container captures
at least W weight while the total is strictly below 12W.

Transpose and quarter-turn symmetries reduce the tilt to the first octant
and the center to the lower-left quadrant. Put t = tan(θ/2). On a bin
[k/n,(k+1)/n], the angle at its parameter midpoint differs by at most 1/n
radians. A concentric square of side n/(n+1) at that orientation lies inside
the unit square. The left endpoint's width gives a lower bound on both center
coordinates. Lean proves these reductions, given a cover of the parameter range
and the symmetry, weight and inner-square capture hypotheses.

## Reproduction

Run the following with the pinned Lean toolchain and a C++20 compiler.

```sh
lake build
clang++ -std=c++20 -O3 -ftrapv midpoint.cpp -o midpoint
./midpoint certificate.txt
```

The sole statement placeholder is in Challenge. The Lean solution does not
import the challenge. The C++ sweep runs separately. The certificate stores
the side numerator and denominator, coordinate denominator, weight denominator,
point count and rows of integer x, y and weight. It has 4,996 distinct points
and total numerator 11,999,993,060 with W = 1,000,000,000. The checker tests
symmetry and budget, then subdivides unresolved parameter bins. For each bin
it sweeps the axis-aligned rectangles in rotated center coordinates where each
point is captured. Integer rounding enlarges the center domain and shrinks the
inner tile. Closed boundaries can only add weight. The result was PASS with
the last refinement at n = 384000. The numerical verification is outside the
Lean kernel. No claim of priority or exact optimality is made.

## Provenance

The experiment started from [unnir's certificate](https://github.com/unnir/s12-lower-bound-3.9716/tree/064c2955670765321aaf1c0a2d5c778949daab6b)
and the weighted-cover work of Evan Daniel and Ryu Sungjoon. We adjusted
weights and symmetric point positions by linear programming. See
[The Squares Project](https://squaremath.org/cases/12.html) for prior work,
including claims about the exact optimum. Codex agents wrote the Lean proofs
and computational experiments under the direction of Sehoon Kim.

Original code is under Apache-2.0. The derived certificate retains the MIT
notices in [notices](notices/).
