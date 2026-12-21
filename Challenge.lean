module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# A weighted-cover criterion for packing twelve squares

For each angular interval, verify the weight captured by a smaller square
oriented at its parameter midpoint over a prescribed rectangle of centers.
The finite certificate, its symmetries and the interval tests are hypotheses.
-/

@[expose] public section

noncomputable section

namespace SquarePacking

/-- Cartesian coordinates in the Euclidean plane. -/
abbrev Point := ℝ × ℝ

/-- The two unit axes are (c,s) and (-s,c). Each square chooses its own axes. -/
structure UnitSquare where
  center : Point
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1

/-- Membership in the closed axis-aligned container. -/
def InBox (side : ℝ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ side ∧ 0 ≤ p.2 ∧ p.2 ≤ side

namespace UnitSquare

/-- Signed projection of displacement from the center. -/
def coord (q : UnitSquare) (p : Point) (a b : ℝ) : ℝ :=
  a * (p.1 - q.center.1) + b * (p.2 - q.center.2)

/-- Membership including the four boundary segments. -/
def Closed (q : UnitSquare) (p : Point) : Prop :=
  |q.coord p q.c q.s| ≤ 1 / 2 ∧ |q.coord p (-q.s) q.c| ≤ 1 / 2

/-- Membership with strict inequalities in both local axes. -/
def Interior (q : UnitSquare) (p : Point) : Prop :=
  |q.coord p q.c q.s| < 1 / 2 ∧ |q.coord p (-q.s) q.c| < 1 / 2

/-- All points of the tile lie in the specified container. -/
def Contained (q : UnitSquare) (side : ℝ) : Prop :=
  ∀ p, q.Closed p → InBox side p

end UnitSquare

/-- Boundary contact between tiles is permitted. -/
structure Packing {n : ℕ} (side : ℝ) (q : Fin n → UnitSquare) : Prop where
  nonneg : 0 ≤ side
  contained : ∀ i, (q i).Contained side
  disjoint : ∀ i j p, (q i).Interior p → (q j).Interior p → i = j

namespace Angular

/-- Cosine for the tangent half-angle parameter. -/
def cosParam (v : ℝ) := (1 - v^2) / (1 + v^2)
/-- Sine for the tangent half-angle parameter. -/
def sinParam (v : ℝ) := 2*v / (1 + v^2)

end Angular

namespace Midpoint
open Angular

/-- Side length used in the certificate, slightly above 993/250. -/
def target : ℝ := 15886400 / 3999597

/-- Midpoint of the parameter interval with endpoints k/n and (k+1)/n. -/
def midpoint (k n : ℕ) : ℝ := (2*(k : ℝ)+1)/(2*(n : ℝ))
/-- Side length of a concentric inner square. -/
def shrink (n : ℕ) : ℝ := (n : ℝ)/((n : ℝ)+1)
/-- Horizontal and vertical extent of a rotated unit square in the first quadrant. -/
def width (t : ℝ) := cosParam t + sinParam t

/-- Membership in the closed inner square at the midpoint orientation. -/
def core (k n : ℕ) (z p : Point) : Prop :=
  let a := cosParam (midpoint k n)
  let b := sinParam (midpoint k n)
  |a*(p.1-z.1)+b*(p.2-z.2)| ≤ shrink n / 2 ∧
  |-b*(p.1-z.1)+a*(p.2-z.2)| ≤ shrink n / 2

/-- The center domain after symmetry and the left-endpoint width bound. -/
def centers (k n : ℕ) (z : Point) : Prop :=
  let wall := width ((k : ℝ)/n)/2
  wall ≤ z.1 ∧ z.1 ≤ target/2 ∧ wall ≤ z.2 ∧ z.2 ≤ target/2

/-- The last bin may extend beyond the first octant. -/
def covers (bins : Finset (ℕ × ℕ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t^2+2*t ≤ 1 → ∃ k n : ℕ, (k,n) ∈ bins ∧
    0 < n ∧ (k : ℝ)/n ≤ t ∧ t ≤ ((k : ℝ)+1)/n

variable {ι : Type} [Fintype ι]

/-- Each inner square captures at least W units of weight at every required center. -/
def Sweep (bins : Finset (ℕ × ℕ)) (point : ι → Point) (weight : ι → ℕ) (W : ℕ) : Prop := by
  classical
  exact ∀ k n : ℕ, (k,n) ∈ bins → ∀ z, centers k n z →
    W ≤ ∑ i, if core k n z (point i) then weight i else 0

/-- The stated cover and symmetry hypotheses force a side length of at least 3.972. -/
theorem twelve_of_sweep {bins : Finset (ℕ × ℕ)} {W : ℕ} {side : ℝ} {q : Fin 12 → UnitSquare}
    (point : ι → Point) (weight : ι → ℕ)
    (swap : ι ≃ ι) (hswap : ∀ i, point (swap i) = (point i).swap)
    (hweight : ∀ i, weight (swap i) = weight i)
    (rot : ι ≃ ι) (hrot : ∀ i, point (rot i) = (target - (point i).2, (point i).1))
    (hrotWeight : ∀ i, weight (rot i) = weight i)
    (budget : ∑ i, weight i < 12 * W) (hbins : covers bins)
    (hsweep : Sweep bins point weight W) (pack : Packing side q) : 993/250 ≤ side := by
  sorry

end Midpoint
end SquarePacking
