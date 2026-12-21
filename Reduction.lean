module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Weighted point covers for packing unit squares

Any collection of unit squares with disjoint interiors in a strictly smaller
box can be moved to the target box so that even their boundaries are disjoint.
Thus a lower bound for the weight captured by every *closed* square suffices.
The geometric coverage of a particular point file is a separate hypothesis.
-/

@[expose] public section

noncomputable section

namespace SquarePacking

abbrev Point := ℝ × ℝ

/-- The two unit axes are (c,s) and (-s,c). Each square chooses its own axes. -/
structure UnitSquare where
  center : Point
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1

def InBox (side : ℝ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ side ∧ 0 ≤ p.2 ∧ p.2 ≤ side

namespace UnitSquare

def coord (q : UnitSquare) (p : Point) (a b : ℝ) : ℝ :=
  a * (p.1 - q.center.1) + b * (p.2 - q.center.2)

def Closed (q : UnitSquare) (p : Point) : Prop :=
  |q.coord p q.c q.s| ≤ 1 / 2 ∧ |q.coord p (-q.s) q.c| ≤ 1 / 2

def Interior (q : UnitSquare) (p : Point) : Prop :=
  |q.coord p q.c q.s| < 1 / 2 ∧ |q.coord p (-q.s) q.c| < 1 / 2

def Contained (q : UnitSquare) (side : ℝ) : Prop :=
  ∀ p, q.Closed p → InBox side p

theorem Interior.closed {q : UnitSquare} {p : Point} (h : q.Interior p) : q.Closed p :=
  ⟨h.1.le, h.2.le⟩

/-- Move the center outwards by a factor 1/r while preserving size and orientation. -/
def move (q : UnitSquare) (r : ℝ) : UnitSquare :=
  { q with center := (q.center.1 / r, q.center.2 / r) }

private theorem contract_coord (q : UnitSquare) (p : Point) (a b : ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (h : |(q.move r).coord p a b| ≤ 1 / 2) :
    |q.coord (r * p.1, r * p.2) a b| < 1 / 2 := by
  have hscale : q.coord (r * p.1, r * p.2) a b = r * (q.move r).coord p a b := by
    simp only [coord, move]
    field_simp
  rw [hscale, abs_mul, abs_of_pos hr]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hr.le) (by linarith)

theorem contract {q : UnitSquare} {p : Point} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (h : (q.move r).Closed p) : q.Interior (r * p.1, r * p.2) :=
  ⟨contract_coord q p q.c q.s hr hr' h.1, contract_coord q p (-q.s) q.c hr hr' h.2⟩

/-- Relabeling the axes with a quarter turn preserves the region. -/
def quarter (q : UnitSquare) : UnitSquare :=
  ⟨q.center, -q.s, q.c, by rw [neg_sq, add_comm, q.unit]⟩

theorem closed_quarter (q : UnitSquare) (p : Point) : q.quarter.Closed p ↔ q.Closed p := by
  have h : q.quarter.coord p (-q.quarter.s) q.quarter.c = -q.coord p q.c q.s := by
    simp only [quarter, coord, neg_mul, neg_add]
  unfold Closed
  rw [h, abs_neg, and_comm]
  rfl

theorem first_quadrant (q : UnitSquare) :
    ∃ u : UnitSquare, 0 ≤ u.c ∧ 0 ≤ u.s ∧ ∀ p, u.Closed p ↔ q.Closed p := by
  rcases le_total 0 q.c with hc | hc <;> rcases le_total 0 q.s with hs | hs
  · exact ⟨q, hc, hs, fun _ => Iff.rfl⟩
  · exact ⟨q.quarter, neg_nonneg.mpr hs, hc, q.closed_quarter⟩
  · refine ⟨q.quarter.quarter.quarter, ?_, ?_, ?_⟩
    · simpa only [quarter, neg_neg] using hs
    · exact neg_nonneg.mpr hc
    · intro p
      simp only [closed_quarter]
  · refine ⟨q.quarter.quarter, neg_nonneg.mpr hc, neg_nonneg.mpr hs, ?_⟩
    intro p
    simp only [closed_quarter]

/-- Reflect both the region and its axes across the diagonal x = y. -/
def transpose (q : UnitSquare) : UnitSquare :=
  ⟨q.center.swap, q.s, q.c, by rw [add_comm, q.unit]⟩

theorem closed_transpose (q : UnitSquare) (p : Point) :
    q.transpose.Closed p.swap ↔ q.Closed p := by
  have h₁ : q.transpose.coord p.swap q.transpose.c q.transpose.s = q.coord p q.c q.s := by
    simp only [transpose, coord, Prod.fst_swap, Prod.snd_swap, add_comm]
  have h₂ : q.transpose.coord p.swap (-q.transpose.s) q.transpose.c =
      -q.coord p (-q.s) q.c := by
    simp only [transpose, coord, Prod.fst_swap, Prod.snd_swap, neg_mul, neg_add, neg_neg, add_comm]
  unfold Closed
  rw [h₁, h₂, abs_neg]

theorem Contained.transpose {q : UnitSquare} {side : ℝ} (h : q.Contained side) :
    q.transpose.Contained side := by
  intro p hp
  obtain ⟨hy, hy', hx, hx'⟩ := h p.swap ((q.closed_transpose p.swap).mp hp)
  exact ⟨hx, hx', hy, hy'⟩

end UnitSquare

/-- Boundary contact between tiles is permitted. -/
structure Packing {n : ℕ} (side : ℝ) (q : Fin n → UnitSquare) : Prop where
  nonneg : 0 ≤ side
  contained : ∀ i, (q i).Contained side
  disjoint : ∀ i j p, (q i).Interior p → (q j).Interior p → i = j

theorem Packing.separate {n : ℕ} {side target : ℝ} {q : Fin n → UnitSquare}
    (pack : Packing side q) (hlt : side < target) :
    ∃ t : Fin n → UnitSquare, (∀ i, (t i).Contained target) ∧
      ∀ i j p, (t i).Closed p → (t j).Closed p → i = j := by
  have hside := pack.nonneg
  have htarget : 0 < target := hside.trans_lt hlt
  let r := (side + target) / (2 * target)
  have hr : 0 < r := by
    unfold r
    positivity
  have hr' : r < 1 := by
    apply (div_lt_one (by positivity : 0 < 2 * target)).mpr
    linarith
  have hbound : side ≤ r * target := by
    unfold r
    field_simp
    linarith
  refine ⟨fun i => (q i).move r, ?_, ?_⟩
  · intro i p hp
    obtain ⟨hx, hx', hy, hy'⟩ := pack.contained i _ (UnitSquare.contract hr hr' hp).closed
    exact ⟨nonneg_of_mul_nonneg_right hx hr, le_of_mul_le_mul_left (hx'.trans hbound) hr,
      nonneg_of_mul_nonneg_right hy hr, le_of_mul_le_mul_left (hy'.trans hbound) hr⟩
  · intro i j p hi hj
    exact pack.disjoint i j _ (UnitSquare.contract hr hr' hi) (UnitSquare.contract hr hr' hj)

variable {ι : Type} [Fintype ι]

/-- Weights are integer numerators with a common positive denominator. -/
def captured (point : ι → Point) (weight : ι → ℕ) (q : UnitSquare) : ℕ := by
  classical
  exact ∑ k, if q.Closed (point k) then weight k else 0

theorem captured_sum_le {n : ℕ} (point : ι → Point) (weight : ι → ℕ)
    (t : Fin n → UnitSquare)
    (hsep : ∀ i j p, (t i).Closed p → (t j).Closed p → i = j) :
    ∑ i, captured point weight (t i) ≤ ∑ k, weight k := by
  classical
  unfold captured
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : ∃ i, (t i).Closed (point k)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left hi]
    intro j _ hji
    exact ite_eq_right fun hj => hji (hsep j i _ hj hi)
  · push Not at h
    simp [h]

theorem side_lower_bound {n W : ℕ} {side target : ℝ} {q : Fin n → UnitSquare}
    (point : ι → Point) (weight : ι → ℕ)
    (budget : ∑ k, weight k < n * W)
    (cover : ∀ u : UnitSquare, u.Contained target → W ≤ captured point weight u)
    (pack : Packing side q) : target ≤ side := by
  by_contra! hlt
  obtain ⟨t, ht, hsep⟩ := pack.separate hlt
  have hmin : ∑ _i : Fin n, W ≤ ∑ i, captured point weight (t i) :=
    Finset.sum_le_sum fun i _ => cover _ (ht i)
  have htotal := hmin.trans (captured_sum_le point weight t hsep)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htotal
  exact budget.not_ge htotal

/-- For transpose-invariant weighted points, it suffices to check orientations
between zero and 45 degrees, inclusive. -/
theorem lower_of_cover_reduced {n W : ℕ} {side target : ℝ} {q : Fin n → UnitSquare}
    (point : ι → Point) (weight : ι → ℕ)
    (swap : ι ≃ ι) (hswap : ∀ k, point (swap k) = (point k).swap)
    (hweight : ∀ k, weight (swap k) = weight k)
    (budget : ∑ k, weight k < n * W)
    (cover : ∀ u : UnitSquare, 0 ≤ u.s → u.s ≤ u.c →
      u.Contained target → W ≤ captured point weight u)
    (pack : Packing side q) : target ≤ side := by
  classical
  refine side_lower_bound point weight budget ?_ pack
  intro u hu
  obtain ⟨v, hc, hs, he⟩ := u.first_quadrant
  have hv : v.Contained target := fun p hp => hu p ((he p).mp hp)
  have heq : captured point weight v = captured point weight u := by
    unfold captured
    simp only [he]
  rw [← heq]
  rcases le_total v.s v.c with h | h
  · exact cover v hs h hv
  · have ht : captured point weight v = captured point weight v.transpose := by
      unfold captured
      apply Fintype.sum_equiv swap
      intro k
      simp only [hswap, hweight, UnitSquare.closed_transpose]
    rw [ht]
    exact cover v.transpose hc h hv.transpose

/-- Conditional target for a certificate on a box of side 3.972. -/
theorem twelve_of_cover {W : ℕ} {side : ℝ} {q : Fin 12 → UnitSquare}
    (point : ι → Point) (weight : ι → ℕ)
    (budget : ∑ k, weight k < 12 * W)
    (cover : ∀ u : UnitSquare, u.Contained (993 / 250) → W ≤ captured point weight u)
    (pack : Packing side q) : 993 / 250 ≤ side :=
  side_lower_bound point weight budget cover pack

end SquarePacking
