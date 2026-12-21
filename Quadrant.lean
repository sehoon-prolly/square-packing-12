module

public import Reduction
import Mathlib.Tactic.Ring

/-!
# Symmetry of the center domain in a square container

A quarter turn around the container center sends (x,y) to (L-y,x).
The tile's axes can be held fixed because a square is invariant under
quarter turns about its own center.
-/

@[expose] public section

noncomputable section

namespace SquarePacking

namespace UnitSquare

def turnCenter (q : UnitSquare) (side : ℝ) : UnitSquare :=
  { q with center := (side - q.center.2, q.center.1) }

theorem closed_turnCenter (q : UnitSquare) (side : ℝ) (p : Point) :
    (q.turnCenter side).Closed (side - p.2, p.1) ↔ q.Closed p := by
  have h₁ : (q.turnCenter side).coord (side - p.2, p.1) q.c q.s =
      -q.coord p (-q.s) q.c := by
    simp only [turnCenter, coord]
    ring
  have h₂ : (q.turnCenter side).coord (side - p.2, p.1) (-q.s) q.c =
      q.coord p q.c q.s := by
    simp only [turnCenter, coord]
    ring
  change |(q.turnCenter side).coord _ q.c q.s| ≤ 1 / 2 ∧
    |(q.turnCenter side).coord _ (-q.s) q.c| ≤ 1 / 2 ↔ _
  rw [h₁, h₂, abs_neg, and_comm]
  rfl

theorem Contained.turnCenter {q : UnitSquare} {side : ℝ} (h : q.Contained side) :
    (q.turnCenter side).Contained side := by
  intro p hp
  have hp' : q.Closed (p.2, side - p.1) := by
    apply (q.closed_turnCenter side _).mp
    simpa only [sub_sub_cancel, Prod.mk.eta] using hp
  have hc := h _ hp'
  simp only [InBox] at hc ⊢
  exact ⟨by linarith, by linarith, hc.1, hc.2.1⟩

end UnitSquare

/-- A weight-preserving quarter turn of the point set allows us to check
only centers in the lower-left closed quadrant. Transposition independently
reduces the range of orientations to the interval from zero to 45 degrees. -/
theorem lower_of_cover_quadrant {ι : Type} [Fintype ι] {n W : ℕ}
    {side target : ℝ} {q : Fin n → UnitSquare}
    (point : ι → Point) (weight : ι → ℕ)
    (swap : ι ≃ ι) (hswap : ∀ k, point (swap k) = (point k).swap)
    (hweight : ∀ k, weight (swap k) = weight k)
    (rot : ι ≃ ι) (hrot : ∀ k, point (rot k) = (target - (point k).2, (point k).1))
    (hrotWeight : ∀ k, weight (rot k) = weight k)
    (budget : ∑ k, weight k < n * W)
    (cover : ∀ u : UnitSquare, 0 ≤ u.s → u.s ≤ u.c →
      u.center.1 ≤ target / 2 → u.center.2 ≤ target / 2 →
      u.Contained target → W ≤ captured point weight u)
    (pack : Packing side q) : target ≤ side := by
  classical
  refine lower_of_cover_reduced point weight swap hswap hweight budget ?_ pack
  intro u hs hsc hu
  have turn (v : UnitSquare) :
      captured point weight v = captured point weight (v.turnCenter target) := by
    unfold captured
    apply Fintype.sum_equiv rot
    intro k
    simp only [hrot, hrotWeight, UnitSquare.closed_turnCenter]
  rcases le_total u.center.1 (target / 2) with hx | hx <;>
    rcases le_total u.center.2 (target / 2) with hy | hy
  · exact cover u hs hsc hx hy hu
  · rw [turn u]
    refine cover _ hs hsc ?_ hx hu.turnCenter
    simp only [UnitSquare.turnCenter]
    linarith
  · rw [turn u, turn (u.turnCenter target), turn ((u.turnCenter target).turnCenter target)]
    refine cover _ hs hsc ?_ ?_ hu.turnCenter.turnCenter.turnCenter <;>
      simp only [UnitSquare.turnCenter] <;> linarith
  · rw [turn u, turn (u.turnCenter target)]
    refine cover _ hs hsc ?_ ?_ hu.turnCenter.turnCenter <;>
      simp only [UnitSquare.turnCenter] <;> linarith

end SquarePacking
