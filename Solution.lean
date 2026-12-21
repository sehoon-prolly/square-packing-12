module

public import Angular
public import Quadrant
import Mathlib.Tactic.Ring

/-!
# Adaptive midpoint bins for twelve squares

The angular parameter is the tangent of half the tilt. Each bin uses a
concentric core at the midpoint parameter. The finite bin list and its
translation tests are the inputs supplied by the external sweep.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Midpoint
open Angular

def target : ℝ := 15886400 / 3999597

def midpoint (k n : ℕ) : ℝ := (2*(k : ℝ)+1)/(2*(n : ℝ))
def shrink (n : ℕ) : ℝ := (n : ℝ)/((n : ℝ)+1)
def width (t : ℝ) := cosParam t + sinParam t

theorem width_mono {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t^2 + 2*t ≤ 1) :
    width u ≤ width t := by
  have h : 0 ≤ (t-u)*(1-t-u-t*u) := by
    apply mul_nonneg (sub_nonneg.mpr hut)
    nlinarith only [ht,hut,mul_le_mul_of_nonneg_left hut (hu.trans hut)]
  unfold width cosParam sinParam
  rw [← add_div, ← add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [h]

private theorem error {t : ℝ} {k n : ℕ} (hn : 0 < (n : ℝ))
    (ht : 0 ≤ t) (hl : (k : ℝ)/n ≤ t) (hr : t ≤ ((k : ℝ)+1)/n) :
    |cosParam t * sinParam (midpoint k n) - sinParam t * cosParam (midpoint k n)| ≤
      1/(n : ℝ) := by
  let v := midpoint k n
  have hv : 0 ≤ v := by unfold v midpoint; positivity
  have hdist : |(v-t)*2| ≤ 1/(n : ℝ) := by
    apply (le_div_iff₀ hn).mpr
    rw [← abs_of_pos hn, ← abs_mul, abs_le]
    have hmid : v*(2*n) = 2*(k : ℝ)+1 := div_mul_cancel₀ _ (by positivity)
    constructor <;> linarith only [hmid,(div_le_iff₀ hn).mp hl,(le_div_iff₀ hn).mp hr]
  let f := (1+t*v)/((1+t^2)*(1+v^2))
  have hf : 0 ≤ f := by unfold f; positivity
  have hf' : f ≤ 1 := by
    unfold f
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (t-v), sq_nonneg (t*v)]
  have hid : cosParam t * sinParam v - sinParam t * cosParam v = (v-t)*2*f := by
    unfold cosParam sinParam f
    field_simp
    linarith
  change |cosParam t * sinParam v - sinParam t * cosParam v| ≤ _
  rw [hid, abs_mul, abs_of_nonneg hf]
  exact (mul_le_of_le_one_right (abs_nonneg _) hf').trans hdist

private theorem rotate {a b c s x y : ℝ} {n : ℕ} (hn : 0 < (n : ℝ))
    (hv : a^2+b^2 = 1) (hu : c^2+s^2 = 1)
    (hx : |a*x+b*y| ≤ shrink n / 2) (hy : |-b*x+a*y| ≤ shrink n / 2)
    (h : |c*b-s*a| ≤ 1/(n : ℝ)) : |c*x+s*y| ≤ 1/2 := by
  have hd : |c*a+s*b| ≤ 1 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (c+a),sq_nonneg (s+b)]
    · nlinarith [sq_nonneg (c-a),sq_nonneg (s-b)]
  have eq : c*x+s*y = (c*a+s*b)*(a*x+b*y)-(c*b-s*a)*(-b*x+a*y) := by
    linarith only [congrArg (fun z => z * (c*x+s*y)) hv]
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have hfit : shrink n / 2 + 1/(n : ℝ)*(shrink n / 2) = 1/2 := by
    unfold shrink
    field_simp
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hd).trans hx)
    (mul_le_mul h hy (abs_nonneg _) (by positivity))).trans_eq hfit

def core (k n : ℕ) (z p : Point) : Prop :=
  let a := cosParam (midpoint k n)
  let b := sinParam (midpoint k n)
  |a*(p.1-z.1)+b*(p.2-z.2)| ≤ shrink n / 2 ∧
  |-b*(p.1-z.1)+a*(p.2-z.2)| ≤ shrink n / 2

def centers (k n : ℕ) (z : Point) : Prop :=
  let wall := width ((k : ℝ)/n)/2
  wall ≤ z.1 ∧ z.1 ≤ target/2 ∧ wall ≤ z.2 ∧ z.2 ≤ target/2

/-- The last bin may extend beyond the first octant. -/
def covers (bins : Finset (ℕ × ℕ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t^2+2*t ≤ 1 → ∃ k n : ℕ, (k,n) ∈ bins ∧
    0 < n ∧ (k : ℝ)/n ≤ t ∧ t ≤ ((k : ℝ)+1)/n

theorem contains_core {bins : Finset (ℕ × ℕ)} (hcover : covers bins)
    {u : UnitSquare} (hs : 0 ≤ u.s) (hsc : u.s ≤ u.c)
    (hx : u.center.1 ≤ target / 2) (hy : u.center.2 ≤ target / 2)
    (hc : u.Contained target) :
    ∃ k n : ℕ, (k,n) ∈ bins ∧ centers k n u.center ∧
      ∀ p, core k n u.center p → u.Closed p := by
  obtain ⟨t,ht,ht',hc',hs'⟩ := param_of_unit hs hsc u.unit
  obtain ⟨k,n,hmem,hn,hl,hr⟩ := hcover t ht ht'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hwall : width ((k : ℝ)/n) / 2 ≤ (u.c+u.s)/2 := by
    rw [hc',hs']
    exact div_le_div_of_nonneg_right (width_mono (by positivity) hl ht') (by norm_num)
  obtain ⟨h₁,_,h₂,_⟩ := component_bounds hc
  refine ⟨k,n,hmem,⟨hwall.trans h₁,hx,hwall.trans h₂,hy⟩,?_⟩
  let a := cosParam (midpoint k n)
  let b := sinParam (midpoint k n)
  have hv : a^2+b^2 = 1 := unit_param _
  have herr : |u.c*b-u.s*a| ≤ 1/(n : ℝ) := by
    rw [hc',hs']
    exact error hn' ht hl hr
  intro p hp
  constructor
  · exact rotate hn' hv u.unit hp.1 hp.2 herr
  · have hv' : (-b)^2+a^2 = 1 := by linarith
    have hu' : (-u.s)^2+u.c^2 = 1 := by linarith [u.unit]
    have hp' : |-a*(p.1-u.center.1)+ -b*(p.2-u.center.2)| ≤ shrink n/2 := by
      rw [show -a*(p.1-u.center.1)+ -b*(p.2-u.center.2) =
        -(a*(p.1-u.center.1)+b*(p.2-u.center.2)) by ring, abs_neg]
      exact hp.1
    apply rotate hn' hv' hu' hp.2 hp'
    rw [show -u.s*a-u.c*(-b) = u.c*b-u.s*a by ring]
    exact herr

variable {ι : Type} [Fintype ι]

def Sweep (bins : Finset (ℕ × ℕ)) (point : ι → Point) (weight : ι → ℕ) (W : ℕ) : Prop := by
  classical
  exact ∀ k n : ℕ, (k,n) ∈ bins → ∀ z, centers k n z →
    W ≤ ∑ i, if core k n z (point i) then weight i else 0

theorem twelve_of_sweep {bins : Finset (ℕ × ℕ)} {W : ℕ} {side : ℝ} {q : Fin 12 → UnitSquare}
    (point : ι → Point) (weight : ι → ℕ)
    (swap : ι ≃ ι) (hswap : ∀ i, point (swap i) = (point i).swap)
    (hweight : ∀ i, weight (swap i) = weight i)
    (rot : ι ≃ ι) (hrot : ∀ i, point (rot i) = (target - (point i).2, (point i).1))
    (hrotWeight : ∀ i, weight (rot i) = weight i)
    (budget : ∑ i, weight i < 12 * W) (hbins : covers bins)
    (hsweep : Sweep bins point weight W) (pack : Packing side q) : 993/250 ≤ side := by
  classical
  apply le_trans (show 993/250 ≤ target by norm_num [target])
  refine lower_of_cover_quadrant point weight swap hswap hweight rot hrot hrotWeight
    budget ?_ pack
  intro u hs hsc hx hy hc
  obtain ⟨k,n,hmem,hz,hsub⟩ := contains_core hbins hs hsc hx hy hc
  apply (hsweep k n hmem u.center hz).trans
  unfold captured
  apply Finset.sum_le_sum
  intro i _
  by_cases h : core k n u.center (point i)
  · rw [ite_eq_left h,ite_eq_left (hsub _ h)]
  · rw [ite_eq_right h]
    exact Nat.zero_le _

end SquarePacking.Midpoint
