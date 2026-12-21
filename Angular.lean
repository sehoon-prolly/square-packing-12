module

public import Reduction

/-!
# Reusing one-sided rational angle certificates

The orientation of a square has parameter t = s/(1+c).  A forward sweep
certifies the smaller concentric square at each left endpoint for every
admissible centre of the bin.  To reserve room for a larger container we
round to the next endpoint in the last third of each bin, moving the centre
just far enough to satisfy the new wall constraints.
-/

@[expose] public section

noncomputable section
namespace SquarePacking.Angular

def original : ℝ := 9929 / 2500
def enlarged : ℝ := 39716078 / 10000000
def ratio : ℝ := original / enlarged

def cosParam (v : ℝ) := (1 - v^2) / (1 + v^2)
def sinParam (v : ℝ) := 2*v / (1 + v^2)
def param (j : ℕ) : ℝ := j / 96000
def step (j : ℕ) : ℝ := 1 / (96000 * (1 + param j * (param j + 1/96000)))
def sigma (j : ℕ) : ℝ := (1 + step j ^ 2) / (1 + 2*step j - step j ^ 2)

theorem unit_param (v : ℝ) : cosParam v ^ 2 + sinParam v ^ 2 = 1 := by
  unfold cosParam sinParam
  field_simp
  linarith

theorem param_of_unit {c s : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c)
    (hu : c^2 + s^2 = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t^2 + 2*t ≤ 1 ∧ c = cosParam t ∧ s = sinParam t := by
  have hc := hs.trans hsc
  let t := s / (1+c)
  have hmul : t * (1 + c) = s := div_mul_cancel₀ _ (by positivity)
  have hsum : (1 + t^2) * (1 + c) = 2 := by
    apply mul_right_cancel₀ (show 1 + c ≠ 0 by positivity)
    nlinarith only [congrArg (fun z : ℝ => z ^ 2) hmul, hu]
  have hc' : c = cosParam t := by
    unfold cosParam
    apply (eq_div_iff (by positivity)).mpr
    linarith
  have hs' : s = sinParam t := by
    unfold sinParam
    apply (eq_div_iff (by positivity)).mpr
    rw [← hmul, mul_assoc, mul_comm (1+c), hsum, mul_comm]
  refine ⟨t, by unfold t; positivity, ?_, hc', hs'⟩
  rw [hc', hs'] at hsc
  have := (div_le_div_iff_of_pos_right (show 0 < 1 + t^2 by positivity)).mp hsc
  linarith

private theorem discretize (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : x < n + 1) :
    ∃ j : ℕ, j ≤ n ∧ j ≤ x ∧ x < j + 1 := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa, hn⟩
  | succ n ih =>
    by_cases h : x < n + 1
    · obtain ⟨j,hj,hj',hj''⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, hj', hj''⟩
    · exact ⟨n+1, le_rfl, by simpa using le_of_not_gt h, hn⟩

private theorem round_angle {t : ℝ} (ht : 0 ≤ t) (ht' : t^2 + 2*t ≤ 1) :
    ∃ j : ℕ, j ≤ 39764 ∧ -(2/3) / 96000 ≤ param j - t ∧
      param j - t ≤ (1/3) / 96000 := by
  have h : 96000*t + 1/3 < (39764 : ℕ) + (1 : ℝ) := by
    norm_num
    by_contra! hn
    nlinarith [sq_nonneg (t - 119294/288000)]
  obtain ⟨j,hj,hj',hj''⟩ := discretize _ (by positivity) _ h
  exact ⟨j,hj,by unfold param; linarith,by unfold param; linarith⟩

private theorem step_bounds {j : ℕ} (hj : j ≤ 39764) :
    1/112500 ≤ step j ∧ step j ≤ 1/96000 := by
  have hv : 0 ≤ param j := by unfold param; positivity
  have hv' : param j ≤ 4143/10000 := by
    unfold param
    have : (j : ℝ) ≤ 39764 := by exact_mod_cast hj
    linarith
  unfold step
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv' hv]
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith

private theorem sigma_bounds {j : ℕ} (hj : j ≤ 39764) :
    0 ≤ sigma j ∧ sigma j ≤ 1 - 1999/1000 * step j := by
  obtain ⟨hl, hu⟩ := step_bounds hj
  have hpos : 0 ≤ step j := by linarith
  have hden : 0 < 1 + 2*step j - step j^2 := by nlinarith
  unfold sigma
  refine ⟨div_nonneg (by positivity) hden.le, (div_le_iff₀ hden).mpr ?_⟩
  nlinarith only [hpos, mul_le_mul_of_nonneg_left hu hpos,
    mul_nonneg (sq_nonneg (step j)) hpos]


private theorem angle_error {j : ℕ} {t : ℝ} (hj : j ≤ 39764) (ht : 0 ≤ t)
    (hl : -(2/3) / 96000 ≤ param j - t) (hu : param j - t ≤ (1/3) / 96000) :
    let d := cosParam t * sinParam (param j) - sinParam t * cosParam (param j)
    |d| + max 0 d ≤ 1334 / 1000 * step j := by
  let v := param j
  have hv : 0 ≤ v := by unfold v param; positivity
  have hv' : v ≤ 1 := by
    have : (j : ℝ) ≤ 39764 := by exact_mod_cast hj
    unfold v param
    linarith
  change _ ≤ v - t at hl
  change v - t ≤ _ at hu
  let f := (1+t*v) / ((1+t^2)*(1+v^2))
  have hf : 0 ≤ f := by unfold f; positivity
  have hid : cosParam t * sinParam v - sinParam t * cosParam v =
      (v-t)*2*f := by
    unfold cosParam sinParam f
    field_simp
    linarith
  have hfirst : f * (1+t*v) ≤ 1 := by
    unfold f
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (t-v)]
  have hsecond : 1+v*(v + 1/96000) ≤ 10005/10000 * (1+t*v) := by
    nlinarith [mul_le_mul_of_nonneg_left hu hv, mul_nonneg ht hv]
  have hstep : f / 96000 ≤ 10005/10000 * step j := by
    unfold step
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    change f / 96000 * (96000 * (1 + v * (v + 1/96000))) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hsecond hf, hfirst]
  dsimp only
  change |cosParam t * sinParam v - sinParam t * cosParam v| + _ ≤ _
  rw [hid]
  have hstep0 : 0 ≤ step j := by linarith [(step_bounds hj).1]
  have hlo := mul_le_mul_of_nonneg_right hl hf
  have hhi := mul_le_mul_of_nonneg_right hu hf
  rcases le_total ((v-t)*2*f) 0 with hd|hd
  · rw [abs_of_nonpos hd, max_eq_left hd]
    linarith
  · rw [abs_of_nonneg hd, max_eq_right hd]
    linarith

private theorem width_error {c s a b : ℝ} (hu : c^2 + s^2 = 1)
    (hv : a^2 + b^2 = 1) (hs : 0 ≤ s) (hsc : s ≤ c) :
    (c+s) * max 0 (a+b-ratio*(c+s)) ≤ 2*(1-ratio) + max 0 (c*b-s*a) := by
  have hdot : c*a + s*b ≤ 1 := by nlinarith [sq_nonneg (c-a), sq_nonneg (s-b)]
  have hsq : (c+s)^2 ≤ 2 := by nlinarith [sq_nonneg (c-s)]
  have hratio : 0 ≤ 1-ratio := by norm_num [ratio, original, enlarged]
  have hcross : (c^2-s^2)*(c*b-s*a) ≤ max 0 (c*b-s*a) := by
    have hcs : 0 ≤ c^2-s^2 := by nlinarith
    rcases le_total (c*b-s*a) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hcs h).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_left h (by nlinarith)).trans (le_max_right _ _)
  rcases le_total (a+b-ratio*(c+s)) 0 with h|h
  · rw [max_eq_left h, mul_zero]
    exact add_nonneg (by linarith) (le_max_left _ _)
  rw [max_eq_right h]
  linarith only [mul_le_mul_of_nonneg_left hdot (sq_nonneg (c+s)), hcross,
    mul_le_mul_of_nonneg_left hsq hratio,
    congrArg (fun x => x * ((c+s)*(a+b))) hu]


private theorem ratio_pos : 0 < ratio := by norm_num [ratio, original, enlarged]

theorem component_bounds {L : ℝ} {q : UnitSquare} (hc : q.Contained L) :
    let r := (q.c + q.s) / 2
    r ≤ q.center.1 ∧ q.center.1 ≤ L-r ∧
    r ≤ q.center.2 ∧ q.center.2 ≤ L-r := by
  have vertices (a b : ℝ) (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
      InBox L (q.center.1 + a*q.c - b*q.s, q.center.2 + a*q.s + b*q.c) := by
    apply hc
    simp only [UnitSquare.Closed, UnitSquare.coord]
    convert And.intro ha hb using 2
    · congr 1
      linarith only [congrArg (fun z => a * z) q.unit]
    · congr 1
      linarith only [congrArg (fun z => b * z) q.unit]
  have hp : |(1:ℝ)/2| ≤ 1/2 := by norm_num
  have hn : |-(1:ℝ)/2| ≤ 1/2 := by norm_num
  have hx := (vertices _ _ hn hp).1
  have hx' := (vertices _ _ hp hn).2.1
  have hy := (vertices _ _ hn hn).2.2.1
  have hy' := (vertices _ _ hp hp).2.2.2
  simp only at hx hx' hy hy'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem adjust {x w f : ℝ} (hf : f ≤ original) (hx : w/2 ≤ x)
    (hx' : x ≤ enlarged - w/2) :
    ∃ y : ℝ, f/2 ≤ y ∧ y ≤ original-f/2 ∧
      |y - ratio*x| ≤ max 0 (f-ratio*w)/2 := by
  have h0 : 0 ≤ max 0 (f-ratio*w) := le_max_left _ _
  have h1 : f-ratio*w ≤ max 0 (f-ratio*w) := le_max_right _ _
  have heq : ratio * enlarged = original := by norm_num [ratio, enlarged, original]
  rcases le_total (ratio*x) (f/2) with h|h
  · refine ⟨f/2, le_rfl, by linarith, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hx ratio_pos.le]
  rcases le_total (ratio*x) (original-f/2) with h'|h'
  · exact ⟨ratio*x,h,h',by rw [sub_self,abs_zero]; linarith⟩
  · refine ⟨original-f/2, by linarith, le_rfl, ?_⟩
    rw [abs_of_nonpos (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hx' ratio_pos.le]

def frame (j : ℕ) (z : Point) : UnitSquare :=
  ⟨z, cosParam (param j), sinParam (param j), unit_param _⟩

def admissible (j : ℕ) (z : Point) : Prop :=
  let r := (cosParam (param j) + sinParam (param j)) / 2
  r ≤ z.1 ∧ z.1 ≤ original-r ∧ r ≤ z.2 ∧ z.2 ≤ original-r

def core (j : ℕ) (z p : Point) : Prop :=
  let v := frame j z
  |v.coord p v.c v.s| ≤ sigma j / 2 ∧ |v.coord p (-v.s) v.c| ≤ sigma j / 2

def scalePoint (p : Point) : Point := (p.1 / ratio, p.2 / ratio)

private theorem rotated_bound {a b c s x y r : ℝ} (hv : a^2+b^2 = 1)
    (hu : c^2+s^2 = 1) (hx : |a*x + b*y| ≤ r/2) (hy : |-b*x + a*y| ≤ r/2)
    (hr : r ≤ 1) :
    |c*x + s*y| ≤ (r + |c*b-s*a|)/2 := by
  have hdot : |c*a+s*b| ≤ 1 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (c+a), sq_nonneg (s+b)]
    · nlinarith [sq_nonneg (c-a), sq_nonneg (s-b)]
  have eq : c*x + s*y = (c*a+s*b)*(a*x+b*y) - (c*b-s*a)*(-b*x+a*y) := by
    linarith only [congrArg (fun z => z * (c*x+s*y)) hv]
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  linarith only [(mul_le_of_le_one_left (abs_nonneg _) hdot).trans hx,
    mul_le_mul_of_nonneg_left (show |-b*x+a*y| ≤ 1/2 by linarith) (abs_nonneg (c*b-s*a))]

private theorem shifted_bound {a b x y u v k : ℝ} (hx : |x-u| ≤ k)
    (hy : |y-v| ≤ k) :
    |a*(x-u) + b*(y-v)| ≤ (|a|+|b|)*k := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))


private theorem combined {a b c s x y u v px py k r : ℝ}
    (hv : a^2+b^2 = 1) (hu : c^2+s^2 = 1)
    (hx : |x-ratio*u| ≤ k) (hy : |y-ratio*v| ≤ k)
    (hp : |a*(px-x)+b*(py-y)| ≤ r/2) (hp' : |-b*(px-x)+a*(py-y)| ≤ r/2)
    (hr : r ≤ 1) (hfit : r + |c*b-s*a| + (|c|+|s|)*(2*k) ≤ ratio) :
    |c*(px/ratio-u)+s*(py/ratio-v)| ≤ 1/2 := by
  apply le_of_mul_le_mul_left _ ratio_pos
  rw [← abs_of_pos ratio_pos, ← abs_mul, abs_of_pos ratio_pos]
  have eq : ratio * (c * (px / ratio - u) + s * (py / ratio - v)) =
      c*(px-x)+s*(py-y) + (c*(x-ratio*u)+s*(y-ratio*v)) := by
    have hne := ratio_pos.ne'
    field_simp
    linarith
  rw [eq]
  apply (abs_add_le _ _).trans
  linarith only [rotated_bound hv hu hp hp' hr,
    shifted_bound (a:=c) (b:=s) hx hy,hfit]

/-- Every tile of the enlarged square contains a dilated certified core.
    The tilt is normalized to the first octant by the symmetries of the box. -/
theorem contains_core {q : UnitSquare} (hs : 0 ≤ q.s) (hsc : q.s ≤ q.c)
    (hc : q.Contained enlarged) :
    ∃ (j : ℕ) (z : Point), j ≤ 39764 ∧ admissible j z ∧
      ∀ p, core j z p → q.Closed (scalePoint p) := by
  obtain ⟨t,ht,ht',hc',hs'⟩ := param_of_unit hs hsc q.unit
  obtain ⟨j,hj,hl,hu⟩ := round_angle ht ht'
  let a := cosParam (param j)
  let b := sinParam (param j)
  have hv : a^2+b^2 = 1 := unit_param _
  have hf : a+b ≤ original := by
    unfold original
    nlinarith [sq_nonneg (a-1), sq_nonneg (b-1)]
  obtain ⟨hx,hx',hy,hy'⟩ := component_bounds hc
  obtain ⟨x,hx0,hx1,hx2⟩ := adjust hf hx hx'
  obtain ⟨y,hy0,hy1,hy2⟩ := adjust hf hy hy'
  refine ⟨j,(x,y),hj,⟨hx0,hx1,hy0,hy1⟩,?_⟩
  have he : |q.c*b-q.s*a| + max 0 (q.c*b-q.s*a) ≤ 1334/1000 * step j := by
    rw [hc',hs']
    exact angle_error hj ht hl hu
  have hw := width_error q.unit hv hs hsc
  have hstep := (step_bounds hj).1
  have hσ := (sigma_bounds hj).2
  have hr : sigma j ≤ 1 := by linarith
  have hc0 := hs.trans hsc
  let k := max 0 (a+b-ratio*(q.c+q.s)) / 2
  have fit : sigma j + |q.c*b-q.s*a| + (q.c+q.s)*(2*k) ≤ ratio := by
    unfold k
    norm_num [ratio,original,enlarged] at hw ⊢
    linarith only [he,hw,hσ,hstep]
  intro p hp
  change |a*(p.1-x)+b*(p.2-y)| ≤ _ ∧ |-b*(p.1-x)+a*(p.2-y)| ≤ _ at hp
  constructor
  · apply combined hv q.unit hx2 hy2 hp.1 hp.2 hr
    rw [abs_of_nonneg hs, abs_of_nonneg hc0]
    exact fit
  · have hu' : (-q.s)^2 + q.c^2 = 1 := by linarith [q.unit]
    have hv' : (-b)^2 + a^2 = 1 := by linarith
    have hp' : |-a*(p.1-x)+ -b*(p.2-y)| ≤ sigma j / 2 := by
      rw [show -a*(p.1-x)+ -b*(p.2-y) = -(a*(p.1-x)+b*(p.2-y)) by linarith,
        abs_neg]
      exact hp.1
    apply combined hv' hu' hx2 hy2 hp.2 hp' hr
    rw [abs_neg, abs_of_nonneg hs, abs_of_nonneg hc0, add_comm q.s q.c,
      show -q.s*a - q.c*(-b) = q.c*b - q.s*a by linarith]
    exact fit


variable {ι : Type} [Fintype ι]

/-- This is the finite list of continuous-centre coverage obligations.
    The external arrangement sweep checks a larger centre domain per bin. -/
def NetCover (point : ι → Point) (weight : ι → ℕ) (W : ℕ) : Prop := by
  classical
  exact ∀ (j : ℕ), j ≤ 39764 → ∀ z, admissible j z →
    W ≤ ∑ i, if core j z (point i) then weight i else 0

theorem reduced_cover {point : ι → Point} {weight : ι → ℕ} {W : ℕ}
    (hnet : NetCover point weight W) :
    ∀ q : UnitSquare, 0 ≤ q.s → q.s ≤ q.c → q.Contained enlarged →
      W ≤ captured (fun i => scalePoint (point i)) weight q := by
  classical
  intro q hs hsc hc
  obtain ⟨j,z,hj,hz,hsub⟩ := contains_core hs hsc hc
  apply (hnet j hj z hz).trans
  unfold captured
  apply Finset.sum_le_sum
  intro i _
  by_cases h : core j z (point i)
  · rw [ite_eq_left h, ite_eq_left (hsub _ h)]
  · rw [ite_eq_right h]
    exact Nat.zero_le _


/-- The net hypothesis is supplied externally by a complete rational sweep, not
    by testing a sample of square positions. -/
theorem twelve_of_net {W : ℕ} {side : ℝ} {q : Fin 12 → UnitSquare}
    (point : ι → Point) (weight : ι → ℕ)
    (swap : ι ≃ ι) (hswap : ∀ i, point (swap i) = (point i).swap)
    (hweight : ∀ i, weight (swap i) = weight i)
    (budget : ∑ i, weight i < 12 * W)
    (hnet : NetCover point weight W) (pack : Packing side q) :
    39716078 / 10000000 ≤ side := by
  apply lower_of_cover_reduced (fun i => scalePoint (point i)) weight swap _
    hweight budget (reduced_cover hnet) pack
  intro i
  rw [hswap]
  rfl

end SquarePacking.Angular
