import Orientation.General.Capacity

/-! The positional upper bound for either finite-range law. -/
noncomputable section
open Real
namespace Orientation.Ext.Range
variable {g : Geometry} {K : Kernel} {Λ : Region} {w : Core} {β w₀ δ : ℝ}
  {x y : T} {v : V}

def upperRate (g : Geometry) (K : Kernel) := 1 / (2400 * normBound g K)
def prefactor (g : Geometry) (K : Kernel) : Prefactor := fun δ v =>
  exp (upperRate g K * cutoffLoss (min 1 δ / 2) * sq v)
lemma upperRate_pos (g : Geometry) (K : Kernel) : 0 < upperRate g K :=
  div_pos zero_lt_one (mul_pos (by norm_num) (normBound_pos _ _))

lemma physical_radius (g : Geometry) (x y : T) : distance g x y ≤ 2 * radius x y := by
  cases g
  · have h : distance .tri x y = radius x y := by
      change √(sq (lat (x-y))) = _
      rw [lat_sub]; rfl
    rw [h]
    linarith [show 0 ≤ radius x y from sqrt_nonneg _]
  · exact Square.distance_le_radius _ _

lemma radius_physical (g : Geometry) (x y : T) : radius x y ≤ 2 * distance g x y := by
  cases g
  · change radius x y ≤ 2 * √(sq (lat (x-y)))
    rw [lat_sub]
    unfold radius
    linarith [sqrt_nonneg (sq (lat x-lat y))]
  · rw [radius,distance,← lat_sub,← sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),← sqrt_mul (sq_nonneg _)]
    apply sqrt_le_sqrt
    rw [lattice_square]
    generalize x-y = z
    norm_num [sq,dot,point,phys]
    nlinarith [sq_nonneg ((z.1:ℝ)-z.2)]

lemma distance_symm (g : Geometry) (x y : T) : distance g y x = distance g x y := by
  simp [distance,point_sub,sq,dot]
  congr 1
  ring

private lemma scale (hδ : 0 < δ) (hr : 1 ≤ distance g x y)
    (hcl : interiorAt g (.fixed Λ) x (δ * distance g x y)) :
    ∃ n : ℕ, (n = 0 ∨ (clearance Λ x (2 * (2:ℝ)^n) ∧
      2 * (2:ℝ)^n ≤ radius x y)) ∧
      log (2 + distance g x y) ≤ (n:ℝ) + cutoffLoss (min 1 δ / 2) := by
  obtain ⟨n,hs,hl⟩ := choose_scale (show 0 < min 1 δ / 2 by positivity) hr
  refine ⟨n,hs.imp_right ?_,hl⟩
  intro h
  have hd : 0 ≤ distance g x y := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (min 1 δ / 2)) hd
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) δ) hd
  have h₃ := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) δ) hd
  constructor
  · intro z hz
    linarith only [h,h₁,h₂,hcl z hz,physical_radius g x z]
  · linarith only [h,h₁,h₃,physical_radius g x y]

theorem position_at_scale (hk : stable g K) (hn : Normalized g (.fixed Λ) (.quadratic K) w β)
    (hb : 0 < β) (hv : dualVector g v) (hnv : v ≠ 0)
    (n : ℕ) (hs : n = 0 ∨ (clearance Λ x (2 * (2:ℝ)^n) ∧ 2 * (2:ℝ)^n ≤ radius x y)) :
    law g Λ K w β (position g (.fixed Λ) v x y) ≤ exp (-upperRate g K * n * sq v / β) := by
  by_cases hz : n = 0
  · subst n
    simpa [sq,dot] using variational hk hn hb (U := 0) (by simp) x y hv 1 (by norm_num)
  obtain ⟨hcl,hr⟩ := hs.resolve_left hz
  have hu : ∀ z, z ∉ Λ → testDisp x n v z = 0 := by
    intro z h
    simp [testDisp,profile_outside (hcl z h)]
  have hd : dot v (testDisp x n v x - testDisp x n v y) = (n:ℝ)*sq v := by
    simp [testDisp,profile_center,profile_outside hr,sq,dot]
    ring
  have hS := normBound_pos g K
  have hV : 0 < sq v := lt_of_le_of_ne (sq_nonneg' _) fun he => hnv (sq_eq_zero.mp he.symm)
  let b := 300 * normBound g K * β * n * sq v
  have hp : 0 < b := by unfold b; positivity
  have hU := elasticForm_nn hk (testArray g Λ (testDisp x n v))
  apply (variational hk hn hb hu x y hv b hp).trans
  rw [hd,exp_le_exp,show -upperRate g K * n * sq v / β =
    -((n:ℝ)*sq v) / (2400 * normBound g K * β) by unfold upperRate; ring,
    neg_div,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (profile_form g K Λ x n v)
    (show 0 ≤ β*n*sq v by positivity)
  unfold b
  linarith only [hh]

lemma position_left (hk : stable g K) (hn : Normalized g (.fixed Λ) (.quadratic K) w β)
    (hb : 1 ≤ β) (hv : dualVector g v) (hnv : v ≠ 0)
    (hr : 1 ≤ distance g x y) (hδ : 0 < δ)
    (hcl : interiorAt g (.fixed Λ) x (δ * distance g x y)) :
    law g Λ K w β (position g (.fixed Λ) v x y) ≤
      prefactor g K δ v * (2 + distance g x y)^(-upperRate g K * sq v / β) := by
  obtain ⟨n,hs,hl⟩ := scale hδ hr hcl
  have hp := lt_of_lt_of_le zero_lt_one hb
  apply (position_at_scale hk hn hp hv hnv n hs).trans
  let d := min 1 δ / 2
  have hd : 0 < min 1 d := by unfold d; positivity
  have hL : 0 ≤ cutoffLoss d := by
    refine add_nonneg zero_le_one (log_nonneg ((le_div_iff₀ hd).mpr ?_))
    linarith only [min_le_left (1:ℝ) d]
  have ht : log (2 + distance g x y) ≤ (n:ℝ) + β * cutoffLoss d :=
    hl.trans (add_le_add_right (le_mul_of_one_le_left hL hb) _)
  have hh := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (upperRate_pos g K).le (sq_nonneg' v))
  rw [prefactor,rpow_def_of_pos (by linarith : 0 < 2 + distance g x y),
    ← exp_add,exp_le_exp]
  unfold d at hh
  field_simp
  linarith only [hh]

theorem position_upper (hk : stable g K) (hn : Normalized g (.fixed Λ) (.quadratic K) w β)
    (hb : 1 ≤ β) (hv : dualVector g v) (hnv : v ≠ 0)
    (hr : 1 ≤ distance g x y) (hδ : 0 < δ)
    (hcl : interiorAt g (.fixed Λ) x (δ * distance g x y) ∨
           interiorAt g (.fixed Λ) y (δ * distance g x y)) :
    law g Λ K w β (position g (.fixed Λ) v x y) ≤
      prefactor g K δ v * (2 + distance g x y)^(-upperRate g K * sq v / β) := by
  rcases hcl with hx | hy
  · exact position_left hk hn hb hv hnv hr hδ hx
  · have hs : position g (.fixed Λ) v x y = position g (.fixed Λ) v y x := by
      funext s
      simp only [position,angle,zero_smul,sub_zero]
      rw [← cos_neg]
      congr 1
      simp [dot]
      ring
    rw [hs,← distance_symm]
    rw [← distance_symm] at hr hy
    exact position_left hk hn hb hv hnv hr hδ hy

end Orientation.Ext.Range
