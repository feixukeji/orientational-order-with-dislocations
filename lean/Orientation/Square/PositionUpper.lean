import Orientation.Square.Capacity

/-! The upper power law at fixed exterior. The exponent is uniform in
the region, the hard core constraints, and the bulk fraction. -/
noncomputable section
open Real
namespace Orientation.Ext.Square

variable {Λ : Region} {ν : Dir → ℝ} {w : Core} {β δ : ℝ} {x y : T} {v : V}

def positionRate (ν : Dir → ℝ) := 1 / (2400 * springSum ν)

lemma positionRate_pos (hν : ∀ i, 0 < ν i) : 0 < positionRate ν :=
  div_pos zero_lt_one (mul_pos (by norm_num) (springSum_pos hν))

def positionPrefactor (ν : Dir → ℝ) : Prefactor := fun δ v =>
  exp (positionRate ν * cutoffLoss (min 1 δ / 2) * sq v)

lemma positionPrefactor_pos (ν : Dir → ℝ) (δ : ℝ) (v : V) :
    0 < positionPrefactor ν δ v := exp_pos _

lemma position_at_scale (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hν : ∀ i, 0 < ν i) (hb : 0 < β) (hv : dualVector .square v) (hnv : v ≠ 0)
    (n : ℕ) (hs : n = 0 ∨ (clearance Λ x (2 * (2:ℝ)^n) ∧ 2 * (2:ℝ)^n ≤ radius x y)) :
    law Λ ν w β (position .square (.fixed Λ) v x y) ≤
      exp (-positionRate ν * n * sq v / β) := by
  by_cases hz : n = 0
  · subst n
    simpa [sq,dot] using variational_upper (U := 0) hn hb (by simp) x y hv 1 (by norm_num)
  obtain ⟨hcl,hr⟩ := hs.resolve_left hz
  have hu : ∀ z, z ∉ Λ → testDisp x n v z = 0 := by
    intro z h
    simp [testDisp,profile_outside (hcl z h)]
  have hd : dot v (testDisp x n v x - testDisp x n v y) = (n:ℝ)*sq v := by
    simp [testDisp,profile_center,profile_outside hr,sq,dot]
    ring
  have hS := springSum_pos hν
  have hV : 0 < sq v := lt_of_le_of_ne (sq_nonneg' _) fun he => hnv (sq_eq_zero.mp he.symm)
  let b := 300 * springSum ν * β * n * sq v
  have hp : 0 < b := by unfold b; positivity
  have hU : 0 ≤ stiffness Λ ν (testDisp x n v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (variational_upper hn hb hu x y hv b hp).trans
  rw [hd,exp_le_exp,show -positionRate ν * n * sq v / β =
    -((n:ℝ)*sq v) / (2400 * springSum ν * β) by unfold positionRate; ring,
    neg_div,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (test_stiffness hν Λ x n v)
    (show 0 ≤ β*n*sq v by positivity)
  unfold b
  linarith only [hh]

private lemma square_scale (hδ : 0 < δ) (hr : 1 ≤ distance .square x y)
    (hcl : interiorAt .square (.fixed Λ) x (δ * distance .square x y)) :
    ∃ n : ℕ, (n = 0 ∨ (clearance Λ x (2 * (2:ℝ)^n) ∧
      2 * (2:ℝ)^n ≤ radius x y)) ∧
        log (2 + distance .square x y) ≤ (n:ℝ) + cutoffLoss (min 1 δ / 2) := by
  have hp : 0 < min 1 δ / 2 := by positivity
  obtain ⟨n,hs,hl⟩ := choose_scale hp hr
  refine ⟨n,hs.imp_right ?_,hl⟩
  intro h
  have hd : 0 ≤ distance .square x y := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (min 1 δ / 2)) hd
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) δ) hd
  have h₃ := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) δ) hd
  constructor
  · intro z hz
    linarith only [h,h₁,h₂,hcl z hz,distance_le_radius x z]
  · linarith only [h,h₁,h₃,distance_le_radius x y]

lemma position_upper_left (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hν : ∀ i, 0 < ν i) (hb : 1 ≤ β) (hv : dualVector .square v) (hnv : v ≠ 0)
    (hr : 1 ≤ distance .square x y) (hδ : 0 < δ)
    (hcl : interiorAt .square (.fixed Λ) x (δ * distance .square x y)) :
    law Λ ν w β (position .square (.fixed Λ) v x y) ≤
      positionPrefactor ν δ v * (2 + distance .square x y)^(-positionRate ν * sq v / β) := by
  obtain ⟨n,hs,hl⟩ := square_scale hδ hr hcl
  have hp := lt_of_lt_of_le zero_lt_one hb
  apply (position_at_scale hn hν hp hv hnv n hs).trans
  let d := min 1 δ / 2
  have hd : 0 < min 1 d := by unfold d; positivity
  have hL : 0 ≤ cutoffLoss d := by
    apply add_nonneg zero_le_one
    apply log_nonneg
    rw [le_div_iff₀ hd]
    linarith only [min_le_left (1:ℝ) d]
  have ht : log (2 + distance .square x y) ≤ (n:ℝ) + β * cutoffLoss d :=
    hl.trans (add_le_add_right (le_mul_of_one_le_left hL hb) _)
  have hh := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (positionRate_pos hν).le (sq_nonneg' v))
  rw [positionPrefactor,rpow_def_of_pos (by linarith : 0 < 2 + distance .square x y),
    ← exp_add,exp_le_exp]
  unfold d at hh
  field_simp
  linarith only [hh]

theorem position_upper (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hν : ∀ i, 0 < ν i) (hb : 1 ≤ β) (hv : dualVector .square v) (hnv : v ≠ 0)
    (hr : 1 ≤ distance .square x y) (hδ : 0 < δ)
    (hcl : interiorAt .square (.fixed Λ) x (δ * distance .square x y) ∨
           interiorAt .square (.fixed Λ) y (δ * distance .square x y)) :
    law Λ ν w β (position .square (.fixed Λ) v x y) ≤
      positionPrefactor ν δ v * (2 + distance .square x y)^(-positionRate ν * sq v / β) := by
  rcases hcl with hx | hy
  · exact position_upper_left hn hν hb hv hnv hr hδ hx
  · have hs : position .square (.fixed Λ) v x y = position .square (.fixed Λ) v y x := by
      funext s
      simp only [position,angle,zero_smul,sub_zero]
      rw [← cos_neg]
      congr 1
      simp [dot]
      ring
    rw [hs,← distance_symm]
    rw [← distance_symm] at hr hy
    exact position_upper_left hn hν hb hv hnv hr hδ hy

lemma position_upper_of_le (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hν : ∀ i, 0 < ν i) (hb : 1 ≤ β) {c : ℝ} (hc : c ≤ positionRate ν)
    (hv : dualVector .square v) (hnv : v ≠ 0)
    (hr : 1 ≤ distance .square x y) (hδ : 0 < δ)
    (hcl : interiorAt .square (.fixed Λ) x (δ * distance .square x y) ∨
           interiorAt .square (.fixed Λ) y (δ * distance .square x y)) :
    law Λ ν w β (position .square (.fixed Λ) v x y) ≤
      positionPrefactor ν δ v * (2 + distance .square x y)^(-c * sq v / β) := by
  apply (position_upper hn hν hb hv hnv hr hδ hcl).trans
  apply mul_le_mul_of_nonneg_left _ (positionPrefactor_pos _ _ _).le
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc)
    (sq_nonneg' v)) (by linarith)

end Orientation.Ext.Square
