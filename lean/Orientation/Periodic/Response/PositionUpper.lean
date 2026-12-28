import Orientation.Periodic.Response.Capacity

/-! The upper position bound for every choice of a shortest lift, with
no bulk restriction. The selected profile fits in a single torus chart. -/
noncomputable section
open Real
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {x y : T} {v : V}
  {ν : Dir → ℝ} {w : Core} {β w₀ : ℝ}

def positionRate (g : Geometry) (ν : Dir → ℝ) := 1 / (2400 * springSum g ν)

lemma positionRate_pos (hν : springOK g ν) : 0 < positionRate g ν :=
  div_pos zero_lt_one (mul_pos (by norm_num) (springSum_pos hν))

def positionPrefactor (g : Geometry) (ν : Dir → ℝ) : Prefactor := fun _ v =>
  exp (positionRate g ν * cutoffLoss (1/32) * sq v)

lemma positionPrefactor_pos (g : Geometry) (ν : Dir → ℝ) (δ : ℝ) (v : V) :
    0 < positionPrefactor g ν δ v := exp_pos _

theorem position_at_scale (hn : 4 ≤ n)
    (h : Normalized g (.periodic n) (springs g ν) w β) (hν : springOK g ν)
    (hb : 0 < β) (hs : shortest g (.periodic n) x y) (hv : dualVector g v)
    (hnv : v ≠ 0) (m : ℕ) (hm : m = 0 ∨ 2 * (2:ℝ)^m ≤ 1/32 * distance g x y) :
    law g n ν w β (position g (.periodic n) v x y) ≤
      exp (-positionRate g ν * m * sq v / β) := by
  have hn' : 0 < n := by omega
  by_cases hz : m = 0
  · subst m
    simpa [dot] using variational_upper hn' h hb hv x y (U := 0)
      (by intro _ _; rfl) 1 (by norm_num)
  have hm' := hm.resolve_left hz
  have hsmall : 2 * (2:ℝ)^m ≤ (n:ℝ)/16 := by linarith [diameter hn' hs]
  have hr : 2 * (2:ℝ)^m ≤ distance g x y / 2 := by
    have : 0 ≤ distance g x y := sqrt_nonneg _
    linarith
  have hS := springSum_pos hν
  have hV : 0 < sq v := lt_of_le_of_ne (sq_nonneg' _) fun he => hnv (sq_eq_zero.mp he.symm)
  let b := 300 * springSum g ν * β * m * sq v
  have hp : 0 < b := by unfold b; positivity
  have hU : 0 ≤ stiffness g n ν (torusTest n x m v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (variational_upper hn' h hb hv x y (torus_test n x m v) b hp).trans
  rw [test_work hn' hs hr,exp_le_exp,show -positionRate g ν * m * sq v / β =
    -((m:ℝ)*sq v) / (2400 * springSum g ν * β) by unfold positionRate; ring,
    neg_div,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (test_stiffness hν hn hsmall x v)
    (show 0 ≤ β*m*sq v by positivity)
  unfold b
  linarith only [hh]

theorem position_upper (hn : 4 ≤ n) (h : Normalized g (.periodic n) (springs g ν) w β)
    (hν : springOK g ν) (hb : 1 ≤ β) (hs : shortest g (.periodic n) x y)
    (hv : dualVector g v) (hnv : v ≠ 0) (hr : 1 ≤ distance g x y) (δ : ℝ) :
    law g n ν w β (position g (.periodic n) v x y) ≤
      positionPrefactor g ν δ v * (2 + distance g x y)^(-positionRate g ν * sq v / β) := by
  obtain ⟨m,hm,hl⟩ := choose_scale (by norm_num : (0:ℝ) < 1/32) hr
  rw [min_eq_right (by norm_num : (1:ℝ)/32 ≤ 1)] at hm
  have hp := lt_of_lt_of_le zero_lt_one hb
  apply (position_at_scale hn h hν hp hs hv hnv m hm).trans
  have hc : 0 ≤ cutoffLoss (1/32) :=
    add_nonneg zero_le_one (log_nonneg (by norm_num))
  have ht := hl.trans (add_le_add_right (le_mul_of_one_le_left hc hb) _)
  have hh := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (positionRate_pos hν).le (sq_nonneg' v))
  rw [positionPrefactor,rpow_def_of_pos (by linarith : 0 < 2 + distance g x y),
    ← exp_add,exp_le_exp]
  field_simp
  linarith only [hh]

theorem position_upper_of_le (hn : 4 ≤ n)
    (h : Normalized g (.periodic n) (springs g ν) w β) (hν : springOK g ν)
    (hb : 1 ≤ β) {c : ℝ} (hc : c ≤ positionRate g ν)
    (hv : dualVector g v) (hnv : v ≠ 0) (hs : shortest g (.periodic n) x y)
    (hr : 1 ≤ distance g x y) (δ : ℝ) :
    law g n ν w β (position g (.periodic n) v x y) ≤
      positionPrefactor g ν δ v * (2 + distance g x y)^(-c * sq v / β) := by
  apply (position_upper hn h hν hb hs hv hnv hr δ).trans
  apply mul_le_mul_of_nonneg_left _ (positionPrefactor_pos _ _ _ _).le
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc)
    (sq_nonneg' _)) (by linarith)

theorem periodic_position_upper (hn : 4 ≤ n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 1 ≤ β) (hv : dualVector g v) (hnv : v ≠ 0)
    (hs : shortest g (.periodic n) x y) (hr : 1 ≤ distance g x y) (δ : ℝ) :
    sample g (.periodic n) (springs g ν) w β 0 (position g (.periodic n) v x y) ≤
      positionPrefactor g ν δ v * (2 + distance g x y)^(-positionRate g ν * sq v / β) :=
  position_upper hn (normalized hn hν hw (by linarith)) hν hb hs hv hnv hr δ

end Orientation.Ext.Periodic
