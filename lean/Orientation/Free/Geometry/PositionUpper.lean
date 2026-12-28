import Orientation.Free.Geometry.Capacity

/-! Uniform upper power law for physical displacement characters on the
free section. The prefactor absorbs the bounded number of short scales;
there is no clearance condition. -/
noncomputable section
open Real
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ} {x y : T} {v : V}
  {ν : Dir → ℝ} {w : Core} {β : ℝ}

def positionRate (g : Geometry) (ν : Dir → ℝ) := 1 / (19200 * springSum g ν)

lemma positionRate_pos (hν : springOK g ν) : 0 < positionRate g ν :=
  div_pos zero_lt_one (mul_pos (by norm_num) (springSum_pos hν))

def positionPrefactor (g : Geometry) (ν : Dir → ℝ) : Prefactor := fun _ v =>
  exp (positionRate g ν * (cutoffLoss (1/2) + 14400) * sq v)

lemma positionPrefactor_pos (g : Geometry) (ν : Dir → ℝ) (δ : ℝ) (v : V) :
    0 < positionPrefactor g ν δ v := exp_pos _

private lemma rate_bound {s m q d t : ℝ} (hs : 0 < s) (hb : 0 < β)
    (hm : 14400 < m) (hq : 0 < q) (hd : 0 ≤ d) (hu : d ≤ 2400*s*m*q)
    (ht : (m-14400)*m*q^2/2 ≤ t^2) :
    -(t^2) / (4*(1200*s*β*m*q+β*d/2)) ≤ -(1/(19200*s)) * (m-14400) * q / β := by
  have hm' : 0 < m := by linarith
  have he : 4 * (1200*s*β*m*q+β*d/2) ≤ 9600*s*β*m*q := by
    linarith only [mul_le_mul_of_nonneg_left hu hb.le]
  rw [show -(1/(19200*s)) * (m-14400) * q / β = -((m-14400)*q) / (19200*s*β)
      by ring,neg_div,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hm.le) hq.le)).trans
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ 19200*s*β by positivity)]

theorem position_at_scale (hn : 0 < n) (h : Normalized g (.free n) (springs g ν) w β)
    (hν : springOK g ν) (hb : 0 < β) (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (hv : dualVector g v) (hnv : v ≠ 0) (m : ℕ)
    (hm : m = 0 ∨ 2 * (2:ℝ)^m ≤ radius x y) :
    law g n ν w β (position g (.free n) v x y) ≤
      exp (-positionRate g ν * ((m:ℝ)-14400) * sq v / β) := by
  have hs := springSum_pos hν
  have hq : 0 < sq v := lt_of_le_of_ne (sq_nonneg' _) fun he => hnv (sq_eq_zero.mp he.symm)
  rcases le_or_gt (m:ℝ) 14400 with hsmall | hlarge
  · apply (variational_upper hn h hb hx hy hv 0 1 (by norm_num)).trans
    rw [exp_le_exp]
    have hd : 0 ≤ stiffness g n ν 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine le_trans (b := 0) (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)) ?_
    exact div_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (positionRate_pos hν).le) (sub_nonpos.mpr hsmall)) hq.le) hb.le
  · have hm' : 0 < (m:ℝ) := by linarith
    have hdist := hm.resolve_left (by intro h0; simp [h0] at hm')
    let U := testDisp x m v
    have hd : 0 ≤ stiffness g n ν U := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (variational_upper hn h hb hx hy hv U (1200*springSum g ν*β*m*sq v)
      (by positivity)).trans
    rw [exp_le_exp]
    exact rate_bound hs hb hlarge hq hd (test_stiffness hν n x m v) (test_work g hn hx hy m v hdist)

lemma distance_le_radius (g : Geometry) (x y : T) : distance g x y ≤ 2 * radius x y := by
  cases g
  · have he : distance .tri x y = radius x y := by rw [radius,← lat_sub]; rfl
    rw [he]
    have : 0 ≤ radius x y := sqrt_nonneg _
    linarith
  · exact Square.distance_le_radius x y

theorem position_upper (hn : 0 < n) (h : Normalized g (.free n) (springs g ν) w β)
    (hν : springOK g ν) (hb : 1 ≤ β) (hx : sites (.free n) x) (hy : sites (.free n) y)
    (hv : dualVector g v) (hnv : v ≠ 0) (hr : 1 ≤ distance g x y) (δ : ℝ) :
    law g n ν w β (position g (.free n) v x y) ≤
      positionPrefactor g ν δ v * (2 + distance g x y)^(-positionRate g ν * sq v / β) := by
  obtain ⟨m,hm,hl⟩ := choose_scale (by norm_num : (0:ℝ) < 1/2) hr
  have hs : m = 0 ∨ 2 * (2:ℝ)^m ≤ radius x y := by
    apply hm.imp_right
    intro he
    rw [min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)] at he
    linarith [distance_le_radius g x y]
  have hp : 0 < β := lt_of_lt_of_le zero_lt_one hb
  apply (position_at_scale hn h hν hp hx hy hv hnv m hs).trans
  have hc : 0 ≤ cutoffLoss (1/2) + 14400 := by
    unfold cutoffLoss
    have ht : 1 ≤ (6:ℝ) / min 1 (1/2) := by norm_num
    linarith [log_nonneg ht]
  have hh : log (2 + distance g x y) ≤
      (m:ℝ) - 14400 + β * (cutoffLoss (1/2) + 14400) := by
    linarith only [hl,le_mul_of_one_le_left hc hb]
  have hm' := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (positionRate_pos hν).le (sq_nonneg' v))
  rw [positionPrefactor,rpow_def_of_pos (by linarith : 0 < 2 + distance g x y),
    ← exp_add,exp_le_exp]
  field_simp
  linarith only [hm']

theorem position_upper_of_le (hn : 2 ≤ n) (h : Normalized g (.free n) (springs g ν) w β)
    (hν : springOK g ν) (hb : 1 ≤ β) {c : ℝ} (hc : c ≤ positionRate g ν)
    (hv : dualVector g v) (hnv : v ≠ 0) (hx : sites (.free n) x) (hy : sites (.free n) y)
    (hr : 1 ≤ distance g x y) (δ : ℝ) :
    law g n ν w β (position g (.free n) v x y) ≤
      positionPrefactor g ν δ v * (2 + distance g x y)^(-c * sq v / β) := by
  apply (position_upper (by omega) h hν hb hx hy hv hnv hr δ).trans
  apply mul_le_mul_of_nonneg_left _ (positionPrefactor_pos _ _ _ _).le
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc)
    (sq_nonneg' _)) (by linarith)

end Orientation.Ext.Free
