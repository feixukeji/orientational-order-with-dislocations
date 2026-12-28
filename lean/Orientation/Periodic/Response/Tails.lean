import Orientation.Periodic.Response.Tilt
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Pointwise recovery of a second moment from three cosines and finitely
many winding tilts. Round the point in the Gram coordinates. Outside a
fixed ball first project radially to its boundary, so the collection of
required integer translations stays finite. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {ν : Dir → ℝ}

lemma gram_bounds (hν : springOK g ν) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ x : Modes,
      L * ‖x‖^2 ≤ gram g ν x x ∧ gram g ν x x ≤ U * ‖x‖^2 := by
  let q := fun x => gram g ν x x
  have hq : Continuous q := by
    simp only [q,gram_sq]
    exact continuous_finsetSum _ fun i _ =>
      ((component g ν i).continuous_of_finiteDimensional).pow 2
  have hs := isCompact_sphere (0 : Modes) 1
  obtain ⟨L,hL,hl⟩ := hs.exists_forall_le' hq.continuousOn (a := 0) (by
    intro x hx
    exact gram_pos hν (by rintro rfl; simp at hx))
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨L,1+|M|,hL,by positivity,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ Metric.sphere (0 : Modes) 1 := by simp [y,norm_smul,hx]
  have he : q y = gram g ν x x / ‖x‖^2 := by
    simp only [q,y,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  have hu : q y ≤ 1+|M| :=
    (le_abs_self _).trans ((hm y hy).trans (by linarith [le_abs_self M]))
  have hh := hl y hy
  rw [he] at hh hu
  exact ⟨(le_div_iff₀ (by positivity)).mp hh,(div_le_iff₀ (by positivity)).mp hu⟩

def phaseLoss (x : Modes) := ∑ i, (1 - cos (2*π*x i))

lemma phaseLoss_nn (x : Modes) : 0 ≤ phaseLoss x :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (cos_le_one _)

def nearest (x : Modes) : Indices := fun i => round (x i)

lemma round_half (x : Modes) : ‖x-asReal (nearest x)‖ ≤ 1/2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  exact fun i => abs_sub_round (x i)

lemma round_cost (x : Modes) : ‖x-asReal (nearest x)‖^2 ≤ phaseLoss x := by
  have h (i : Fin 3) : (x i - round (x i) : ℝ)^2 ≤ 1 - cos (2*π*x i) := by
    let d := x i - (round (x i) : ℝ)
    have hd : |2*π*d| ≤ π := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π)]
      exact (mul_le_mul_of_nonneg_left (abs_sub_round (x i))
        (by positivity : (0:ℝ) ≤ 2*π)).trans_eq (by ring)
    have hc := Real.cos_le_one_sub_mul_cos_sq hd
    rw [show 2*π*d = 2*π*x i - round (x i) * (2*π) by unfold d; ring,
      Real.cos_sub_int_mul_two_pi] at hc
    have he : 2 / π^2 * (2*π*d)^2 = 8 * d^2 := by field_simp; ring
    change d^2 ≤ _
    unfold d at *
    linarith only [hc,he,sq_nonneg (x i - (round (x i):ℝ))]
  rw [← Real.le_sqrt (norm_nonneg _) (phaseLoss_nn _)]
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact (h i).trans (single_le_sum (f := fun i => 1-cos (2*π*x i))
    (fun _ _ => sub_nonneg.mpr (cos_le_one _)) (mem_univ i))

lemma nearest_nonzero {x : Modes} (h : nearest x ≠ 0) : 1/2 ≤ ‖x‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hm : (1:ℝ) ≤ |((nearest x i):ℝ)| := by
    have hl : (1:ℤ) ≤ |nearest x i| := by
      change nearest x i ≠ 0 at hi
      exact Int.add_one_le_of_lt (abs_pos.mpr hi)
    exact_mod_cast hl
  have hh : |x i - (nearest x i:ℝ)| ≤ 1/2 := abs_sub_round (x i)
  have hu : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  have hb := abs_sub_le (x i) 0 (x i - (nearest x i:ℝ))
  rw [sub_zero,sub_sub_cancel,zero_sub,abs_neg] at hb
  linarith

def shifts (R : ℝ) : Finset Indices :=
  Fintype.piFinset fun _ : Fin 3 => Icc (-⌈R+1⌉) (⌈R+1⌉ : ℤ)

lemma nearest_mem {x : Modes} {R : ℝ} (hx : ‖x‖ ≤ R) : nearest x ∈ shifts R := by
  have h (i : Fin 3) : |nearest x i| ≤ ⌈R+1⌉ := by
    have hh : |x i - (nearest x i:ℝ)| ≤ 1/2 := abs_sub_round (x i)
    have hu : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    have hb := abs_sub_le (x i) 0 (x i - (nearest x i:ℝ))
    rw [sub_zero,sub_sub_cancel,zero_sub,abs_neg] at hb
    have hf : |(nearest x i:ℝ)| ≤ (⌈R+1⌉:ℤ) := by linarith [Int.le_ceil (R+1)]
    exact_mod_cast hf
  exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (h i))

lemma gain_identity (g : Geometry) (ν : Dir → ℝ) (m : Indices) (x : Modes) :
    2 * gain g ν m x = gram g ν x x -
      gram g ν (x-asReal m) (x-asReal m) := by
  simp only [gain,map_sub,LinearMap.sub_apply]
  rw [gram_symm g ν (asReal m) x]; ring

private lemma large_gain {L : ℝ} (hl : 0 < L)
    (hL : ∀ y : Modes, L * ‖y‖^2 ≤ gram g ν y y)
    {x : Modes} (hx : x ≠ 0)
    (hc : 2 * gram g ν (x-asReal (nearest x)) (x-asReal (nearest x)) ≤ gram g ν x x)
    {t : ℝ} (ht : 1 ≤ t) :
    L / 16 ≤ gain g ν (nearest x) (t • x) ∧
    L / 8 * ‖t • x‖ ≤ gain g ν (nearest x) (t • x) := by
  have he : L/4 * ‖x‖^2 ≤ gain g ν (nearest x) x := by
    linarith only [hc,hL x,gain_identity g ν (nearest x) x]
  have hm : nearest x ≠ 0 := by
    intro h
    have hz : asReal (nearest x) = 0 := by ext i; simp [asReal,h]
    simp only [gain,hz,map_zero,zero_div,sub_zero] at he
    exact (not_lt_of_ge he) (by have := norm_pos_iff.mpr hx; positivity)
  have hq : 0 ≤ gram g ν (asReal (nearest x)) (asReal (nearest x)) :=
    (mul_nonneg hl.le (sq_nonneg _)).trans (hL _)
  have hg : t * gain g ν (nearest x) x ≤ gain g ν (nearest x) (t • x) := by
    simp only [gain,map_smul,LinearMap.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right ht hq]
  have ht' : 0 ≤ t := by linarith
  have hh := nearest_nonzero hm
  have h₁ : L/16 ≤ gain g ν (nearest x) x := by
    linarith only [he,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh 2) hl.le]
  have h₂ : L/8 * ‖x‖ ≤ gain g ν (nearest x) x := by
    linarith only [he,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh (norm_nonneg x)) hl.le]
  rw [norm_smul,Real.norm_of_nonneg ht']
  exact ⟨h₁.trans ((le_mul_of_one_le_left (by linarith) ht).trans hg),
    (by rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left h₂ ht').trans hg)⟩

private lemma alternatives {L U R : ℝ} (hl : 0 < L) (hu : 0 < U)
    (hR : 0 < R) (hbig : U ≤ L * R^2)
    (hL : ∀ y : Modes, L * ‖y‖^2 ≤ gram g ν y y)
    (hU : ∀ y : Modes, gram g ν y y ≤ U * ‖y‖^2) (x : Modes) :
    gram g ν x x ≤ 2*U * phaseLoss x ∨
      ∃ m ∈ shifts R, L/16 ≤ gain g ν m x ∧ L/8 * ‖x‖ ≤ gain g ν m x := by
  by_cases hx : ‖x‖ ≤ R
  · by_cases hc : gram g ν x x ≤ 2*U * phaseLoss x
    · exact Or.inl hc
    have hz : x ≠ 0 := by
      intro h
      apply hc
      rw [h,map_zero]
      exact mul_nonneg (by positivity) (phaseLoss_nn _)
    have hd : 2 * gram g ν (x-asReal (nearest x)) (x-asReal (nearest x)) ≤ gram g ν x x := by
      have hh := (hU _).trans (mul_le_mul_of_nonneg_left (round_cost x) hu.le)
      linarith only [hh,not_le.mp hc]
    exact Or.inr ⟨_,nearest_mem hx,by simpa using large_gain hl hL hz hd (le_refl 1)⟩
  · have hp := hR.trans (not_le.mp hx)
    let y := (R/‖x‖) • x
    have hy : ‖y‖ = R := by
      change ‖(R/‖x‖) • x‖ = _
      rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
    have hz : y ≠ 0 := norm_pos_iff.mp (hy.symm ▸ hR)
    have hd : 2 * gram g ν (y-asReal (nearest y)) (y-asReal (nearest y)) ≤ gram g ν y y := by
      have hh := (hU _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (round_half y) 2) hu.le)
      have hb := hL y
      rw [hy] at hb
      linarith only [hh,hbig,hb,hu]
    have h := large_gain hl hL hz hd (show 1 ≤ ‖x‖ / R by rw [le_div_iff₀ hR]; linarith)
    have he : (‖x‖/R) • y = x := by
      unfold y
      rw [← mul_smul,show ‖x‖ / R * (R / ‖x‖) = 1 by field_simp,one_smul]
    rw [he] at h
    exact Or.inr ⟨_,nearest_mem hy.le,h⟩

private lemma exp_recovery {L d t β : ℝ} (hl : 0 < L) (hb : 1 ≤ β) (hd : 0 ≤ d)
    (ha : L/16 ≤ t) (ht : L/8 * d ≤ t) :
    d^2 ≤ (32/L)^2 * (exp (-(L/32)*β) * exp (β*t)) := by
  rw [← exp_add]
  have hh : L/32*d ≤ exp (L/32*d) := by linarith [add_one_le_exp (L/32*d)]
  have he : exp (L/32*d)^2 ≤ exp (-(L/32)*β + β*t) := by
    rw [pow_two,← exp_add,exp_le_exp]
    linarith only [le_mul_of_one_le_left (show 0 ≤ t-L/32 by linarith) hb,ha,ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hh 2).trans he) (sq_nonneg _))
  exact le_of_eq (by field_simp)

theorem finite_tilt_bound (hν : springOK g ν) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ S : Finset Indices, ∀ β : ℝ, 1 ≤ β → ∀ x : Modes,
      gram g ν x x ≤ C * (phaseLoss x + exp (-c*β) * ∑ m ∈ S, exp (β * gain g ν m x)) := by
  obtain ⟨L,U,hl,hu,h⟩ := gram_bounds hν
  let R := 1 + U/L
  have hR : 0 < R := by unfold R; positivity
  have hbig : U ≤ L * R^2 := by
    have hh : L*R = L+U := by unfold R; field_simp
    have hr : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) hl.le]
  let C := 2*U + U*(32/L)^2
  refine ⟨C,L/32,by unfold C; positivity,by positivity,shifts R,fun β hb x => ?_⟩
  have hs : 0 ≤ ∑ m ∈ shifts R, exp (β * gain g ν m x) := sum_nonneg fun _ _ => exp_nonneg _
  have hc : 0 < C := by unfold C; positivity
  have hp := phaseLoss_nn x
  rw [mul_add]
  rcases alternatives hl hu hR hbig (fun y => (h y).1) (fun y => (h y).2) x with h₁|⟨m,hm,ha,ht⟩
  · exact le_add_of_le_of_nonneg (h₁.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hp)) (by positivity)
  · apply le_add_of_nonneg_of_le (mul_nonneg hc.le hp)
    have h₁ := exp_recovery hl hb (norm_nonneg x) ha ht
    apply ((h x).2.trans (mul_le_mul_of_nonneg_left h₁ hu.le)).trans
    rw [← mul_assoc]
    have hm' := single_le_sum (f := fun m => exp (β * gain g ν m x))
      (fun _ _ => exp_nonneg _) hm
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (mul_le_mul_of_nonneg_left hm' (exp_nonneg _)) (by positivity) hc.le

end Orientation.Ext.Periodic
