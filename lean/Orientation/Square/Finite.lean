import Orientation.General.SquareBounds
import Orientation.General.SquareLower
import Orientation.General.Orientation
import Orientation.Square.PositionUpper
import Orientation.Square.Spectrum

/-! All finite-volume assertions of Theorem 4, with a common choice of
constants. The fixed set can be any nonempty finite set of vertices. -/
noncomputable section
open Real
namespace Orientation.Ext.Square

def FiniteResult (ν : Dir → ℝ) (w : Core) (β C c ε : ℝ) (K : Prefactor) :=
  ∀ Λ : Region, Λ.Nonempty →
    Ext.Finite .square (.fixed Λ) (.springs ν) w β C c ε K ∧
    Response .square (.fixed Λ) (.springs ν) w β C ε

private lemma assemble {Λ : Region} (hΛ : Λ.Nonempty)
    {ν : Dir → ℝ} {w : Core} {β B A C c ε η : ℝ} (hν : ∀ i, 0 < ν i)
    (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hc : Characteristic Λ ν w β A η) (hβ : 1 ≤ β) (hA : 0 < A)
    (he : 0 ≤ η) (ht : η ≤ A/β) (he' : 2*η ≤ ε)
    (h₁ : 72 * (6752*A) ≤ C) (h₂ : 2800 ≤ C) (h₃ : strainConstant ν ≤ C)
    (hB : B ≤ C) (hr : c ≤ positionRate ν)
    (hp : ∀ v, dualVector .square v → ∀ x y, (2+distance .square x y)^(-B*sq v/β) ≤
      law Λ ν w β (position .square (.fixed Λ) v x y)) :
    Ext.Finite .square (.fixed Λ) (.springs ν) w β C c ε (positionPrefactor ν) ∧
    Response .square (.fixed Λ) (.springs ν) w β C ε := by
  have hb := zero_lt_one.trans_le hβ
  have hC : 0 ≤ C := by linarith
  have hed : 6752*A ≤ C := by linarith
  have hq := hc.charge hn hb hA.le he
  have ho := orientation_of_moments hn hb (C := 6752*A) (by positivity)
    (fun x _ => hc.rotation hn hb hA.le he ht x)
  refine ⟨⟨hn,?_,?_,?_,spectrum_bound_of_le hc hn hb hA.le he hΛ ?_,?_⟩,?_⟩
  · intro D hd G
    exact (hc.edge hn hb hA.le he ht D hd G).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hed hb.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg' _))
  · intro x y hx hy
    obtain ⟨h,h',h''⟩ := ho x y hx hy
    have hle := div_le_div_of_nonneg_right h₁ hb.le
    exact ⟨h.trans hle,(sub_le_sub_left hle _).trans h',(sub_le_sub_left hle _).trans h''⟩
  · intro A' h
    have hm : 0 ≤ Ext.cost .square (.fixed Λ) A' h := by
      obtain ⟨_,_,h₀,_,_,h'⟩ := face_phase Λ A' h
      exact h₀.trans h'
    exact (hq A' h).trans (mul_le_mul_of_nonneg_right he' hm)
  · exact mul_le_mul h₂ (by linarith) he hC
  · intro v hv hnv x y _ _ _ r hxy
    refine ⟨le_trans (rpow_le_rpow_of_exponent_le (by linarith) ?_) (hp v hv x y),
      fun δ hδ hcl => position_upper_of_le hn hν hβ hr hv hnv hxy hδ hcl⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hB)
      (sq_nonneg' _)) hb.le
  · intro F
    obtain ⟨hf,hp',hm⟩ := hc.response hn hb hA.le he hν hΛ F
    exact ⟨hf,hp',hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right h₃ hb.le) he' (by positivity) (by positivity))
      (sym_nonneg _))⟩

theorem finite_explicit {ν : Dir → ℝ} (hν : ∀ i, 0 < ν i) (M : ℝ) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ w₀ w, coreOK .square w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀*l⁻¹*log (2/l) ≤ β → let ε := C * exp (-c*l*β)
    C < β ∧ M ≤ C ∧ FiniteResult ν w β C c ε (positionPrefactor ν) ∧
    ∃ A η : ℝ, 0 < A ∧ 0 ≤ η ∧ 2*η ≤ ε ∧ ∀ Λ, Characteristic Λ ν w β A η := by
  obtain ⟨A,a,T,hA,ha,hT,hj⟩ := joint_characteristic hν
  obtain ⟨T',B,hT',hB,hp⟩ := position_lower hν
  have hs := strainConstant_pos hν
  have hM := abs_nonneg M
  let C := 72 * (6752*A) + 2800 + strainConstant ν + B + |M|
  let c := min a (positionRate ν)
  have hC : 0 < C := by unfold C; positivity
  have hC' : 1 ≤ C := by unfold C; linarith
  have hrate := positionRate_pos hν
  obtain ⟨T₀,h₀,ht⟩ := beta_threshold a 1 (T+C) ha zero_lt_one
  refine ⟨max T₀ T',C,c,lt_max_of_lt_left h₀,hC,lt_min ha hrate,?_⟩
  intro w₀ w hw l β hβ ε
  have hl : 0 < l := lt_min zero_lt_one hw.1
  have hl' : l ≤ 1 := min_le_left _ _
  have hm : 0 ≤ log (2/l) := log_nonneg ((le_div_iff₀ hl).mpr (by linarith))
  have cut (t : ℝ) (h : t ≤ max T₀ T') : t*l⁻¹*log (2/l) ≤ β :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hm).trans hβ
  obtain ⟨hb,ht',he⟩ := ht l β hl hl' (cut _ (le_max_left _ _))
  have hbig : C < β := by linarith [mul_le_mul_of_nonneg_right hl' hb.le]
  have H := hj _ _ hw β hb (by change T ≤ l * β; linarith)
  let η := A * exp (-a*l*β)
  have hη : 0 ≤ η := by unfold η; positivity
  have he' : 2*η ≤ ε := by
    unfold η ε
    rw [← mul_assoc]
    apply mul_le_mul (by unfold C; linarith) _ (exp_nonneg _) hC.le
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) hl.le) hb.le)
  refine ⟨hbig,by unfold C; linarith [le_abs_self M],?_,A,η,hA,hη,he',H⟩
  intro Λ hΛ
  apply assemble hΛ hν (normalized Λ hν hw hb) (H Λ) (hC'.trans hbig.le) hA hη _ he'
    _ _ _ _ (min_le_right _ _) (hp _ _ hw β (cut _ (le_max_right _ _)) Λ)
  · rw [le_div_iff₀ hb]
    change A * exp (-a*l*β) * β ≤ A
    linarith only [mul_le_mul_of_nonneg_left he hA.le]
  all_goals unfold C; linarith

theorem finite_volume {ν : Dir → ℝ} (hν : ∀ i, 0 < ν i) :
    LowTemperature .square (FiniteResult ν) := by
  obtain ⟨C₀,C,c,h₀,hC,hc,H⟩ := finite_explicit hν 1
  exact ⟨C₀,C,c,h₀,hC,hc,positionPrefactor ν,positionPrefactor_pos ν,
    fun w₀ w hw β hβ => (H w₀ w hw β hβ).2.2.1⟩

end Orientation.Ext.Square
