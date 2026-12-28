import Orientation.General.Weights
import Mathlib.Probability.Moments.MGFAnalytic

/-! The Hessian on any of the three integration domains. The variance
formula keeps the mean term, so the choice of winding interval is immaterial. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace Orientation.Ext

def ensemble (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ) :=
  (measure g D).withDensity (fun p => ENNReal.ofReal (density g D L w β 0 0 0 p))

def strainWork (g : Geometry) (D : Domain) (L : Law) (F : Strain) (s : Config) :=
  work g D L F (distortion g D s)

def tilt (g : Geometry) (D : Domain) (L : Law) (β : ℝ) (F : Strain) (p : Draw g D) :=
  -β * strainWork g D L F (install g D 0 p)

variable {g : Geometry} {D : Domain} {L : Law} {w : Core} {β : ℝ}

lemma integral_ensemble (f : Draw g D → ℝ) :
    (∫ p, f p ∂ensemble g D L w β) = ∫ p, density g D L w β 0 0 0 p * f p ∂measure g D := by
  rw [ensemble,integral_withDensity_eq_integral_toReal_smul
    (density_measurable g D L w β 0 0 0).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nn g D L w β 0 0 0 _),smul_eq_mul]

lemma density_tilt (F : Strain) (t : ℝ) (p : Draw g D) :
    density g D L w β 0 0 0 p * exp (t * tilt g D L β F p) =
    exp (β * bareTotal g D L F / 2 * t^2) * density g D L w β F t 0 p := by
  simp only [density,boltzmann,tilt,strainWork]
  split
  · simp
  · rw [← exp_add,← exp_add]
    congr 1
    ring

lemma Normalized.expSet (h : Normalized g D L w β) (F : Strain) :
    interior (integrableExpSet (tilt g D L β F) (ensemble g D L w β)) = Set.univ := by
  suffices integrableExpSet (tilt g D L β F) (ensemble g D L w β) = Set.univ by simp [this]
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun p => exp (t * tilt g D L β F p)) (ensemble g D L w β)
  rw [ensemble,integrable_withDensity_iff (density_measurable g D L w β 0 0 0).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nn g D L w β 0 0 0 _)]
  simp_rw [mul_comm (exp _) (density _ _ _ _ _ _ _ _ _),density_tilt]
  exact (h.integrable F t).const_mul _

lemma mgf_mass (F : Strain) (t : ℝ) :
    mgf (tilt g D L β F) (ensemble g D L w β) t =
    exp (β * bareTotal g D L F / 2 * t^2) * mass g D L w β F t 0 := by
  rw [mgf,integral_ensemble]
  simp_rw [density_tilt]
  rw [integral_const_mul,mass]

lemma Normalized.cgf (h : Normalized g D L w β) (F : Strain) :
    freeEnergy g D L w β F = fun t =>
      (-log (jacobian g D) + (β * bareTotal g D L F / 2) * t^2 -
        ProbabilityTheory.cgf (tilt g D L β F) (ensemble g D L w β) t) / (β * size D) := by
  funext t
  have hm := h.mass_pos F t
  rw [freeEnergy,Z,log_mul h.jac_pos.ne' hm.ne',ProbabilityTheory.cgf,mgf_mass,
    log_mul (exp_pos _).ne' hm.ne',log_exp]
  ring

private lemma second_formula (A B N : ℝ) (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ) :
    let φ := fun t => (A+B*t^2-f t)/N
    ContDiff ℝ 2 φ ∧ deriv (deriv φ) 0 = (2*B - iteratedDeriv 2 f 0) / N := by
  have hc : ContDiff ℝ 2 f := hf.contDiff
  constructor
  · fun_prop
  · have hd : deriv (fun t => (A+B*t^2-f t)/N) = fun t => (2*B*t - deriv f t)/N := by
      funext t
      have h := (((((hasDerivAt_id' t).pow 2).const_mul B).const_add A).sub
        (hf t (Set.mem_univ _)).differentiableAt.hasDerivAt).div_const N
      erw [h.deriv]
      norm_num
      ring
    rw [hd,iteratedDeriv_succ,iteratedDeriv_one]
    have h := (((hasDerivAt_id' (0:ℝ)).const_mul (2*B)).sub
      (hf 0 (Set.mem_univ _)).deriv.differentiableAt.hasDerivAt).div_const N
    simpa using h.deriv

theorem hessian (h : Normalized g D L w β) (hb : 0 < β) (hn : 0 < size D) (F : Strain) :
    let f := freeEnergy g D L w β F
    let gap := bareTotal g D L F / size D - deriv (deriv f) 0
    let E := sample g D L w β 0
    let W := strainWork g D L F
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap = β / size D * (E (fun s => W s ^ 2) - E W ^ 2) := by
  have ha : AnalyticOnNhd ℝ (cgf (tilt g D L β F) (ensemble g D L w β)) Set.univ := by
    rw [← h.expSet F]
    exact analyticOnNhd_cgf
  have ht : 0 ∈ interior (integrableExpSet (tilt g D L β F) (ensemble g D L w β)) := by
    rw [h.expSet]; trivial
  have hN : (0:ℝ) < size D := by exact_mod_cast hn
  let V₂ := iteratedDeriv 2 (cgf (tilt g D L β F) (ensemble g D L w β)) 0
  have hp : 0 ≤ V₂ := by
    unfold V₂
    rw [iteratedDeriv_two_cgf_eq_integral ht]
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_nonneg _)) mgf_nonneg
  have hm : mgf (tilt g D L β F) (ensemble g D L w β) 0 = mass g D L w β 0 0 0 := by
    rw [mgf,integral_ensemble]
    simp [mass]
  have he : V₂ = β^2 * (sample g D L w β 0 (fun s => strainWork g D L F s ^ 2) -
      sample g D L w β 0 (strainWork g D L F) ^ 2) := by
    unfold V₂
    rw [iteratedDeriv_two_cgf ht,deriv_cgf ht,hm,integral_ensemble,integral_ensemble]
    simp only [zero_mul,exp_zero,mul_one,tilt,mul_pow,neg_sq,sample]
    simp_rw [mul_left_comm (density g D L w β 0 0 0 _) (β^2),
      mul_left_comm (density g D L w β 0 0 0 _) (-β)]
    rw [integral_const_mul,integral_const_mul]
    ring
  have hc := second_formula (-log (jacobian g D)) (β * bareTotal g D L F / 2) (β * size D) _ ha
  rw [h.cgf F]
  refine ⟨hc.1,?_⟩
  rw [hc.2,show bareTotal g D L F / size D - (2 * (β * bareTotal g D L F / 2) - V₂) /
      (β * size D) = V₂ / (β * size D) by field_simp; ring]
  refine ⟨div_nonneg hp (by positivity),?_⟩
  rw [he]
  field_simp

theorem response_of_work (h : Normalized g D L w β) (hb : 0 < β) (hn : 0 < size D)
    {C ε : ℝ} (hw : ∀ F, sample g D L w β 0 (fun s => strainWork g D L F s ^ 2) ≤
      C * size D * ε * symSq F) : Response g D L w β C ε := by
  intro F
  obtain ⟨hf,hp,he⟩ := hessian h hb hn F
  have hN : (0:ℝ) < size D := by exact_mod_cast hn
  refine ⟨hf,hp,he.le.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans (hw F))
    (show 0 ≤ β / size D by positivity)).trans_eq (by field_simp)

end Orientation.Ext
