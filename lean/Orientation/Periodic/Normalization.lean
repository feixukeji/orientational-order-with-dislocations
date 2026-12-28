import Orientation.Periodic.Coercivity
import Orientation.General.Normalization
import Orientation.General.Response

/-! Periodic normalization for every affine tilt, and the finite-volume
Hessian identity. Zero slips lie in the window for all displacements. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w : Core} {w₀ β : ℝ}

abbrev baseMeasure (g : Geometry) (n : ℕ) : Measure (Sample g n) :=
  Measure.count.prod (volume.restrict (cell (mobile (.periodic n))))

instance periodic_sfinite (g : Geometry) (n : ℕ) : SFinite (measure g (.periodic n)) := by
  unfold measure
  infer_instance

lemma ae_section (g : Geometry) (n : ℕ) :
    ∀ᵐ p ∂measure g (.periodic n), p.2 ∈ cell _ ∧ p ∈ window g (.periodic n) := by
  have ha : ∀ᵐ p ∂baseMeasure g n, p.2 ∈ cell _ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable _))
  exact (ae_restrict_of_ae ha).and (ae_restrict_mem (window_measurable g (.periodic n)))

lemma integrable_tail {c K : ℝ} (hc : 0 < c) (m : ℕ) {f : Sample g n → ℝ}
    (hf : Measurable f) (hnn : ∀ p, 0 ≤ f p)
    (hu : ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.periodic n) →
      f p ≤ exp (K - c * ‖p.1‖^2)) :
    Integrable (fun p => f p * (1+‖p.1‖)^m) (measure g (.periodic n)) := by
  have ht := (slipTail ↥(bonds g (.periodic n)) c K 0 hc m).comp_fst
    (volume.restrict (cell (mobile (.periodic n))))
  refine (ht.restrict (s := window g (.periodic n))).mono' ?_ ?_
  · exact (hf.mul ((measurable_const.add measurable_fst.norm).pow_const m)).aestronglyMeasurable
  filter_upwards [ae_section g n] with p hp
  have hn := hnn p
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_right (hu p hp.1 hp.2) (by positivity)

theorem upper (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    (F : Strain) (t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.periodic n) →
      density g (.periodic n) (springs g ν) w β F t 0 p ≤ exp (K - c * ‖p.1‖^2) := by
  obtain ⟨c,K,hc,hl⟩ := lower hn hν hw.1 F t
  refine ⟨β*c,β*K,by positivity,fun p hp hwin => ?_⟩
  simp only [density,boltzmann]
  split
  · exact exp_nonneg _
  next hf =>
    have he := hl p hp hwin
    have hh (x i) : circuit (proj g n p) x i = circuit (field g n p) x i :=
      remove_circuit g n (field g n p) x i
    simp only [lowerEnergy,hh,field,proj,fill] at he
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left he hb.le,
      mul_le_mul_of_nonneg_left (core_lower hw hf) hb.le]

theorem moment (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    (F : Strain) (t : ℝ) (m : ℕ) :
    Integrable (fun p => density g (.periodic n) (springs g ν) w β F t 0 p *
      (1 + ‖p.1‖)^m) (measure g (.periodic n)) := by
  obtain ⟨_,_,hc,hu⟩ := upper hn hν hw hb F t
  exact integrable_tail hc m (density_measurable _ _ _ _ _ _ _ _)
    (density_nn _ _ _ _ _ _ _ _) hu

lemma vacuum_slip (g : Geometry) (z : Displacements n) : (fill g n (0,z)).2 = 0 := by
  funext e
  simp [fill,install]

lemma vacuum_spin (g : Geometry) (hn : 0 < n) (z : Displacements n) :
    theta g n (0,z) = 0 := by
  let u := fun x => phys g ((fill g n (0,z)).1 x)
  have hu : Torus n u := fun x t => congrArg (phys g) ((installed g (0,z)).1 x t)
  have he : field g n (0,z) = inc u := by
    funext e
    simp [field,raw,vacuum_slip,u]
  change spin g (.periodic n) (field g n (0,z)) = 0
  rw [he,spin_inc g hn hu]

lemma vacuum_mass (g : Geometry) (hn : 0 < n) :
    measure g (.periodic n) ({0} ×ˢ Set.univ) = 1 := by
  have hsub : ({0} ×ˢ Set.univ : Set (Sample g n)) ⊆ window g (.periodic n) := by
    rintro ⟨m,z⟩ ⟨hm,_⟩
    change m = 0 at hm
    subst m
    change theta g n (0,z) ∈ Set.Ico 0 (period g n)
    rw [vacuum_spin g hn]
    exact ⟨le_rfl,period_pos g hn⟩
  rw [measure,Measure.restrict_apply (MeasurableSet.singleton _ |>.prod MeasurableSet.univ),
    Set.inter_eq_self_of_subset_left hsub]
  simp [Measure.prod_prod,volume_cell]

lemma positive_integral (hn : 0 < n) {f : Sample g n → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hi : Integrable f (measure g (.periodic n))) (hv : ∀ z, 0 < f (0,z)) :
    0 < ∫ p, f p ∂measure g (.periodic n) := by
  apply (integral_pos_iff_support_of_nonneg hf hi).mpr
  apply lt_of_lt_of_le (b := measure g (.periodic n) ({0} ×ˢ Set.univ))
  · rw [vacuum_mass g hn]; exact zero_lt_one
  apply measure_mono
  rintro ⟨m,z⟩ ⟨hm,_⟩
  change m = 0 at hm
  subst m
  exact (hv z).ne'

theorem normalized_pos (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) : Normalized g (.periodic n) (springs g ν) w β := by
  intro F t
  have h := moment hn hν hw hb F t
  refine ⟨mul_pos ?_ ?_,h⟩
  · simp only [jacobian,mul_one]
    split <;> positivity
  · have hi : Integrable (density g (.periodic n) (springs g ν) w β F t 0)
        (measure g (.periodic n)) := by simpa using h 0
    apply positive_integral hn (density_nn _ _ _ _ _ _ _ _) hi
    intro z
    have he : coreCost g (.periodic n) w (fill g n (0,z)) = 0 := by
      simp [coreCost,vacuum_slip,circuit,hw.2.1]
    unfold fill at he
    simp only [density,boltzmann,he,ENNReal.zero_ne_top,↓reduceIte]
    exact exp_pos _

theorem normalized (hn : 4 ≤ n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) : Normalized g (.periodic n) (springs g ν) w β :=
  normalized_pos (by omega) hν hw hb

theorem hessian (hn : 4 ≤ n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) (F : Strain) :
    let D := Domain.periodic n
    let L := springs g ν
    let f := freeEnergy g D L w β F
    let gap := bareTotal g D L F / (n:ℝ)^2 - deriv (deriv f) 0
    let E := sample g D L w β 0
    let W := strainWork g D L F
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap = β / (n:ℝ)^2 * (E (fun s => W s ^ 2) - E W ^ 2) := by
  have hn' : 0 < n := by omega
  simpa only [size,Nat.cast_pow] using Ext.hessian (normalized hn hν hw hb) hb
    (show 0 < size (.periodic n) from pow_pos hn' _) F

end Orientation.Ext.Periodic
