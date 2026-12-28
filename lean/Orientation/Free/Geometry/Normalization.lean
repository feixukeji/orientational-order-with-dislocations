import Orientation.Free.Geometry.Coercivity
import Orientation.Free.Geometry.Gauge
import Orientation.General.Normalization
import Orientation.General.Response

/-! All polynomial moments on the free window and normalization for
both spring models, including hard core exclusions and affine tilts. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ENNReal Pointwise
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w : Core} {w₀ β : ℝ}

abbrev baseMeasure (g : Geometry) (n : ℕ) : Measure (Sample g n) :=
  Measure.count.prod (volume.restrict (cell (mobile (.free n))))

instance free_sfinite (g : Geometry) (n : ℕ) : SFinite (measure g (.free n)) := by
  unfold measure
  infer_instance

lemma ae_section (g : Geometry) (n : ℕ) :
    ∀ᵐ p ∂measure g (.free n), p.2 ∈ cell _ ∧ p ∈ window g (.free n) := by
  have ha : ∀ᵐ p ∂baseMeasure g n, p.2 ∈ cell _ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable _))
  exact (ae_restrict_of_ae ha).and (ae_restrict_mem (window_measurable g (.free n)))

lemma integrable_tail {c K : ℝ} (hc : 0 < c) (m : ℕ) {f : Sample g n → ℝ}
    (hf : Measurable f) (hnn : ∀ p, 0 ≤ f p)
    (hu : ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.free n) →
      f p ≤ exp (K - c * ‖p.1‖^2)) :
    Integrable (fun p => f p * (1+‖p.1‖)^m) (measure g (.free n)) := by
  have ht := (slipTail ↥(bonds g (.free n)) c K 0 hc m).comp_fst
    (volume.restrict (cell (mobile (.free n))))
  refine (ht.restrict (s := window g (.free n))).mono' ?_ ?_
  · exact (hf.mul ((measurable_const.add measurable_fst.norm).pow_const m)).aestronglyMeasurable
  filter_upwards [ae_section g n] with p hp
  have hn := hnn p
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_right (hu p hp.1 hp.2) (by positivity)

theorem upper (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w) (hb : 0 < β)
    (F : Strain) (t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample g n, p.2 ∈ cell _ → p ∈ window g (.free n) →
      density g (.free n) (springs g ν) w β F t 0 p ≤ exp (K - c * ‖p.1‖^2) := by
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
    Integrable (fun p => density g (.free n) (springs g ν) w β F t 0 p *
      (1 + ‖p.1‖)^m) (measure g (.free n)) := by
  obtain ⟨_,_,hc,hu⟩ := upper hn hν hw hb F t
  exact integrable_tail hc m (density_measurable _ _ _ _ _ _ _ _)
    (density_nn _ _ _ _ _ _ _ _) hu

lemma vacuum_slip (g : Geometry) (z : Displacements n) : (fill g n (0,z)).2 = 0 := by
  funext e
  simp [fill,install]

lemma density_invariant (hn : 0 < n) (g : Geometry) (ν : Dir → ℝ) (w : Core)
    (β : ℝ) (F : Strain) (t : ℝ) :
    Invariant (gauge g n) (density g (.free n) (springs g ν) w β F t 0) := by
  intro v hv p
  have he := proj_gauge hn hv p
  have hh (e : Bond) (h : e ∈ bonds g (.free n)) :
      proj g n p e = proj g n (v+p) e := he _ h
  have hel : localElastic g (.free n) (springs g ν) (proj g n p) =
      localElastic g (.free n) (springs g ν) (proj g n (v+p)) := by
    simp only [springs,localElastic]
    congr 1
    exact sum_congr rfl fun e h => by rw [hh e h]
  have hw : work g (.free n) (springs g ν) F (proj g n p) =
      work g (.free n) (springs g ν) F (proj g n (v+p)) := by
    simp only [springs,work]
    exact sum_congr rfl fun e h => by rw [hh e h]
  change boltzmann _ _ _ _ _ _ _ (fill g n (v+p)) = boltzmann _ _ _ _ _ _ _ (fill g n p)
  unfold proj at hel hw
  simp only [boltzmann,hel,hw,core_gauge hv p w]

lemma positive_integral (hn : 0 < n) {f : Sample g n → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hi : Integrable f (measure g (.free n))) (hg : Invariant (gauge g n) f)
    (hv : ∀ z, 0 < f (0,z)) : 0 < ∫ p, f p ∂measure g (.free n) := by
  apply (integral_pos_iff_support_of_nonneg hf hi).mpr
  have hm : MeasurableSet (domain g n) :=
    (MeasurableSet.univ.prod (cell_measurable _)).inter (window_measurable g _)
  rw [restrict_domain,Measure.restrict_apply' hm]
  have hinv (m : gauge g n) : m +ᵥ Function.support f = Function.support f := by
    ext p
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change f ((-m).val+p) ≠ 0 ↔ f p ≠ 0
    rw [hg _ (-m).property]
  let _ := gauge_countable g n
  apply pos_iff_ne_zero.mpr
  intro h
  have hz := (fundamental g hn).measure_zero_of_invariant _ hinv h
  have hsub : ({0} ×ˢ cell (mobile (.free n)) : Set (Sample g n)) ⊆ Function.support f := by
    rintro ⟨m,z⟩ ⟨hm,_⟩
    change m = 0 at hm
    subst m
    exact (hv z).ne'
  have hh := measure_mono_null hsub hz
  simp [ambient,Measure.prod_prod,volume_cell] at hh

theorem normalized_pos (hn : 0 < n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) : Normalized g (.free n) (springs g ν) w β := by
  intro F t
  have h := moment hn hν hw hb F t
  refine ⟨mul_pos ?_ ?_,h⟩
  · exact jacobian_pos g hn
  · have hi : Integrable (density g (.free n) (springs g ν) w β F t 0)
        (measure g (.free n)) := by simpa using h 0
    apply positive_integral hn (density_nn _ _ _ _ _ _ _ _) hi (density_invariant hn _ _ _ _ _ _)
    intro z
    have he : coreCost g (.free n) w (fill g n (0,z)) = 0 := by
      simp [coreCost,vacuum_slip,circuit,hw.2.1]
    unfold fill at he
    simp only [density,boltzmann,he,ENNReal.zero_ne_top,↓reduceIte]
    exact exp_pos _

theorem normalized (hn : 2 ≤ n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) : Normalized g (.free n) (springs g ν) w β :=
  normalized_pos (by omega) hν hw hb

theorem hessian (hn : 2 ≤ n) (hν : springOK g ν) (hw : coreOK g w₀ w)
    (hb : 0 < β) (F : Strain) :
    let D := Domain.free n
    let L := springs g ν
    let f := freeEnergy g D L w β F
    let gap := bareTotal g D L F / (n:ℝ)^2 - deriv (deriv f) 0
    let E := sample g D L w β 0
    let W := strainWork g D L F
    ContDiff ℝ 2 f ∧ 0 ≤ gap ∧ gap = β / (n:ℝ)^2 * (E (fun s => W s ^ 2) - E W ^ 2) := by
  have hn' : 0 < n := by omega
  simpa only [size,Nat.cast_pow] using Ext.hessian (normalized hn hν hw hb) hb
    (show 0 < size (.free n) from pow_pos hn' _) F


end Orientation.Ext.Free
