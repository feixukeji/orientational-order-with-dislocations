import Orientation.General.Gauge
import Orientation.General.Coercivity
import Orientation.General.Transfer

/-! Positive kernel comparison with respect to the fixed-exterior cell measure. -/
noncomputable section
open Real MeasureTheory
namespace Orientation.Ext

variable {g : Geometry} {Λ : Region}

def weightNorm (g : Geometry) (Λ : Region) (p : FixedDraw g Λ) :=
  ∑ e ∈ bonds g (.fixed Λ), sq (field g Λ p e)

lemma measurable_field (g : Geometry) (Λ : Region) (e : Bond) :
    Measurable (fun p => field g Λ p e) :=
  measurable_from_prod_countable_right fun m => (raw_cont g (.fixed Λ) 0 m e).measurable

lemma measurable_weightNorm (g : Geometry) (Λ : Region) :
    Measurable (weightNorm g Λ) := by
  apply Finset.measurable_fun_sum
  intro e _
  have h := measurable_field g Λ e
  exact (h.fst.mul h.fst).add (h.snd.mul h.snd)

lemma bond_dir {e : Bond} (he : e ∈ bonds g (.fixed Λ)) : e.2 ∈ dirs g :=
  (bond_mem e).mp he |>.1

lemma weightNorm_lower (g : Geometry) (Λ : Region) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : FixedDraw g Λ, p.2 ∈ cell (mobile (.fixed Λ)) →
      c * ‖p.1‖^2 - K ≤ weightNorm g Λ p := by
  let W := fun z => field g Λ (0,z)
  let X (v : (ArrayAt g Λ × ℝ) × Disp (mobile (.fixed Λ))) := v.1.2 • W v.2 - embed v.1.1
  let P := fun v => ∑ e ∈ bonds g (.fixed Λ), sq (X v e)
  have hp : Continuous P := by
    refine continuous_finsetSum _ fun e _ => ?_
    have he : Continuous (fun z => X z e) :=
      (continuous_fst.snd.smul ((raw_cont g (.fixed Λ) 0 0 e).comp continuous_snd)).sub
        ((embed_cont g Λ e).comp continuous_fst.fst)
    exact (he.fst.mul he.fst).add (he.snd.mul he.snd)
  have hpos (x : ArrayAt g Λ) (hx : x ≠ 0) (z : Disp (mobile (.fixed Λ))) :
      0 < P ((x,0),z) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg' _) ?_
    intro h
    apply hx
    apply embed_eq_zero
    funext e
    by_cases he : e ∈ bonds g (.fixed Λ)
    · have hz := sq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg' _).mp
        h.symm e he)
      simpa [X] using hz
    · simp [embed,he]
  have hscale (u : ArrayAt g Λ × ℝ) z (r : ℝ) : P (r • u,z) = r^2 * P (u,z) := by
    have he : X (r • u,z) = r • X (u,z) := by simp [X,smul_sub,embed_smul,mul_smul]
    simp only [P,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [sq,dot]; ring
  obtain ⟨c,K,hc,hm⟩ := uniform_lower P hp hpos hscale
  refine ⟨c,K,hc,fun p hz => ?_⟩
  have hh := hm (liftSlip p.1) p.2 (norm_cell hz)
  simpa only [liftSlip_norm,P,X,W,field,installed,embed_slip 0 p,one_smul,sub_sub_cancel,
    weightNorm] using hh

lemma weightNorm_int (g : Geometry) (Λ : Region) (t : ℝ) (ht : 0 < t) :
    Integrable (fun p => exp (-t * weightNorm g Λ p)) (measure g (.fixed Λ)) := by
  obtain ⟨c,K,hc,h⟩ := weightNorm_lower g Λ
  rw [fixed_measure]
  let Γ := mobile (.fixed Λ)
  let μ : Measure (FixedDraw g Λ) := Measure.count.prod (volume.restrict (cell Γ))
  have ha : ∀ᵐ p ∂μ, p.2 ∈ cell Γ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable Γ))
  refine ((slipTail ↥(bonds g (.fixed Λ)) (t*c) (t*K) 0 (by positivity) 0).comp_fst
    (volume.restrict (cell Γ))).mono' ?_ ?_
  · exact (measurable_const.mul (measurable_weightNorm g Λ)).exp.aestronglyMeasurable
  filter_upwards [ha] with p hp
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _),zero_mul,add_zero,pow_zero,mul_one,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (h p hp) ht.le]

theorem fixed_data (g : Geometry) (Λ : Region) :
    QuotientData (measure g (.fixed Λ)) (gauge g Λ).range (weightNorm g Λ) where
  translate f h v := (translation f h v).1
  translate_int f h v := (translation f h v).2
  gauge := by
    rintro v ⟨m,rfl⟩ p
    exact Finset.sum_congr rfl fun e he => congrArg sq (field_gauge m p e (bond_dir he))
  measurable := measurable_weightNorm g Λ
  nn _ := Finset.sum_nonneg fun _ _ => sq_nonneg' _
  pair := by
    intro p q
    simp only [weightNorm,field_add,field_neg,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [sq,dot]; ring
  integrable := weightNorm_int g Λ
  pos := by
    intro t ht
    apply (integral_pos_iff_support_of_nonneg (fun _ => exp_nonneg _) (weightNorm_int g Λ t ht)).mpr
    let m : Slips g (.fixed Λ) := 0
    apply lt_of_lt_of_le (b := measure g (.fixed Λ) ({m} ×ˢ Set.univ))
    · rw [fixed_measure]; simp [Measure.prod_prod,volume_cell]
    exact measure_mono fun _ _ => (exp_pos _).ne'

instance fixed_sfinite (g : Geometry) (Λ : Region) : SFinite (measure g (.fixed Λ)) := by
  rw [fixed_measure]
  infer_instance

instance draw_add (g : Geometry) (D : Domain) : MeasurableAdd₂ (Draw g D) :=
  ⟨(measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd)⟩

end Orientation.Ext
