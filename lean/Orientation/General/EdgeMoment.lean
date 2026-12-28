import Orientation.General.FaceMoment
import Orientation.General.Gauge

/-! Absolute integrability of distortion tests at a fixed exterior, for
any normalized elastic law. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext

def edgeWork (g : Geometry) (A : Finset Bond) (G : Field) (s : Config) :=
  ∑ e ∈ A, dot (G e) (raw g s e)

lemma continuous_raw (g : Geometry) (e : Bond) : Continuous (fun s => raw g s e) :=
  (((phys_cont g).comp ((continuous_apply _).comp continuous_fst)).sub
    ((phys_cont g).comp ((continuous_apply _).comp continuous_fst))).sub
      ((continuous_of_discreteTopology (f := point g)).comp ((continuous_apply e).comp continuous_snd))

lemma continuous_edgeWork (g : Geometry) (A : Finset Bond) (G : Field) :
    Continuous (edgeWork g A G) :=
  continuous_finsetSum _ fun e _ =>
    (continuous_const.mul (continuous_raw g e).fst).add
      (continuous_const.mul (continuous_raw g e).snd)

lemma norm_phys (g : Geometry) (v : V) : ‖phys g v‖ ≤ 2 * ‖v‖ := by
  cases g
  · change ‖cart v‖ ≤ _
    have hv := norm_nonneg v
    have h₁ : |v.1| ≤ ‖v‖ := le_max_left _ _
    have h₂ : |v.2| ≤ ‖v‖ := le_max_right _ _
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    simp only [cart]
    constructor
    · exact (abs_add_le _ _).trans (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      have hr : √3 ≤ 2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      linarith [mul_le_mul hr h₂ (abs_nonneg _) (by norm_num)]
  · change ‖v‖ ≤ _
    linarith [norm_nonneg v]

variable {g : Geometry} {Λ : Region} {L : Law} {w : Core} {β : ℝ}

lemma cell_ae (g : Geometry) (Λ : Region) :
    ∀ᵐ p ∂measure g (.fixed Λ), p.2 ∈ cell (mobile (.fixed Λ)) := by
  rw [fixed_measure]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable _))

lemma field_growth (p : FixedDraw g Λ) (hp : p.2 ∈ cell (mobile (.fixed Λ))) (e : Bond) :
    ‖field g Λ p e‖ ≤ 4 * (1 + ‖p.1‖) := by
  have hu (x : T) : ‖phys g ((installed g Λ p).1 x)‖ ≤ 2 := by
    apply (norm_phys _ _).trans
    simp only [installed,install]
    split
    next h => linarith [(norm_le_pi_norm p.2 ⟨_,h⟩).trans (norm_cell hp)]
    · simp
  have hm : ‖point g ((installed g Λ p).2 e)‖ ≤ 2 * ‖p.1‖ := by
    apply (norm_phys _ _).trans
    simp only [installed,install]
    split
    next h =>
      have he := norm_le_pi_norm p.1 ⟨_,h⟩
      simp only [Prod.norm_def,Int.norm_eq_abs,Real.norm_eq_abs] at he ⊢
      linarith
    · simp
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add (hu _) (hu _))) hm).trans
    (by linarith [norm_nonneg p.1])

theorem Normalized.edge (hn : Normalized g (.fixed Λ) L w β) (A : Finset Bond) (G : Field) :
    Integrable (fun p => source g (.fixed Λ) L w β p *
      edgeWork g A G (installed g Λ p)^2) (measure g (.fixed Λ)) := by
  let M := ∑ e ∈ A, 4 * (|(G e).1| + |(G e).2|)
  have hf : Measurable fun p => edgeWork g A G (installed g Λ p) := by
    apply measurable_from_prod_countable_right
    intro m
    apply Continuous.measurable
    refine continuous_finsetSum _ fun e _ => ?_
    have hh := raw_cont g (.fixed Λ) 0 m e
    exact (continuous_const.mul hh.fst).add (continuous_const.mul hh.snd)
  refine (((hn 0 0).2 2).mul_const (M^2)).mono'
    ((density_measurable _ _ _ _ _ _ _ _).mul (hf.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [cell_ae g Λ] with p hp
  have hd : 0 ≤ source g (.fixed Λ) L w β p := density_nn _ _ _ _ _ _ _ _ _
  have hh : |edgeWork g A G (installed g Λ p)| ≤ (1 + ‖p.1‖)*M := by
    rw [edgeWork]
    apply (abs_sum_le_sum_abs _ _).trans
    unfold M
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    have hu := field_growth p hp e
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hu
    change |dot (G e) (field g Λ p e)| ≤ _
    unfold dot
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hu.1 (abs_nonneg (G e).1),
      mul_le_mul_of_nonneg_left hu.2 (abs_nonneg (G e).2)]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd (sq_nonneg _)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2

end Orientation.Ext
