import Orientation.General.Weights
import Orientation.Spectrum

/-! Polarization for an arbitrary collection of face channels. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Ext

variable {g : Geometry} {D : Domain} {L : Law} {w : Core} {β : ℝ}
abbrev source (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ) :=
  density g D L w β 0 0 0
def amplitude (g : Geometry) (D : Domain) (I : Finset Slot) (k : V) (ξ : Pol) (s : Config) :=
  ∑ i, star (ξ i) * qHat g D I k s i

lemma qHat_measurable (g : Geometry) (D : Domain) (I : Finset Slot) (k : V) (i : Axis) :
    Measurable fun p => qHat g D I k (install g D 0 p) i :=
  measurable_from_prod_countable_right fun m =>
    measurable_const (a := qHat g D I k (install g D 0 (m,0)) i)

variable {I : Finset Slot} {k : V}

def WaveMoment (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ)
    (I : Finset Slot) (k : V) : Prop :=
  ∀ ξ, Integrable (fun p => source g D L w β p *
    ‖amplitude g D I k ξ (install g D 0 p)‖^2) (measure g D)

lemma WaveMoment.axis (h : WaveMoment g D L w β I k) (i : Axis) :
    Integrable (fun p => source g D L w β p * ‖qHat g D I k (install g D 0 p) i‖^2)
      (measure g D) := by
  simpa [amplitude,ite_mul] using h (fun j => if i = j then 1 else 0)

lemma WaveMoment.entry (h : WaveMoment g D L w β I k) (i j : Axis) :
    Integrable (fun p => (source g D L w β p : ℂ) *
      (qHat g D I k (install g D 0 p) i * star (qHat g D I k (install g D 0 p) j)))
      (measure g D) := by
  refine ((h.axis i).add (h.axis j)).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp (density_measurable _ _ _ _ _ _ _ _)).mul
      ((qHat_measurable _ _ _ _ i).mul (continuous_star.measurable.comp
        (qHat_measurable _ _ _ _ j)))).aestronglyMeasurable
  filter_upwards with p
  have hn : 0 ≤ source g D L w β p := density_nn _ _ _ _ _ _ _ _ _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,norm_star,Pi.add_apply]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hn
  nlinarith [sq_nonneg (‖qHat g D I k (install g D 0 p) i‖ -
    ‖qHat g D I k (install g D 0 p) j‖)]

lemma meanC_sample (f : Config → ℂ)
    (hf : Integrable (fun p => (source g D L w β p : ℂ) * f (install g D 0 p)) (measure g D)) :
    meanC (sample g D L w β 0) f =
      (∫ p, (source g D L w β p : ℂ) * f (install g D 0 p) ∂measure g D) /
        (mass g D L w β 0 0 0 : ℂ) := by
  have hr := integral_re hf
  have hi := integral_im hf
  simp [RCLike.re_to_complex,RCLike.im_to_complex] at hr hi
  apply Complex.ext
  · rw [Complex.div_ofReal_re,← hr]; rfl
  · rw [Complex.div_ofReal_im,← hi]; rfl

theorem spectrum_form (h : WaveMoment g D L w β I k) (ξ : Pol) :
    (∑ i, ∑ j, star (ξ i) * S g D (sample g D L w β 0) I k i j * ξ j) =
    ((sample g D L w β 0 (fun s => ‖amplitude g D I k ξ s‖^2) / size D : ℝ) : ℂ) := by
  let ρ := source g D L w β
  let Q := fun p => qHat g D I k (install g D 0 p)
  let G := fun i j p => star (ξ i) * ((ρ p : ℂ) * (Q p i * star (Q p j))) * ξ j
  have hi (i j : Axis) : Integrable (G i j) (measure g D) :=
    ((h.entry i j).const_mul _).mul_const _
  have hS (i j : Axis) : star (ξ i) * S g D (sample g D L w β 0) I k i j * ξ j =
      (∫ p, G i j p ∂measure g D) / (mass g D L w β 0 0 0 : ℂ) / size D := by
    simp only [S,Matrix.of_apply]
    rw [meanC_sample _ (h.entry i j)]
    unfold G Q ρ
    rw [integral_mul_const,integral_const_mul]
    ring
  have hp (p : Draw g D) :
      (∑ i, ∑ j, G i j p) = ↑(ρ p * ‖amplitude g D I k ξ (install g D 0 p)‖^2) := by
    rw [Complex.ofReal_mul,amplitude,← polar_identity,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold G Q
    ring
  have hsum (i : Axis) := integral_finsetSum Finset.univ (fun j _ => hi i j)
  simp_rw [hS]
  simp only [← Finset.sum_div,← hsum]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [hp]
  rw [integral_complex_ofReal]
  simp [sample,ρ,source]

def WavePart (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ)
    (I : Finset Slot) (k : V) (M : ℝ) (ξ : Pol) (p : ℂ → ℝ) : Prop :=
  let f := fun s => p (amplitude g D I k ξ s) ^ 2
  Integrable (fun z => source g D L w β z * f (install g D 0 z)) (measure g D) ∧
    sample g D L w β 0 f ≤ M * ∑ i, ‖ξ i‖^2

theorem spectrum_of_parts (hn : 0 < size D) {M r : ℝ} (hr : 2*M ≤ r * size D)
    (hre : ∀ ξ, WavePart g D L w β I k M ξ Complex.re)
    (him : ∀ ξ, WavePart g D L w β I k M ξ Complex.im) :
    MatrixBound (S g D (sample g D L w β 0) I k) r := by
  have hi : WaveMoment g D L w β I k := by
    intro ξ
    simp_rw [complex_sq,mul_add]
    exact (hre ξ).1.add (him ξ).1
  intro ξ
  rw [spectrum_form hi ξ]
  dsimp only [Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,div_nonneg (div_nonneg (integral_nonneg fun p => mul_nonneg
    (density_nn _ _ _ _ _ _ _ _ p) (sq_nonneg _)) (integral_nonneg
    (density_nn _ _ _ _ _ _ _ _))) (by positivity),?_⟩
  have hN : (0:ℝ) < size D := by exact_mod_cast hn
  rw [div_le_iff₀ hN]
  unfold sample
  simp_rw [complex_sq (amplitude g D I k ξ _),mul_add]
  rw [integral_add (hre ξ).1 (him ξ).1,add_div]
  apply (add_le_add (hre ξ).2 (him ξ).2).trans
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ ∑ i, ‖ξ i‖^2 from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]

end Orientation.Ext
