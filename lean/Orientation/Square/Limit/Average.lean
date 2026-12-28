import Orientation.Square.Finite
import Orientation.Infinite.Boxes
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Averaging the finite-volume laws over the possible centers of the box. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Orientation.Ext.Square.Limit
open Orientation.Infinite

local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)

variable {ν : Dir → ℝ} {w : Core} {β C c ε : ℝ} {K : Prefactor}
  {R : ℝ} {f : Config → ℝ}

def trial (Λ : Region) (ν : Dir → ℝ) (w : Core) (β : ℝ) : Measure Config :=
  let Z := mass .square (.fixed Λ) (.springs ν) w β 0 0 0
  ((ref Λ).withDensity (fun p => ENNReal.ofReal (ρ Λ ν w β p / Z))).map state

def average (ν : Dir → ℝ) (w : Core) (β : ℝ) (n : ℕ) : Measure Config :=
  (ENNReal.ofReal (vol n))⁻¹ • ∑ z ∈ D n, trial (Orientation.box z (2*n)) ν w β

lemma state_measurable (Λ : Region) : Measurable (state (Λ := Λ)) := by
  unfold state install
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    split <;> fun_prop
  · apply Measurable.of_eval
    intro e
    split <;> fun_prop

lemma trial_integral (Λ : Region) (hf : Measurable f) :
    (∫ s, f s ∂trial Λ ν w β) = law Λ ν w β f := by
  let Z := mass .square (.fixed Λ) (.springs ν) w β 0 0 0
  have hz : 0 ≤ Z := integral_nonneg (density_nn _ _ _ _ _ _ _ _)
  have he (p : FixedDraw Λ) : 0 ≤ ρ Λ ν w β p / Z :=
    div_nonneg (density_nn _ _ _ _ _ _ _ _ _) hz
  have hd : Measurable (fun p => ρ Λ ν w β p / Z) :=
    (density_measurable _ _ _ _ _ _ _ _).div_const _
  unfold trial
  dsimp only
  rw [integral_map (state_measurable Λ).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (he _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rfl

lemma one_prob {μ : Measure Config} (h : (∫ _s, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  have ht : μ Set.univ ≠ ⊤ := by intro ht; simp [ht] at h
  exact ⟨(ENNReal.toReal_eq_toReal_iff' ht ENNReal.one_ne_top).mp (by simpa using h)⟩

variable (H : FiniteResult ν w β C c ε K)
include H

lemma trial_prob {Λ : Region} (hΛ : Λ.Nonempty) : IsProbabilityMeasure (trial Λ ν w β) := by
  apply one_prob
  rw [trial_integral Λ measurable_const]
  simp only [law,sample,mul_one]
  exact div_self ((H Λ hΛ).1.1.mass_pos _ _).ne'

lemma average_integral (n : ℕ) (hf : Measurable f) (hR : ∀ s, |f s| ≤ R) :
    (∫ s, f s ∂average ν w β n) =
      meanBox n (fun z => law (Orientation.box z (2*n)) ν w β f) := by
  have hi (z : T) (_ : z ∈ D n) :
      Integrable f (trial (Orientation.box z (2*n)) ν w β) := by
    have := trial_prob H (Λ := Orientation.box z (2*n)) ⟨z,center_mem _ _⟩
    exact .of_bound hf.aestronglyMeasurable _ (.of_forall hR)
  rw [average,integral_smul_measure,integral_finsetSum_measure hi,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (vol_pos n).le,smul_eq_mul,inv_mul_eq_div]
  simp only [trial_integral _ hf,meanBox]

lemma average_prob (n : ℕ) : IsProbabilityMeasure (average ν w β n) := by
  apply one_prob
  rw [average_integral H n measurable_const (R := 1) (by simp)]
  apply Eq.trans _ (mean_const n 1)
  apply mean_congr
  intro z _
  simp only [law,sample,mul_one]
  exact div_self ((H _ ⟨z,center_mem _ _⟩).1.1.mass_pos _ _).ne'

lemma average_upper (n : ℕ) (hf : Measurable f) (hR : ∀ s, |f s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, law (Orientation.box z (2*n)) ν w β f ≤ L) :
    (∫ s, f s ∂average ν w β n) ≤ L := by
  rw [average_integral H n hf hR]
  exact (mean_mono (g := fun _ => L) h).trans (mean_const n L).le

lemma average_lower (n : ℕ) (hf : Measurable f) (hR : ∀ s, |f s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, L ≤ law (Orientation.box z (2*n)) ν w β f) :
    L ≤ ∫ s, f s ∂average ν w β n := by
  rw [average_integral H n hf hR]
  exact (mean_const n L).ge.trans (mean_mono h)

def WeakLimit (m : ℕ → Measure Config) (μ : Measure Config) (l : Filter ℕ) : Prop :=
  ∀ f : Config → ℝ, Continuous f → ∀ R, (∀ s, |f s| ≤ R) →
    Tendsto (fun n => ∫ s, f s ∂m n) l (𝓝 (∫ s, f s ∂μ))

end Orientation.Ext.Square.Limit
