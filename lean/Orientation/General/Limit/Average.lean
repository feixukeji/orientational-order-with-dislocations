import Orientation.General.ChargeResponse
import Orientation.General.Upper
import Orientation.General.EdgeMoment
import Orientation.Square.Limit.Bounds

/-! The same averaging procedure for a convolution law in either geometry. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Orientation.Ext.Range.Limit
open Orientation.Infinite (D vol vol_pos meanBox mean_const mean_congr mean_mono center_mem)
open Square.Limit (plane WeakLimit expect one_prob truncSq trunc_nn trunc_cont trunc_le of_trunc)
local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)

variable {g : Geometry} {K : Kernel} {w : Core} {β C c ε : ℝ} {P : Prefactor}
  {R : ℝ} {f : Config → ℝ}

abbrev Dens (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) :=
  density g (.fixed Λ) (.quadratic K) w β 0 0 0
abbrev ref (g : Geometry) (Λ : Region) := measure g (.fixed Λ)
def trial (g : Geometry) (Λ : Region) (K : Kernel) (w : Core) (β : ℝ) : Measure Config :=
  let Z := mass g (.fixed Λ) (.quadratic K) w β 0 0 0
  ((ref g Λ).withDensity (fun p => ENNReal.ofReal (Dens g Λ K w β p / Z))).map (installed g Λ)
def average (g : Geometry) (K : Kernel) (w : Core) (β : ℝ) (n : ℕ) : Measure Config :=
  (ENNReal.ofReal (vol n))⁻¹ • ∑ z ∈ D n, trial g (Orientation.box z (2*n)) K w β

structure Input (g : Geometry) (K : Kernel) (w : Core) (β C c ε : ℝ) (P : Prefactor) : Prop where
  hb : 0 < β
  hc : 0 < C
  he : 0 ≤ ε
  fin : ∀ Λ : Region, Λ.Nonempty → Ext.Finite g (.fixed Λ) (.quadratic K) w β C c ε P
  test : ∀ Λ, ChargeMoment g Λ K w β ε

lemma state_measurable (g : Geometry) (Λ : Region) : Measurable (installed g Λ) := by
  unfold installed install
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    split <;> fun_prop
  · apply Measurable.of_eval
    intro e
    split <;> fun_prop

lemma trial_integral (Λ : Region) (hf : Measurable f) :
    (∫ s, f s ∂trial g Λ K w β) = law g Λ K w β f := by
  let Z := mass g (.fixed Λ) (.quadratic K) w β 0 0 0
  have hz : 0 ≤ Z := integral_nonneg (density_nn _ _ _ _ _ _ _ _)
  have he (p : FixedDraw g Λ) : 0 ≤ Dens g Λ K w β p / Z :=
    div_nonneg (density_nn _ _ _ _ _ _ _ _ _) hz
  have hd : Measurable (fun p => Dens g Λ K w β p / Z) :=
    (density_measurable _ _ _ _ _ _ _ _).div_const _
  unfold trial
  dsimp only
  rw [integral_map (state_measurable g Λ).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (he _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rfl

variable (H : Input g K w β C c ε P)
include H

lemma trial_prob {Λ : Region} (hΛ : Λ.Nonempty) : IsProbabilityMeasure (trial g Λ K w β) := by
  apply one_prob
  rw [trial_integral Λ measurable_const]
  simp only [law,sample,mul_one]
  exact div_self ((H.fin Λ hΛ).1.mass_pos _ _).ne'

lemma average_integral (n : ℕ) (hf : Measurable f) (hR : ∀ s, |f s| ≤ R) :
    (∫ s, f s ∂average g K w β n) =
      meanBox n (fun z => law g (Orientation.box z (2*n)) K w β f) := by
  have hi (z : T) (_ : z ∈ D n) :
      Integrable f (trial g (Orientation.box z (2*n)) K w β) := by
    have := trial_prob H (Λ := Orientation.box z (2*n)) ⟨z,center_mem _ _⟩
    exact .of_bound hf.aestronglyMeasurable _ (.of_forall hR)
  rw [average,integral_smul_measure,integral_finsetSum_measure hi,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (vol_pos n).le,smul_eq_mul,inv_mul_eq_div]
  simp only [trial_integral _ hf,meanBox]

lemma average_prob (n : ℕ) : IsProbabilityMeasure (average g K w β n) := by
  apply one_prob
  rw [average_integral H n measurable_const (R := 1) (by simp)]
  apply Eq.trans _ (mean_const n 1)
  apply mean_congr
  intro z _
  simp only [law,sample,mul_one]
  exact div_self ((H.fin _ ⟨z,center_mem _ _⟩).1.mass_pos _ _).ne'

lemma average_upper (n : ℕ) (hf : Measurable f) (hR : ∀ s, |f s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, law g (Orientation.box z (2*n)) K w β f ≤ L) :
    (∫ s, f s ∂average g K w β n) ≤ L := by
  rw [average_integral H n hf hR]
  exact (mean_mono (g := fun _ => L) h).trans (mean_const n L).le

lemma average_lower (n : ℕ) (hf : Measurable f) (hR : ∀ s, |f s| ≤ R) {L : ℝ}
    (h : ∀ z ∈ D n, L ≤ law g (Orientation.box z (2*n)) K w β f) :
    L ≤ ∫ s, f s ∂average g K w β n := by
  rw [average_integral H n hf hR]
  exact (mean_const n L).ge.trans (mean_mono h)

structure Estimate (g : Geometry) (K : Kernel) (w : Core) (β : ℝ) (f : Config → ℝ) (M : ℝ) : Prop where
  cont : Continuous f
  int : ∀ Λ : Region, Λ.Nonempty →
    Integrable (fun p => Dens g Λ K w β p * f (installed g Λ p)^2) (ref g Λ)
  bound : ∀ Λ : Region, Λ.Nonempty → law g Λ K w β (fun s => f s ^ 2) ≤ M

lemma trunc_average {M : ℝ} (h : Estimate g K w β f M) (n m : ℕ) :
    (∫ s, truncSq f m s ∂average g K w β n) ≤ M := by
  apply average_upper H n (trunc_cont h.cont m).measurable (trunc_le f m)
  intro z _
  let Λ := Orientation.box z (2*n)
  have hΛ : Λ.Nonempty := ⟨z,center_mem _ _⟩
  have hn := (H.fin Λ hΛ).1
  apply le_trans _ (h.bound Λ hΛ)
  apply div_le_div_of_nonneg_right _ (hn.mass_pos 0 0).le
  have hi : Integrable (fun p => Dens g Λ K w β p * truncSq f m (installed g Λ p)) (ref g Λ) := by
    apply (h.int Λ hΛ).mono'
    · exact ((density_measurable _ _ _ _ _ _ _ _).mul
        ((trunc_cont h.cont m).measurable.comp (state_measurable g Λ))).aestronglyMeasurable
    filter_upwards with p
    have hρ : 0 ≤ Dens g Λ K w β p := density_nn _ _ _ _ _ _ _ _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hρ (trunc_nn _ _ _))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hρ
  exact integral_mono hi (h.int Λ hΛ) fun p =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (density_nn _ _ _ _ _ _ _ _ _)

lemma lim_sq {M : ℝ} {μ : Measure Config} [IsProbabilityMeasure μ] {l : Filter ℕ} [l.NeBot]
    (hl : WeakLimit (average g K w β) μ l) (h : Estimate g K w β f M) :
    Integrable (fun s => f s ^ 2) μ ∧ (∫ s, f s ^ 2 ∂μ) ≤ M :=
  of_trunc h.cont fun m => le_of_tendsto (hl _ (trunc_cont h.cont m) _ (trunc_le f m))
    (.of_forall fun n => trunc_average H h n m)

lemma estimate_edge (A : Finset Bond) (hA : ∀ e ∈ A, e.2 ∈ dirs g) (G : Field) :
    Estimate g K w β (edgeWork g A G) (C / β * ∑ e ∈ A, sq (G e)) := by
  refine ⟨continuous_edgeWork _ _ _,fun Λ hΛ => (H.fin Λ hΛ).1.edge A G,fun Λ hΛ => ?_⟩
  have hh := (H.fin Λ hΛ).2.1 A hA G
  simp_rw [fixed_distortion] at hh
  exact hh

end Orientation.Ext.Range.Limit
