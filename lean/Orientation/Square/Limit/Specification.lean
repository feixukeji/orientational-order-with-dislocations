import Orientation.Square.Limit.Bounds

/-! Passing the finite conditional identities and the center averages to
the same weak limit. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Orientation.Ext.Square.Limit
open Orientation.Infinite

local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)

variable {ν : Dir → ℝ} {w : Core} {β C c ε : ℝ} {K : Prefactor}
  {μ : Measure Config} {l : Filter ℕ} [l.NeBot]

lemma shift_cont (r : T) : Continuous (Ext.shift r) := by
  unfold Ext.shift
  fun_prop

lemma invariant [IsProbabilityMeasure μ] (H : FiniteResult ν w β C c ε K)
    (hl : WeakLimit (average ν w β) μ l) (ht : l ≤ atTop)
    (move : ∀ (z r : T) (n : ℕ) (f : Config → ℝ),
      law (Orientation.box z n) ν w β (fun s => f (Ext.shift r s)) =
      law (Orientation.box (z + -r) n) ν w β f) (r : T) :
    μ.map (Ext.shift r) = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hR : ∀ s, |f s| ≤ ‖f‖ := fun s => f.norm_coe_le_norm s
  rw [integral_map (shift_cont r).measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  let F := fun n z => law (Orientation.box z (2*n)) ν w β f
  have hh (n z) : |F n z| ≤ ‖f‖ := by
    have hp := trial_prob H (Λ := Orientation.box z (2*n)) ⟨z,center_mem _ _⟩
    unfold F
    rw [← trial_integral _ f.continuous.measurable,← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := trial (Orientation.box z (2*n)) ν w β)
      (f := fun s => f s) (Filter.Eventually.of_forall hR)
  have hm : Tendsto (fun n => (∫ s, f (Ext.shift r s) ∂average ν w β n) -
      ∫ s, f s ∂average ν w β n) atTop (𝓝 0) := by
    refine (mean_move F hh (-r)).congr fun n => ?_
    rw [average_integral H n f.continuous.measurable hR,
      average_integral H n (f := fun s => f (Ext.shift r s))
        (f.continuous.comp (shift_cont r)).measurable (fun _ => hR _)]
    simp only [F,move]
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hl _ (f.continuous.comp (shift_cont r)) _ (fun _ => hR _)).sub (hl _ f.continuous _ hR))
    (hm.mono_left ht))

lemma limit_spec (H : FiniteResult ν w β C c ε K)
    (hl : WeakLimit (average ν w β) μ l) (ht : l ≤ atTop) (Λ : Region)
    (f : Config → ℝ) (hf : Continuous f) (R : ℝ) (hR : ∀ s, |f s| ≤ R)
    (hc : Continuous fun s => sample .square (.fixed Λ) (.springs ν) w β s f)
    (hb : ∀ s, |sample .square (.fixed Λ) (.springs ν) w β s f| ≤ R)
    (he : ∀ Δ : Region, Λ ⊆ Δ →
      law Δ ν w β (fun s => sample .square (.fixed Λ) (.springs ν) w β s f) =
        law Δ ν w β f) :
    (∫ s, sample .square (.fixed Λ) (.springs ν) w β s f ∂μ) = ∫ s, f s ∂μ := by
  refine tendsto_nhds_unique ((hl _ hc R hb).congr' ?_) (hl f hf R hR)
  filter_upwards [(bulk_subset Λ).filter_mono ht] with n hn
  rw [average_integral H n hc.measurable hb,average_integral H n hf.measurable hR]
  exact mean_congr fun z hz => he _ (hn z hz)

end Orientation.Ext.Square.Limit
