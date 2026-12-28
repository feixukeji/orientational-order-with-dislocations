import Orientation.General.Limit.Bounds
import Orientation.General.Gibbs.Basic
import Orientation.Square.Limit.Specification

/-! Conditional identities, translation invariance, and broken rotations in
the limiting state of the convolution law. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace Orientation.Ext.Range.Limit
open Orientation.Infinite (meanBox mean_move mean_congr mean_const center_mem bulk_subset)
open Square.Limit (WeakLimit shift_cont)

variable {g : Geometry} {K : Kernel} {w : Core} {w₀ β C c ε : ℝ} {P : Prefactor}
  {μ : Measure Config} [IsProbabilityMeasure μ] {l : Filter ℕ} [l.NeBot]
  (H : Input g K w β C c ε P) (hl : WeakLimit (average g K w β) μ l) (ht : l ≤ atTop)
include H hl ht

theorem invariant (r : T) : μ.map (Ext.shift r) = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hR : ∀ s, |f s| ≤ ‖f‖ := fun s => f.norm_coe_le_norm s
  rw [integral_map (shift_cont r).measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  let F := fun n z => law g (Orientation.box z (2*n)) K w β f
  have hh (n z) : |F n z| ≤ ‖f‖ := by
    have hp := trial_prob H (Λ := Orientation.box z (2*n)) ⟨z,center_mem _ _⟩
    unfold F
    rw [← trial_integral _ f.continuous.measurable,← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := trial g (Orientation.box z (2*n)) K w β)
      (f := fun s => f s) (Filter.Eventually.of_forall hR)
  have hm : Tendsto (fun n => (∫ s, f (Ext.shift r s) ∂average g K w β n) -
      ∫ s, f s ∂average g K w β n) atTop (𝓝 0) := by
    refine (mean_move F hh (-r)).congr fun n => ?_
    rw [average_integral H n f.continuous.measurable hR,
      average_integral H n (f := fun s => f (Ext.shift r s))
        (f.continuous.comp (shift_cont r)).measurable (fun _ => hR _)]
    congr 1
    apply mean_congr
    intro z _
    simpa only [F,law,Gibbs.lawAt,neg_add_cancel_right,Function.comp_def] using
      (Gibbs.gibbs_box g (z + -r) r (2*n) K w β f).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hl _ (f.continuous.comp (shift_cont r)) _ (fun _ => hR _)).sub (hl _ f.continuous _ hR))
    (hm.mono_left ht))

theorem specification (hk : stable g K) (hw : coreOK g w₀ w) :
    DLR g (.quadratic K) w β μ := by
  apply Gibbs.dlr_of_weak hk hw H.hb
  · intro Λ _ f hf R hR
    have hc := Gibbs.cont_kernel Λ hk hw H.hb hf hR
    have hb := Gibbs.bound_kernel Λ hk hw H.hb hf.measurable hR
    refine tendsto_nhds_unique ((hl _ hc R hb).congr' ?_) (hl _ hf R hR)
    filter_upwards [(bulk_subset Λ).filter_mono ht] with n hn
    rw [average_integral H n hc.measurable hb,average_integral H n hf.measurable hR]
    exact mean_congr fun z hz => Gibbs.gibbs_consistent hk hw H.hb (hn z hz) hf.measurable hR
  · apply Gibbs.dummy_ae
    intro e he
    refine tendsto_nhds_unique (hl _ (Gibbs.dummy_cont e) _ (Gibbs.dummy_bound e))
      (tendsto_const_nhds.congr fun n => ?_)
    rw [average_integral H n (Gibbs.dummy_cont e).measurable (Gibbs.dummy_bound e)]
    apply Eq.trans (mean_const n 0).symm
    exact mean_congr fun z _ => (Gibbs.dummy_law _ _ _ _ he).symm

omit hl ht [IsProbabilityMeasure μ] [l.NeBot] in
theorem infinite (hk : stable g K) (hw : coreOK g w₀ w) (hC : 432 ≤ C) (hβ : C < β) :
    InfiniteState g (.quadratic K) w β C c ε P := by
  obtain ⟨μ,hμ,t,ht',ht,hl⟩ := weak_exists H
  have hd := specification H hl ht hk hw
  have hi := invariant H hl ht
  have ho := orientation H hl
  have hp := (sub_pos.mpr ((div_lt_one H.hb).mpr hβ)).trans_le (ho 0 0 trivial trivial).2.1
  exact ⟨μ,hd,hi,edge_int H hl,
    ⟨edge H hl,ho,charge_bound H hl,spectrum H hl hC hi,positions H hl ht,hp⟩,
    Gibbs.dlr_rotate hk hw H.hb hd,π/symmetry g,Gibbs.breaks_rotation hp⟩

end Orientation.Ext.Range.Limit
