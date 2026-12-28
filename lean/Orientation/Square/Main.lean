import Orientation.Square.Limit.State
import Orientation.Square.Gibbs.Basic

/-! Theorem 4. All estimates and the limiting state use the same constants. -/
noncomputable section
open Real MeasureTheory
namespace Orientation.Ext.Square

theorem fixed_exterior {ν : Dir → ℝ} (hν : ∀ i, 0 < ν i) :
    FixedExterior .square (.springs ν) := by
  obtain ⟨C₀,C,c,h₀,hC,hc,H⟩ := finite_explicit hν 432
  refine ⟨C₀,C,c,h₀,hC,hc,positionPrefactor ν,positionPrefactor_pos ν,?_⟩
  intro w₀ w hw l β hβ
  let ε := C * exp (-c*l*β)
  obtain ⟨hbig,hlarge,hf,ha⟩ := H _ _ hw β hβ
  have hb := hC.trans hbig
  have hu : Limit.Input ν w β C c ε (positionPrefactor ν) := ⟨hf,hb,hC,ha⟩
  refine ⟨fun Λ hΛ _ => hf Λ hΛ,?_⟩
  obtain ⟨μ,hμ,t,ht,hle,hlim⟩ := Limit.weak_exists hu
  have hspec : Gibbs.WeakSpec μ ν w β := by
    intro Λ _ f hg R hR
    exact Limit.limit_spec hf hlim hle Λ f hg R hR
      (Gibbs.cont_kernel Λ hν hw hb hg hR)
      (Gibbs.bound_kernel Λ hν hw hb hg.measurable hR)
      (fun Δ hΔ => Gibbs.gibbs_consistent hν hw hb hΔ hg.measurable hR)
  have hd := Gibbs.dlr_of_weak hν hw hb hspec
  have hi : ∀ z, μ.map (Ext.shift z) = μ := by
    apply Limit.invariant hf hlim hle
    intro z r n f
    simpa only [neg_add_cancel_right,Function.comp_def] using
      Gibbs.gibbs_box (z + -r) r n ν w β f
  exact Limit.state hu hlarge hbig hlim hle hd hi (Gibbs.dlr_rotate hν hw hb hd)
    (fun h => ⟨π/4,Gibbs.breaks_rotation h⟩)

end Orientation.Ext.Square

namespace Orientation

/-- Theorem 4: square crystal with independent diagonal slips. -/
theorem theorem4 : Theorem4 := fun _ hν => Ext.Square.fixed_exterior hν

end Orientation
