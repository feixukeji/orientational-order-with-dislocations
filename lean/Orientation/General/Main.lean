import Orientation.General.Finite
import Orientation.General.Limit.State

/-! Theorem 5, both geometries, with all constants chosen before the core. -/
namespace Orientation

theorem theorem5 : Theorem5 := by
  intro g K hk
  obtain ⟨C₀,C,c,h₀,hC,hc,H⟩ := Ext.Range.finite hk
  refine ⟨C₀,C,c,h₀,hC,hc,Ext.Range.prefactor g K,fun _ _ => Real.exp_pos _,?_⟩
  intro w₀ w hw l β ht
  obtain ⟨hC',hb,hu,hr⟩ := H _ _ hw β ht
  exact ⟨fun Λ hΛ _ => ⟨hu.fin Λ hΛ,hr Λ hΛ⟩,Ext.Range.Limit.infinite hu hk hw hC' hb⟩

end Orientation
