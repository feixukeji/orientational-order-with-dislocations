import Orientation.General.Box.Uniform
import Orientation.General.Box.Waves.Results

/-! Theorem 6. The position prefactor does not depend on the distance
to the boundary or on the clearance parameter. -/
namespace Orientation
open Ext

theorem theorem6 : Theorem6 := by
  intro g ν hν
  obtain ⟨C₀,C,c,h₀,hC,hc,hA,hr,_,H⟩ := Grid.uniform hν 128
  refine ⟨C₀,C,c,h₀,hC,hc,Free.positionPrefactor g ν,Free.positionPrefactor_pos g ν,?_⟩
  intro w₀ w hw l β ht n hn
  obtain ⟨hb,he,hm,_⟩ := H _ _ hw β ht
  have h := hm ⟨n,false,by omega⟩
  have hs := Grid.spectrum_bound h.slots h.normalized h.charge he.le
  refine ⟨h.normalized,h.mechanical.1,h.mechanical.2.1,h.charge,
    Grid.enlarge_spectrum hs hA he.le,?_⟩
  intro v hv hnv x y hx hy _ r hxy
  exact ⟨h.mechanical.2.2 v hv x y hx hy trivial hxy,fun δ _ _ =>
    Free.position_upper_of_le hn h.normalized hν hb hr hv hnv hx hy hxy δ⟩

end Orientation
