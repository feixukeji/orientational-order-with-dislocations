import Orientation.General.Box.Uniform
import Orientation.General.Box.Waves.Results

/-! Theorem 7. The distance, the angle correction and the two position
bounds all use the same specified shortest lift. -/
namespace Orientation
open Ext

theorem theorem7 : Theorem7 := by
  intro g ν hν
  obtain ⟨C₀,C,c,h₀,hC,hc,hA,_,hr,H⟩ := Grid.uniform hν 128
  refine ⟨C₀,C,c,h₀,hC,hc,Periodic.positionPrefactor g ν,Periodic.positionPrefactor_pos g ν,?_⟩
  intro w₀ w hw l β ht n hn
  obtain ⟨hb,he,hm,hres⟩ := H _ _ hw β ht
  have h := hm ⟨n,true,by omega⟩
  have hs := Grid.spectrum_bound h.slots h.normalized h.charge he.le
  refine ⟨⟨h.normalized,h.mechanical.1,h.mechanical.2.1,h.charge,
    Grid.enlarge_spectrum hs hA he.le,?_⟩,hres n hn⟩
  intro v hv hnv x y hx hy hshort r hxy
  exact ⟨h.mechanical.2.2 v hv x y hx hy hshort hxy,fun δ _ _ =>
    Periodic.position_upper_of_le hn h.normalized hν hb hr hv hnv hshort hxy δ⟩

end Orientation
