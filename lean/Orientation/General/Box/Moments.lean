import Orientation.General.Spectrum
import Orientation.General.Box.Grid

/-! Tests of individual triangle charges in the physical coordinates. -/
noncomputable section
open MeasureTheory Finset
namespace Orientation.Ext.Grid

def slotWork (G : Grid) (g : Geometry) (h : Bond → V) (s : Config) :=
  ∑ x ∈ cells G.dom, ∑ i ∈ triangles g, dot (h (x,i)) (point g (circuit s.2 x i))

def LocalBound (G : Grid) (g : Geometry) (L : Law) (w : Core) (β ε : ℝ) : Prop :=
  ∀ h : Bond → V, let f := fun s => G.slotWork g h s ^ 2
    Integrable (fun z => source g G.dom L w β z * f (install g G.dom 0 z)) (measure g G.dom) ∧
    sample g G.dom L w β 0 f ≤ ε * ∑ x ∈ cells G.dom, ∑ i ∈ triangles g, sq (h (x,i))

end Orientation.Ext.Grid
