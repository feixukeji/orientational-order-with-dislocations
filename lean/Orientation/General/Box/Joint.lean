import Orientation.General.Box.Grid
import Orientation.StatementExtensions

/-! Modular quadratic comparison on a free box or a periodic array.
The slip test vanishes modulo a reciprocal phase on all closed arrays. -/
noncomputable section
open Real
namespace Orientation.Ext

def ClosedTest (g : Geometry) (D : Domain) (G : Field) : Prop :=
  ∀ m : Bond → T, (∀ x ∈ cells D, ∀ i ∈ triangles g, circuit (m ∘ rep D) x i = 0) →
    ∃ j : ℤ, (∑ e ∈ bonds g D, dot (G e) (point g (m e))) = j * (2*π)

def modularPhase (g : Geometry) (D : Domain) (s : Bond → ℝ) (G : Field) (u : Config) :=
  (∑ e ∈ bonds g D, s e * dot (vector g e.2) (distortion g D u e)) +
  ∑ e ∈ bonds g D, dot (G e) (point g (u.2 e))

def ModularBound (g : Geometry) (D : Domain) (E : Average) (β C ε : ℝ) : Prop :=
  ∀ s : Bond → ℝ, ∀ G : Field, ClosedTest g D G →
    exp (-(C/β * (∑ e ∈ bonds g D, s e ^ 2) + ε * ∑ e ∈ bonds g D, sq (G e))) ≤
      E (fun u => cos (modularPhase g D s G u))

end Orientation.Ext
