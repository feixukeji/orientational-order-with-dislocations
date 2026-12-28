import Orientation.General.Box.Pairing

/-! Work of a stress in a chart. Only the faces and bonds in its stencil
need be read from the box. The edge variable here is indexed as in `curl`. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

def E (G : Grid) := box G.n ×ˢ (univ : Finset (Fin 3))

structure Realizes (G : Grid) (M : T →+ T) (X : Edge → V) (q : Charges) : Prop where
  agree : ∀ e, X (G.edge e) = X e
  cycle : ∀ f, G.down f ∈ G.F → curl X f = -lat (M (q (G.down f)))

namespace Shape
variable {G : Grid} {B : Finset Block} {k t : ℕ} {p : Face} {b : Block}
  {w : Jet} {l : Slope} (H : G.Shape B k b t p l w)
include H

lemma inside (e : Edge) (he : e ∈ ringEdges p t w) : G.edge e ∈ G.E :=
  mem_product.mpr ⟨(mem_product.mp
    (short_inside H.clear ((H.band he).2.trans (by omega)))).1,mem_univ _⟩

omit H in
lemma around_inj (G : Grid) (p : Face) : Set.InjOn (G.around p) G.F := by
  intro x hx y hy h
  exact (G.around_down p hx).symm.trans ((congrArg G.down h).trans (G.around_down p hy))

lemma outside (f : Face) (hf : f ∉ G.F.image (G.around p)) : fieldOf w f = 0 := by
  apply H.shape.far_field
  rw [dist_comm,← sep_dist]
  suffices (22*innerR t : ℕ) ≤ sep p f by exact_mod_cast this
  by_contra! h
  have hs : sep p f ≤ 100 * innerR t := by omega
  exact hf (mem_image.mpr ⟨G.down f,short_inside H.clear hs,
    around_short H.clear H.toEvent.center_mem hs⟩)

lemma work {M : T →+ T} {X : Edge → V} {q : Charges} (hx : G.Realizes M X q) :
    (∑ e ∈ ringEdges p t w, stressOf w e * P X (G.edge e)) = -G.evaluate M p w q := by
  let D := G.F.image (G.around p)
  let L := ringEdges p t w ∪ D.biUnion fun f =>
    ({(f.1,0),(f.1,1),(f.1,2),(f.1+a,1),(f.1+Orientation.b,0)} : Finset Edge)
  let Y := cut L X
  have hy : Function.HasFiniteSupport Y := L.finite_toSet.subset fun e he =>
    by_contra fun hh => he (by simp [Y,cut,show e ∉ L from hh])
  have hc (f : Face) (hf : f ∈ D) : curl Y f = curl X f := by
    have he (e : Edge) (h : e ∈ ({(f.1,0),(f.1,1),(f.1,2),(f.1+a,1),(f.1+Orientation.b,0)} :
        Finset Edge)) : Y e = X e := by
      have hm : e ∈ L := mem_union_right _ (mem_biUnion.mpr ⟨f,hf,h⟩)
      simp [Y,cut,hm]
    simp only [curl,he _ (show (f.1,0) ∈ _ from by simp),he _ (show (f.1,1) ∈ _ from by simp),
      he _ (show (f.1,2) ∈ _ from by simp),he _ (show (f.1+a,1) ∈ _ from by simp),
      he _ (show (f.1+Orientation.b,0) ∈ _ from by simp)]
  have ha := airy_pairing (potentialOf w) Y hy (fun f => -curl Y f) (fun _ => by simp)
  change (∑ᶠ f, dot (fieldOf w f) (-curl Y f)) =
    -∑ᶠ e, stressOf w e * P Y e at ha
  rw [finsum_eq_sum_of_support_subset _ (s := D)
      (fun f hf => by_contra fun h => hf (by simp [H.outside f h,dot])),
    finsum_eq_sum_of_support_subset _ (s := ringEdges p t w)
      (fun e he => by_contra fun h => he (by simp [H.shape.support h]))] at ha
  have heq : G.evaluate M p w q = ∑ f ∈ D, dot (fieldOf w f) (-curl Y f) := by
    unfold D
    rw [sum_image (around_inj G p)]
    apply sum_congr rfl
    intro f hf
    have hm : G.down (G.around p f) ∈ G.F := by rwa [G.around_down p hf]
    rw [hc _ (mem_image_of_mem _ hf),hx.cycle _ hm,G.around_down p hf,neg_neg]
  rw [heq,ha,neg_neg]
  apply sum_congr rfl
  intro e he
  have hm : e ∈ L := mem_union_left _ he
  have hd : dir (G.edge e) = dir e := by
    obtain ⟨x,i⟩ := e
    fin_cases i <;> simp [edge]
  simp [P,hd,hx.agree,Y,cut,hm]

end Shape
end Orientation.Ext.Grid
