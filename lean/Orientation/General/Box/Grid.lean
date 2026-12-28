import Orientation.Joint.Tests
import Orientation.Periodic.Cover

/-! Dual cells in a square array, with the distance on the cover or on
the torus. The distance ignores the orientation of the two triangles. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Ext

structure Grid where
  n : ℕ
  periodic : Bool
  pos : 0 < n

namespace Grid
open Joint
variable (G : Grid)

def dom : Domain := if G.periodic then .periodic G.n else .free G.n
def F := box G.n ×ˢ (univ : Finset Bool)
def modulus := if G.periodic then G.n else 0
def lift (f : Face) (z : T) : Face := (f.1 + G.modulus • z,f.2)
def down (f : Face) : Face := (reduce G.dom f.1,f.2)

@[simp] lemma lift_zero (f) : G.lift f 0 = f := by simp [lift]
@[simp] lemma lift_add (f z w) : G.lift (G.lift f z) w = G.lift f (z+w) := by
  simp [lift,smul_add,add_assoc]
lemma down_lift (f z) : G.down (G.lift f z) = G.down f := by
  by_cases h : G.periodic
  · simp only [dom,down,lift,modulus,h,↓reduceIte]
    exact Prod.ext (Periodic.red_shift G.n f.1 z) rfl
  · simp [modulus,lift,h]
lemma down_mem (f : Face) (h : G.periodic) : G.down f ∈ G.F := by
  simp only [down,F,mem_product,mem_univ,and_true,dom,h,↓reduceIte]
  exact Periodic.red_mem G.pos _
lemma down_id {f : Face} (hf : f ∈ G.F) : G.down f = f := by
  by_cases h : G.periodic
  · simp only [dom,down,h,↓reduceIte]
    exact Prod.ext (Periodic.red_id (mem_product.mp hf).1) rfl
  · simp [dom,down,h,reduce]
lemma lift_down (f : Face) : ∃ z, G.lift (G.down f) z = f := by
  by_cases h : G.periodic
  · refine ⟨Periodic.block G.n f.1,?_⟩
    simp only [down,lift,dom,modulus,h,↓reduceIte]
    exact Prod.ext (Periodic.red_block _ _) rfl
  · exact ⟨0,by simp [down,dom,h,reduce]⟩

def apart (f g : Face) : ℕ := Nat.find (show ∃ m : ℕ,
    ∃ z, sep f (G.lift g z) ≤ m from ⟨_,0,le_rfl⟩)

lemma realize (f g : Face) : ∃ z, sep f (G.lift g z) ≤ G.apart f g :=
  Nat.find_spec (show ∃ m : ℕ, ∃ z, sep f (G.lift g z) ≤ m from ⟨_,0,le_rfl⟩)

lemma apart_le_lift (f g : Face) (z : T) : G.apart f g ≤ sep f (G.lift g z) :=
  Nat.find_min' _ ⟨z,le_rfl⟩

lemma apart_le (f g : Face) : G.apart f g ≤ sep f g := by simpa using G.apart_le_lift f g 0
@[simp] lemma apart_self (f) : G.apart f f = 0 := Nat.eq_zero_of_le_zero
  ((G.apart_le _ _).trans_eq (sep_self _))

lemma shift_sep (f g z w) :
    sep (G.lift f z) (G.lift g w) = sep f (G.lift g (w-z)) := by
  simp only [sep,lift,smul_sub,boxDist,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    abs_eq_max_neg]
  omega

lemma apart_lifts (f g z w) : G.apart f g ≤ sep (G.lift f z) (G.lift g w) := by
  rw [shift_sep]; exact G.apart_le_lift _ _ _
lemma apart_comm (f g) : G.apart f g = G.apart g f := by
  have aux (p q) : G.apart p q ≤ G.apart q p := by
    obtain ⟨z,hz⟩ := G.realize q p
    apply (G.apart_lifts p q z 0).trans
    rwa [lift_zero,sep_comm]
  exact le_antisymm (aux _ _) (aux _ _)
lemma apart_tri (f g h) : G.apart f h ≤ G.apart f g + G.apart g h := by
  obtain ⟨u,hu⟩ := G.realize f g
  obtain ⟨v,hv⟩ := G.realize g h
  apply (G.apart_le_lift f h (v+u)).trans
  apply (sep_tri f (G.lift g u) _).trans
  exact Nat.add_le_add hu (by rwa [shift_sep,add_sub_cancel_right])

lemma apart_pos {f g : Face} (hf : f ∈ G.F) (hg : g ∈ G.F) (hne : f ≠ g)
    (hc : f.2 = g.2) : 0 < G.apart f g := by
  obtain ⟨z,hz⟩ := G.realize f g
  by_contra! h
  have he : f = G.lift g z := by
    have h₀ := hz.trans h
    simp only [sep_le,boxDist,abs_eq_max_neg] at h₀
    exact Prod.ext (Prod.ext (by omega) (by omega)) hc
  exact hne ((G.down_id hf).symm.trans
    ((congrArg G.down he).trans ((G.down_lift _ _).trans (G.down_id hg))))

def depth (f : Face) : ℕ :=
  if G.periodic then G.n else
    min (min (f.1.1+1).toNat (G.n-f.1.1 : ℤ).toNat)
      (min (f.1.2+1).toNat (G.n-f.1.2 : ℤ).toNat)

lemma depth_le (f) : G.depth f ≤ G.n := by unfold depth; split <;> omega
lemma depth_lip (p q) : G.depth p ≤ G.depth q + G.apart p q := by
  by_cases h : G.periodic
  · simp [depth,h]
  obtain ⟨z,hz⟩ := G.realize p q
  simp [depth,h]
  simp [lift,modulus,h,sep,boxDist,abs_eq_max_neg] at hz
  omega

lemma apart_diam {p q} (hp : p ∈ G.F) (hq : q ∈ G.F) : G.apart p q ≤ G.n := by
  apply (G.apart_le _ _).trans
  simp [F,box] at hp hq
  simp only [sep_le,boxDist,abs_eq_max_neg]
  omega

end Grid
end Orientation.Ext
