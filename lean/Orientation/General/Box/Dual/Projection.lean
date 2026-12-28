import Orientation.General.Box.Disjoint
import Orientation.General.Box.Dual.Extension

/-! Tail indices for the first subdivision and its two-edge completion.
The diagonal at triangular index x has actual tail x+a. All offsets
are taken on the cover before reduction. -/
noncomputable section
open Finset
namespace Orientation.Ext.Grid

variable (G : Grid)

lemma cells_dom : cells G.dom = box G.n := by unfold dom; split <;> rfl

lemma reduce_plus (x y : T) :
    reduce G.dom (reduce G.dom x + y) = reduce G.dom (x+y) := by
  by_cases h : G.periodic
  · simp only [dom,h,↓reduceIte]; exact Periodic.red_add G.n x y
  · simp [dom,h,reduce]

lemma reduce_twice (x : T) : reduce G.dom (reduce G.dom x) = reduce G.dom x := by
  simpa only [add_zero] using G.reduce_plus x 0

lemma reduce_minus (x y : T) :
    reduce G.dom (reduce G.dom x - y) = reduce G.dom (x-y) := by
  simpa only [sub_eq_add_neg] using G.reduce_plus x (-y)

lemma reduce_shift_iff (x y z : T) :
    reduce G.dom (x+z) = reduce G.dom y ↔ reduce G.dom x = reduce G.dom (y-z) := by
  constructor
  · intro he
    rw [← G.reduce_minus y z,← he,G.reduce_minus,add_sub_cancel_right]
  · intro he
    rw [← G.reduce_plus x z,he,G.reduce_plus,sub_add_cancel]

lemma reduce_inside {x : T} (hx : x ∈ box G.n) : reduce G.dom x = x :=
  congrArg Prod.fst (G.down_id (f := (x,true)) (mem_product.mpr ⟨hx,mem_univ _⟩))

lemma down_down (f : Face) : G.down (G.down f) = G.down f :=
  Prod.ext (G.reduce_twice f.1) rfl

lemma edge_edge (e : Edge) : G.edge (G.edge e) = G.edge e :=
  Prod.ext (G.reduce_twice e.1) rfl

lemma rep_bond {g : Geometry} {e : Bond} (he : e ∈ bonds g G.dom) : rep G.dom e = e := by
  by_cases h : G.periodic
  · simp only [dom,h,↓reduceIte,bonds] at he ⊢
    exact Prod.ext (Periodic.red_id (mem_product.mp he).1) rfl
  · simp [rep,dom,h,reduce]

lemma dir_bond {g : Geometry} {e : Bond} (he : e ∈ bonds g G.dom) : e.2 ∈ dirs g := by
  unfold dom at he
  split at he
  · exact (mem_product.mp he).2
  · exact (mem_product.mp (mem_filter.mp he).1).2

def low (g : Geometry) := (bonds g G.dom).filter fun e => e.2 ≠ 3
def high (g : Geometry) := (bonds g G.dom).filter fun e => e.2 = 3

def riseBond (x : T) : Bond := (x,3)

lemma rise_inj : Function.Injective riseBond := fun _ _ h => congrArg Prod.fst h

lemma rise_iff (x : T) : riseBond x ∈ bonds .square G.dom ↔ x ∈ box G.n := by
  unfold dom
  split
  · simp [riseBond,bonds,dirs]
  · simp [riseBond,bonds,dirs,box,a,b]
    omega

lemma high_tri : G.high .tri = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,hh⟩ := mem_filter.mp he
  have h := G.dir_bond he
  norm_num [hh,dirs] at h

lemma high_square : G.high .square = (box G.n).image riseBond := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hh⟩ := mem_filter.mp he
    have h : riseBond e.1 = e := Prod.ext rfl hh.symm
    exact mem_image.mpr ⟨_,(G.rise_iff e.1).mp (h.symm ▸ he),h⟩
  · intro he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(G.rise_iff x).mpr hx,rfl⟩

lemma partition {A : Type} [AddCommMonoid A] (g : Geometry) (f : Bond → A) :
    (∑ e ∈ bonds g G.dom, f e) = (∑ e ∈ G.low g, f e) + ∑ e ∈ G.high g, f e := by
  rw [add_comm,low,high]
  exact (sum_filter_add_sum_filter_not _ (fun e : Bond => e.2 = 3) _).symm

def lowTag (e : Bond) : Edge :=
  if e.2 = 0 then G.edge (e.1,0)
  else if e.2 = 1 then G.edge (e.1,1) else G.edge (e.1-a,2)

def firstTag (e : Bond) := G.edge (e.1,0)
def secondTag (e : Bond) := G.edge (e.1+a,1)

lemma lowTag_back (e : Bond) (he : e.2 ≠ 3) :
    rep G.dom (Square.bond (G.lowTag e)) = rep G.dom e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> norm_num at he <;> norm_num [lowTag,edge,rep,G.reduce_twice,G.reduce_plus]

lemma lowTag_inj (g : Geometry) : Set.InjOn G.lowTag (G.low g) := by
  have h (e) (he : e ∈ G.low g) : rep G.dom (Square.bond (G.lowTag e)) = e := by
    obtain ⟨hm,hi⟩ := mem_filter.mp he
    rw [G.lowTag_back e hi,G.rep_bond hm]
  intro e he f hf ht
  exact (h e he).symm.trans ((congrArg (fun q => rep G.dom (Square.bond q)) ht).trans (h f hf))

private lemma high_tag_inj (g : Geometry) (z : T) :
    Set.InjOn (fun e : Bond => reduce G.dom (e.1+z)) (G.high g) := by
  intro e he f hf h
  obtain ⟨he,hi⟩ := mem_filter.mp he
  obtain ⟨hf,hj⟩ := mem_filter.mp hf
  have hh := congrArg (fun u => reduce G.dom (u-z)) h
  simp only [G.reduce_minus,add_sub_cancel_right] at hh
  exact Prod.ext ((congrArg Prod.fst (G.rep_bond he)).symm.trans
    (hh.trans (congrArg Prod.fst (G.rep_bond hf)))) (hi.trans hj.symm)

lemma firstTag_inj (g : Geometry) : Set.InjOn G.firstTag (G.high g) := by
  intro e he f hf h
  apply G.high_tag_inj g 0 he hf
  simp only [add_zero]
  exact congrArg Prod.fst h

lemma secondTag_inj (g : Geometry) : Set.InjOn G.secondTag (G.high g) := by
  intro e he f hf h
  exact G.high_tag_inj g a he hf (congrArg Prod.fst h)

def completeSlip (Y : Edge → T) (e : Bond) : T :=
  if e.2 = 3 then Y (G.firstTag e) + Y (G.secondTag e) else Y (G.lowTag e)

lemma complete_add (Y Z : Edge → T) (e : Bond) :
    G.completeSlip (Y+Z) e = G.completeSlip Y e + G.completeSlip Z e := by
  unfold completeSlip
  simp only [Pi.add_apply]; split <;> abel

lemma complete_rep (Y : Edge → T) (e : Bond) :
    G.completeSlip Y (rep G.dom e) = G.completeSlip Y e := by
  simp only [completeSlip,rep,lowTag,firstTag,secondTag,edge,G.reduce_plus,G.reduce_minus,
    G.reduce_twice]

lemma complete_bond (Y : Edge → T) (e : Edge) :
    G.completeSlip Y (Square.bond e) = Y (G.edge e) := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> norm_num [completeSlip,lowTag]

def readSlip (m : Bond → T) (e : Edge) := m (rep G.dom (Square.bond e))

lemma read_edge (m : Bond → T) (e : Edge) : G.readSlip m (G.edge e) = G.readSlip m e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> norm_num [readSlip,edge,rep,G.reduce_twice,G.reduce_plus]

lemma read_low {g : Geometry} (m : Bond → T) {e : Bond} (he : e ∈ G.low g) :
    G.completeSlip (G.readSlip m) e = m e := by
  obtain ⟨he,h⟩ := mem_filter.mp he
  simp [completeSlip,h,readSlip,G.lowTag_back e h,G.rep_bond he]

lemma read_high (m : Bond → T) (x : T) (hx : x ∈ box G.n) :
    G.completeSlip (G.readSlip m) (riseBond x) =
      circuit (m ∘ rep G.dom) x 2 + m (riseBond x) := by
  have h : rep G.dom (x,3) = (x,3) := G.rep_bond ((G.rise_iff _).mpr hx)
  simp only [completeSlip,riseBond,↓reduceIte,firstTag,secondTag,G.read_edge]
  norm_num [readSlip,circuit,h]

end Orientation.Ext.Grid
