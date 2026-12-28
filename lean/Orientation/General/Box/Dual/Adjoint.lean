import Orientation.General.Box.Dual.Factor

/-! Testing a single projected bond. Both faces are read on the cover;
the coefficient is zero for a face beyond a free wall. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Grid

def impulse (e : Edge) (z : T) (f : Edge) : T := if f = e then z else 0

variable (G : Grid)

lemma first_impulse (e : Edge) (z : T) (f : Face) :
    G.firstCharge (impulse (G.edge e) z) f =
      (if G.down f = G.down (leftFace e) then z else 0) -
      (if G.down f = G.down (rightFace e) then z else 0) := by
  obtain ⟨x,i⟩ := e
  obtain ⟨y,j⟩ := f
  cases j <;> fin_cases i <;>
    norm_num [firstCharge,curl,impulse,edge,down,leftFace,rightFace,G.reduce_shift_iff]

lemma probe_impulse (v : Face → V) (e : Edge) (z : T) :
    Joint.probe G.F (G.onFaces v) (G.firstCharge (impulse (G.edge e) z)) =
      -dot (dual (G.onFaces v) e) (lat z) := by
  have hd (w : Face → V) : dual w e = w (leftFace e) - w (rightFace e) := by
    obtain ⟨x,i⟩ := e
    fin_cases i <;> simp [dual,leftFace,rightFace]
  have hh (u w t : V) : dot u (w-t) = dot u w - dot u t := by simp [dot]; ring
  have he (f : Face) : G.firstCharge (impulse (G.edge e) z) f =
      (if f = G.down (leftFace e) then z else 0) -
      (if f = G.down (rightFace e) then z else 0) ∨ f ∉ G.F := by
    by_cases hf : f ∈ G.F
    · exact Or.inl (by rw [G.first_impulse,G.down_id hf])
    · exact Or.inr hf
  have hs (p : Face) :
      (∑ f ∈ G.F, dot (v f) (lat (if f = G.down p then z else 0))) =
        dot (G.onFaces v p) (lat z) := by
    have h (f : Face) : dot (v f) (lat (if f = G.down p then z else 0)) =
        if f = G.down p then dot (v f) (lat z) else 0 := by split <;> simp [dot]
    simp_rw [h]
    rw [sum_ite_eq']
    unfold onFaces
    split <;> simp [dot]
  rw [G.probe_onFaces,hd]
  change (∑ f ∈ G.F, -dot (v f) (lat (G.firstCharge (impulse (G.edge e) z) f))) = _
  rw [sum_neg_distrib]
  congr 1
  rw [show ∀ u w t, dot (u-w) t = dot u t - dot w t by intros; simp [dot]; ring,
    ← hs,← hs,← sum_sub_distrib]
  exact sum_congr rfl fun f hf => by rw [(he f).resolve_right (not_not.mpr hf),lat_sub,hh]

def collect (D : Finset Bond) (tag : Bond → Edge) (W : Field) (e : Edge) :=
  ∑ f ∈ D, if tag f = e then W f else 0

lemma collect_dot (D : Finset Bond) (tag : Bond → Edge) (g : Geometry) (U : Field)
    (e : Edge) (z : T) :
    dot (collect D tag (covector g ∘ U) e) (lat z) =
      ∑ f ∈ D, dot (U f) (point g (impulse e z (tag f))) := by
  have hs (X : Field) : dot (∑ f ∈ D, X f) (lat z) = ∑ f ∈ D, dot (X f) (lat z) := by
    simp [dot,Prod.fst_sum,Prod.snd_sum,sum_add_distrib,sum_mul]
  rw [collect,hs]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : tag f = e
  · simpa [h,impulse] using covector_dot g (U f) z
  · simp [h,impulse,dot]

/-- The coefficient at a projected triangular bond consists of its own
load and the two possible contributions from completed rising diagonals. -/
def edgeLoad (g : Geometry) (U : Field) (e : Edge) :=
  let W := covector g ∘ U
  collect (G.low g) G.lowTag W e +
    (collect (G.high g) G.firstTag W e + collect (G.high g) G.secondTag W e)

lemma edgeWork_impulse (g : Geometry) (U : Field) (e : Edge) (z : T) :
    G.edgeWork g U (impulse e z) = dot (G.edgeLoad g U e) (lat z) := by
  have hs (u v w : V) : dot (u+v) w = dot u w + dot v w := by simp [dot]; ring
  change (∑ f ∈ bonds g G.dom, dot (U f) (point g (G.completeSlip (impulse e z) f))) = _
  simp only [G.partition g,edgeLoad,hs,collect_dot]
  congr 1
  · exact sum_congr rfl fun f hf => by simp [completeSlip,(mem_filter.mp hf).2]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    simp only [completeSlip,(mem_filter.mp hf).2,↓reduceIte,point_add]
    simp [dot]; ring

def reciprocalPart (g : Geometry) (U : Field) (h : Face → V) (e : Edge) :=
  dual h e + G.edgeLoad g U (G.edge e)

lemma Represents.reciprocal {G : Grid} {g : Geometry} {U : Field} {v : Face → V}
    (h : G.Represents g U (G.onFaces v)) (e : Edge) :
    Orientation.reciprocal (G.reciprocalPart g U (G.onFaces v) e) := by
  have hd (z : T) :
      ∃ j : ℤ, dot (G.reciprocalPart g U (G.onFaces v) e) (lat z) = 2*π*j := by
    obtain ⟨j,hj⟩ := h (impulse (G.edge e) z)
    rw [G.edgeWork_impulse,G.probe_impulse] at hj
    refine ⟨j,?_⟩
    have hs (x y w : V) : dot (x+y) w = dot x w + dot y w := by simp [dot]; ring
    rw [reciprocalPart,hs,hj]
    ring
  exact ⟨hd a,hd b⟩

lemma reciprocal_part_sq (g : Geometry) (U : Field) (h : Face → V) (e : Edge) :
    sq (dual h e - G.reciprocalPart g U h e) = sq (G.edgeLoad g U (G.edge e)) := by
  rw [reciprocalPart,show ∀ x y : V, x-(x+y) = -y by intros; abel]
  simp [sq,dot]

end Orientation.Ext.Grid
