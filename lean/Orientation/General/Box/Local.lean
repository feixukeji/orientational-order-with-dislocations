import Orientation.General.Box.Ordinary

/-! Uniform bounds on all individual triangle channels. Shifts of the
backward triangles have multiplicity one also at a periodic seam. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid

variable (G : Grid)
lemma shift_inj (z : T) : Set.InjOn (fun x => reduce G.dom (x-z)) G.zone := by
  intro x hx y hy he
  by_cases hw : G.periodic
  · have h := congrArg (fun v => reduce G.dom (v+z)) he
    have hz : G.zone = box G.n := ite_eq_left hw
    simp only [hz,mem_coe] at hx hy
    simp only [red_add,sub_add_cancel,G.red_mem hx,G.red_mem hy] at h
    exact h
  · simpa [dom,hw,reduce] using he

lemma shift_cost (h : Face → V) (z : T) (j : Bool) :
    ∑ x ∈ G.zone, sq (G.prolong h (x-z,j)) ≤ ∑ x ∈ box G.n, sq (h (x,j)) := by
  let f := fun x => reduce G.dom (x-z)
  let D := G.zone.filter fun x => f x ∈ box G.n
  have hD : D.image f ⊆ box G.n := image_subset_iff.mpr fun _ hx => (mem_filter.mp hx).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hD (f := fun x => sq (h (x,j)))
    (fun _ _ _ => sq_nonneg' _))
  rw [sum_image ((G.shift_inj z).mono (show ↑D ⊆ (G.zone : Set T) from fun _ hx =>
    (mem_filter.mp hx).1))]
  unfold D
  rw [sum_filter]
  apply sum_le_sum
  intro x _
  simp only [prolong,down,F,mem_product,mem_univ,and_true,f]
  split <;> simp

lemma total_ordinary (h : Face → V) :
    ∑ x ∈ G.zone, dualCost .tri (G.prolong h) x ≤ 6 * ∑ f ∈ G.F, sq (h f) := by
  have le (v w : V) : sq (v-w) ≤ 2*sq v + 2*sq w := by
    have hh := sq_nonneg' (v+w)
    simp [sq,dot] at *
    linarith
  let u (x : T) := sq (G.prolong h (x,true))
  let v (z x : T) := sq (G.prolong h (x-z,false))
  have hh (x) : dualCost .tri (G.prolong h) x ≤ 6*u x+2*(v a x+v b x+v 0 x) := by
    simp only [Free.dual_formula,Free.last,↓reduceIte,v,u,sub_zero]
    linarith only [le (G.prolong h (x,true)) (G.prolong h (x-a,false)),
      le (G.prolong h (x,true)) (G.prolong h (x-b,false)),
      le (G.prolong h (x,true)) (G.prolong h (x,false))]
  apply (sum_le_sum fun x _ => hh x).trans
  have hu := G.shift_cost h 0 true
  have hv (z) : ∑ x ∈ G.zone, v z x ≤ ∑ x ∈ box G.n, sq (h (x,false)) :=
    G.shift_cost h z false
  simp only [sub_zero] at hu
  rw [F,sum_product]
  simp only [Fintype.sum_bool,sum_add_distrib,← mul_sum,u]
  linarith only [hu,hv a,hv b,hv 0]

def coordTest (g : Geometry) (v : V) := if g = .tri then v else Square.invT v

lemma coord_dot (g : Geometry) (v : V) (m : T) :
    dot (coordTest g v) (lat m) = dot v (point g m) := by
  cases g
  · rfl
  · exact Square.second_dot _ _

lemma coord_le (g : Geometry) (v : V) : sq (coordTest g v) ≤ 2 * sq v := by
  cases g
  · change sq v ≤ 2 * sq v
    linarith [sq_nonneg' v]
  · exact Square.invT_upper _

def leftTest (g : Geometry) (h : Bond → V) (f : Face) :=
  coordTest g (h (f.1,if f.2 then 0 else 1))
def rightTest (g : Geometry) (h : Bond → V) (f : Face) :=
  coordTest g (h (f.1,if f.2 then 2 else 3))

lemma slot_eq (g : Geometry) (h : Bond → V) (z : Config) :
    G.signal g 0 (G.prolong (leftTest g h)) (rightTest g h) z = -G.slotWork g h z := by
  simp only [signal,Pi.zero_apply,zero_mul,sum_const_zero,zero_add]
  rw [sum_congr rfl (s₁ := G.F) (g := fun f =>
      -dot (leftTest g h f) (lat (circuit z.2 f.1 (if f.2 then 0 else 1))))
    (fun f hf => by rw [G.prolong_on _ hf]),slotWork,cells_eq,extra]
  cases g
  · rw [ite_eq_left rfl,sum_empty,add_zero,F,sum_product,← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by simp [leftTest,coord_dot,triangles]
  · rw [ite_eq_right (by decide : ¬ Geometry.square = .tri),F,sum_product,sum_product,
      ← sum_add_distrib,← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [show triangles .square = univ from rfl,Fin.sum_univ_four]
    simp [leftTest,rightTest,coord_dot]
    ring

lemma slots_cost (g : Geometry) (h : Bond → V) :
    6 * (∑ f ∈ G.F, sq (leftTest g h f)) + (∑ f ∈ G.extra g, sq (rightTest g h f)) ≤
      12 * ∑ x ∈ cells G.dom, ∑ i ∈ triangles g, sq (h (x,i)) := by
  rw [cells_eq,extra]
  cases g
  · rw [ite_eq_left rfl,sum_empty,add_zero,F,sum_product,mul_sum,mul_sum]
    apply sum_le_sum
    intro x _
    simp [triangles,leftTest]
    linarith only [coord_le .tri (h (x,0)),coord_le .tri (h (x,1))]
  · rw [ite_eq_right (by decide : ¬ Geometry.square = .tri),F,sum_product,sum_product,
      mul_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro x _
    rw [show triangles .square = univ from rfl,Fin.sum_univ_four]
    simp [leftTest,rightTest]
    linarith only [coord_le .square (h (x,0)),coord_le .square (h (x,1)),
      coord_le .square (h (x,2)),coord_le .square (h (x,3)),sq_nonneg' (h (x,2)),sq_nonneg' (h (x,3))]

variable {G} {g : Geometry} {ν : Dir → ℝ} {w : Core} {β C ε η : ℝ}
theorem Characteristic.local_bound (hc : G.Characteristic g ν w β C ε)
    (hn : Normalized g G.dom (springs g ν) w β) (he : 0 ≤ ε) (hu : 24*ε ≤ η) :
    G.LocalBound g (springs g ν) w β η := by
  intro h
  have hH : 0 ≤ 6 * ∑ f ∈ G.F, sq (leftTest g h f) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg' _)
  have hm := hc.moment hn he _ (rightTest g h) hH (G.ordinary _ (G.total_ordinary _))
  simp only [slot_eq,neg_sq] at hm
  refine ⟨hm.1,hm.2.trans ?_⟩
  have hv : 0 ≤ ∑ x ∈ cells G.dom, ∑ i ∈ triangles g, sq (h (x,i)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg' _
  linarith only [mul_le_mul_of_nonneg_left (G.slots_cost g h) he,mul_le_mul_of_nonneg_right hu hv]

end Orientation.Ext.Grid
