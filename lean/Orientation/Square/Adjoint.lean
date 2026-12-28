import Orientation.Square.Korn

/-! The independent coordinates are the boundary, circuit 0 and circuit 2.
The two other triangles can be used by a change of test coordinates. -/
noncomputable section
open Function
namespace Orientation.Ext.Square

structure Test where
  base : T → V
  down : T → V
  up : T → V

def pairing (h : Test) (X : Field) (x : T) :=
  dot (h.base x) (boundary X x) + dot (h.down x) (circuit X x 0) +
    dot (h.up x) (circuit X x 2)

def ofTriangles (g : Bond → V) : Test :=
  ⟨fun x => g (x,1) + g (x,3), fun x => g (x,0) - g (x,1),
    fun x => g (x,2) - g (x,3)⟩

lemma pairing_triangles (g : Bond → V) (X : Field) (x : T) :
    pairing (ofTriangles g) X x = ∑ i, dot (g (x,i)) (circuit X x i) := by
  have h := circuit_pair X x
  rw [pairing,Fin.sum_univ_four,eq_sub_of_add_eq' h.1,eq_sub_of_add_eq' h.2]
  simp [ofTriangles,dot]
  ring

def Test.tri (h : Test) (f : Face) : V :=
  if f.2 then h.base f.1 + h.down f.1 else h.base f.1

/-- Replace the rising diagonal by the horizontal and then the vertical edge. -/
def route (w : T → V) (e : Edge) : V :=
  if e.2 = 0 then w e.1 else if e.2 = 1 then w (e.1-a) else 0

def dual (h : Test) (e : Bond) : V :=
  let x := e.1
  if e.2 = 0 then h.base x + h.down x - h.base (x-b) + h.up x
  else if e.2 = 1 then h.base (x-a) - (h.base x + h.down x) + h.up (x-a)
  else if e.2 = 2 then h.down (x-a)
  else -h.up x

lemma dual_bond (h : Test) (e : Edge) :
    dual h (bond e) = Orientation.dual h.tri e + route h.up e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [dual,Orientation.dual,Test.tri,route]

@[simp] lemma dual₃ (h : Test) (x : T) : dual h (x,3) = -h.up x := rfl

lemma finite_dot {ι : Type} {X : ι → V} (hx : HasFiniteSupport X) (g : ι → V) :
    HasFiniteSupport (fun i => dot (g i) (X i)) := by
  apply Set.Finite.subset hx
  intro i h hz
  exact h (by simp [dot,hz])

lemma finite_bond {M : Type} [Zero M] {X : Bond → M} (hx : HasFiniteSupport X) :
    HasFiniteSupport (X ∘ bond) :=
  HasFiniteSupport.comp_of_injective bond_injective hx

lemma finite_curl {M : Type} [AddCommGroup M] {X : Bond → M} (hx : HasFiniteSupport X) :
    HasFiniteSupport (curl (X ∘ bond)) :=
  finite_incidence (finite_bond hx) (finite_bond hx)

lemma total_boundary {M : Type} [AddCommGroup M] {X : Bond → M} (hx : HasFiniteSupport X) :
    ∑ᶠ x, boundary X x = 0 := by
  have h := sum_curl (finite_bond hx)
  rw [sum_dirs (finite_curl hx),Fintype.sum_bool,
    ← finsum_add_distrib (row_finite (finite_curl hx) true)
      (row_finite (finite_curl hx) false)] at h
  exact (finsum_congr (fun x => (circuit_pair X x).1.symm)).trans h

lemma finite_shift {ι : Type} {M : Type} [AddCommGroup M] {X : T × ι → M}
    (hx : HasFiniteSupport X) (i : ι) (z : T) :
    HasFiniteSupport (fun x => X (x+z,i)) :=
  HasFiniteSupport.comp_of_injective (g := fun x => x+z)
    (Equiv.addRight z).injective (row_finite hx i)

lemma finite_circuit₂ {M : Type} [AddCommGroup M] {X : Bond → M}
    (hx : HasFiniteSupport X) : HasFiniteSupport (fun x => circuit X x 2) :=
  ((row_finite hx 0).add (finite_shift hx 1 a)).sub (row_finite hx 3)

lemma route_pair (w : T → V) {X : Field} (hx : HasFiniteSupport X) :
    ∑ᶠ x, dot (w x) (circuit X x 2) =
      (∑ᶠ e, dot (route w e) (X (bond e))) - ∑ᶠ x, dot (w x) (X (x,3)) := by
  have ht : HasFiniteSupport (fun e => dot (route w e) (X (bond e))) :=
    finite_dot (finite_bond hx) _
  have hs : ∑ᶠ x, dot (w (x-a)) (X (x,1)) = ∑ᶠ x, dot (w x) (X (x+a,1)) := by
    simpa using (finsum_comp_equiv (Equiv.addRight a)
      (f := fun x => dot (w (x-a)) (X (x,1)))).symm
  rw [sum_dirs ht,Fin.sum_univ_three]
  have hz : ∑ᶠ x, dot (route w (x,2)) (X (bond (x,2))) = 0 := by simp [route,dot]
  rw [hz,add_zero]
  change _ = ((∑ᶠ x, dot (w x) (X (x,0))) + ∑ᶠ x, dot (w (x-a)) (X (x,1))) - _
  erw [hs,← finsum_add_distrib (finite_dot (row_finite hx 0) w)
      (finite_dot (finite_shift hx 1 a) w),
    ← finsum_sub_distrib ((finite_dot (row_finite hx 0) w).add
      (finite_dot (finite_shift hx 1 a) w)) (finite_dot (row_finite hx 3) w)]
  apply finsum_congr
  intro x
  norm_num [circuit,dot]
  ring

theorem adjoint (h : Test) {X : Field} (hx : HasFiniteSupport X) :
    ∑ᶠ x, pairing h X x = ∑ᶠ e, dot (dual h e) (X e) := by
  have ht := finite_dot (finite_curl hx) h.tri
  have hp : ∑ᶠ x, pairing h X x =
      (∑ᶠ f, dot (h.tri f) (curl (X ∘ bond) f)) + ∑ᶠ x, dot (h.up x) (circuit X x 2) := by
    erw [sum_dirs ht,Fintype.sum_bool,
      ← finsum_add_distrib (row_finite ht true) (row_finite ht false),
      ← finsum_add_distrib ((row_finite ht true).add (row_finite ht false))
        (finite_dot (finite_circuit₂ hx) h.up)]
    apply finsum_congr
    intro x
    simp only [pairing,← (circuit_pair X x).1,curl_bond,Test.tri,Bool.false_eq_true,
      ↓reduceIte,dot,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  rw [hp,Orientation.adjoint _ (finite_bond hx),route_pair _ hx,
    sum_bonds (finite_dot hx (dual h)),← add_sub_assoc]
  change ((∑ᶠ e, dot (Orientation.dual h.tri e) (X (bond e))) + _) - _ = _
  erw [← finsum_add_distrib (finite_dot (finite_bond hx) (Orientation.dual h.tri))
    (finite_dot (finite_bond hx) (route h.up)),sub_eq_add_neg,← finsum_neg_distrib]
  congr 1
  · apply finsum_congr
    intro e
    simp [dual_bond,dot]
    ring
  · apply finsum_congr
    intro x
    simp [dot]
    ring

end Orientation.Ext.Square
