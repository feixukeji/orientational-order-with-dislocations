import Orientation.Square.Phase

/-! A square boundary test uses the same potential on both faces of the
first triangulation. Its triangular dual cost is the square Dirichlet cost. -/
noncomputable section
open Function Finset
namespace Orientation.Ext.Square

variable {Λ : Region}

def boundaryTest (A : Region) (h₀ : Face → V) (f : Face) : V :=
  -(if f.1 ∈ A then h₀ (f.1,true) else 0)

lemma boundary_outside (p : FixedDraw Λ) (x : T) (hx : x ∉ cells (.fixed Λ)) :
    boundary (state p).2 x = 0 := by
  have hc := circuit_outside _ (slip_outside p) x hx
  rw [← (circuit_pair _ _).1,hc,hc,add_zero]

lemma faceWork_phase (A : Region) (h₀ : Face → V) (p : FixedDraw Λ) :
    faceWork .square (.fixed Λ) A h₀ (state p) = phase 0 (boundaryTest A h₀) 0 p := by
  let eqn := fun x => dot (if x ∈ A then h₀ (x,true) else 0)
    (point .square (boundary (state p).2 x))
  have hA : faceWork .square (.fixed Λ) A h₀ (state p) = ∑ᶠ x, eqn x := by
    rw [finsum_eq_sum_of_support_subset _ (s := A)]
    · apply sum_congr (show faceSites (.fixed Λ) A = A by rfl)
      intro x hx
      simp [eqn,hx]
    · exact fun x hx => by_contra fun hn => hx (by simp [eqn,show x ∉ A from hn,dot])
  have hc : ∑ᶠ x, eqn x = ∑ x ∈ cells (.fixed Λ), eqn x :=
    finsum_eq_sum_of_support_subset _ (fun x hx => by_contra fun hn =>
      hx (by simp [eqn,boundary_outside p x hn,dot]))
  rw [hA,hc,phase,panel_first]
  have hz (y : V) : dot 0 y = 0 := by simp [dot]
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_sub,hz,sub_zero,panel,sum_product,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  simp only [eqn,← (circuit_pair (state p).2 x).1,point_add,boundaryTest,first,
    Bool.false_eq_true,↓reduceIte,dot,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
  ring

lemma boundary_cost_row (Λ A : Region) (h₀ : Face → V) (x : T) :
    ∑ i : Fin 3, sq (Orientation.dual (boundaryTest A h₀) (x,i)) =
      dualCost .square (Ext.extend (.fixed Λ) A h₀) x := by
  simp [Fin.sum_univ_three,Orientation.dual,boundaryTest,dualCost,Ext.extend,faceSites,reduce,
    sq,dot]
  ring!

lemma finite_boundary_cost (Λ A : Region) (h₀ : Face → V) :
    HasFiniteSupport (dualCost .square (Ext.extend (.fixed Λ) A h₀)) := by
  let R := A ∪ A.image (fun x => x+a) ∪ A.image (fun x => x+b)
  apply R.finite_toSet.subset
  intro x hx
  by_contra hn
  have h₀x : x ∉ A := fun h => hn (mem_union_left _ (mem_union_left _ h))
  have ha : x-a ∉ A := fun h => hn (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨x-a,h,sub_add_cancel _ _⟩)))
  have hb : x-b ∉ A := fun h => hn (mem_union_right _
    (mem_image.mpr ⟨x-b,h,sub_add_cancel _ _⟩))
  exact hx (by simp [dualCost,Ext.extend,reduce,faceSites,h₀x,ha,hb])

lemma boundary_ordinary (Λ A : Region) (h₀ : Face → V) (S : Finset Edge) :
    ∑ e ∈ S, sq (Orientation.dual (boundaryTest A h₀) e) ≤
      Ext.cost .square (.fixed Λ) A h₀ := by
  let L := S.image Prod.fst
  have hsub : S ⊆ L ×ˢ (univ : Finset (Fin 3)) :=
    fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg' _)).trans
  rw [sum_product]
  simp_rw [boundary_cost_row Λ]
  let F := dualCost .square (Ext.extend (.fixed Λ) A h₀)
  have hf : HasFiniteSupport F := finite_boundary_cost Λ A h₀
  change ∑ x ∈ L, F x ≤ ∑ᶠ x, F x
  rw [finsum_eq_sum_of_support_subset _ (s := L ∪ hf.toFinset)
    (fun x hx => mem_union_right _ (hf.mem_toFinset.mpr hx))]
  apply sum_le_sum_of_subset_of_nonneg subset_union_left
  intro x _ _
  change 0 ≤ dualCost .square _ x
  rw [← boundary_cost_row]
  exact sum_nonneg fun _ _ => sq_nonneg' _

theorem face_phase (Λ A : Region) (h₀ : Face → V) :
    ∃ (h : Face → V) (H : ℝ), 0 ≤ H ∧
      (∀ p : FixedDraw Λ, faceWork .square (.fixed Λ) A h₀ (state p) = phase 0 h 0 p) ∧
      (∀ t : ℝ, phaseBudget Λ (faceMap ∘ (t • h)) (t^2*H)) ∧
      H ≤ Ext.cost .square (.fixed Λ) A h₀ := by
  refine ⟨boundaryTest A h₀,Ext.cost .square (.fixed Λ) A h₀,?_,faceWork_phase A h₀,
    scaled_ordinary (boundary_ordinary Λ A h₀),le_rfl⟩
  simpa using boundary_ordinary Λ A h₀ ∅

end Orientation.Ext.Square
