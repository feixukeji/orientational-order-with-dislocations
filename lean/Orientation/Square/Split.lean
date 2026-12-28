import Orientation.Square.Adjoint
import Orientation.Split

/-! Full-plane stress decomposition. Move the rising-diagonal test to its
two-step path, apply the triangular decomposition in physical coordinates,
and put the path error in the last independent circuit coordinate. -/
noncomputable section
open Function Real
namespace Orientation.Ext.Square

private lemma cart_add (u v : V) : cart (u+v) = cart u + cart v := by
  ext <;> simp [cart] <;> ring

private lemma cart_sub (u v : V) : cart (u-v) = cart u - cart v := by
  ext <;> simp [cart] <;> ring

private lemma cart_smul (r : ℝ) (v : V) : cart (r • v) = r • cart v := by
  ext <;> simp [cart] <;> ring

private lemma cart_injective : Injective cart := by
  intro u v h
  have hz : (√3 : ℝ) ≠ 0 := by positivity
  have hu : u.2 = v.2 := by
    apply mul_left_cancel₀ hz
    have he := congrArg Prod.snd h
    simp only [cart] at he
    linarith
  have he := congrArg Prod.fst h
  simp only [cart,hu] at he
  exact Prod.ext (add_right_cancel he) hu

private def uncart (v : V) : V := (v.1-v.2*√3/3, 2*v.2*√3/3)

private lemma cart_uncart (v : V) : cart (uncart v) = v := by
  ext <;> simp only [cart,uncart]
  · ring
  · linear_combination v.2/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

private lemma cart_sq (v : V) : 2 * sq (cart v) ≤ 3 * sq v := by
  have h : 3 * sq v - 2 * sq (cart v) = (v.1-v.2)^2 := by
    simp only [sq,dot,cart]
    linear_combination -(v.2^2/2) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linarith [sq_nonneg (v.1-v.2)]

private def rise (G : Field) (x : T) := G (x,3)

private def triTest (G : Field) (e : Edge) := cart (G (bond e) + route (rise G) e)

private lemma finite_route {w : T → V} (hw : HasFiniteSupport w) :
    HasFiniteSupport (route w) := by
  apply ((hw.image (fun x => (x,(0 : Fin 3)))).union
    (hw.image (fun x => (x+a,(1 : Fin 3))))).subset
  rintro ⟨x,i⟩ h
  fin_cases i
  · exact Or.inl ⟨x,h,rfl⟩
  · exact Or.inr ⟨x-a,h,by simp⟩
  · exact False.elim (h rfl)

private lemma route_sq {w : T → V} (hw : HasFiniteSupport w) :
    ∑ᶠ e, sq (route w e) = 2 * ∑ᶠ x, sq (w x) := by
  have hf : HasFiniteSupport (fun e => sq (route w e)) := (finite_route hw).comp sq_zero
  have hs : ∑ᶠ x, sq (w (x-a)) = ∑ᶠ x, sq (w x) := by
    simpa [sub_eq_add_neg] using
      (finsum_comp_equiv (Equiv.addRight (-a)) (f := fun x => sq (w x)))
  rw [sum_dirs hf,Fin.sum_univ_three]
  simp [route,hs,two_mul]

private lemma finite_triTest {G : Field} (hg : HasFiniteSupport G) :
    HasFiniteSupport (triTest G) :=
  ((finite_bond hg).add (finite_route (row_finite hg 3))).comp
    (g := cart) (by simp [cart])

private lemma triTest_sq {G : Field} (hg : HasFiniteSupport G) :
    ∑ᶠ e, sq (triTest G e) ≤ 6 * ∑ᶠ e, sq (G e) := by
  have hr : HasFiniteSupport (rise G) := row_finite hg 3
  have ht : HasFiniteSupport (fun e => sq (triTest G e)) := (finite_triTest hg).comp sq_zero
  have h₁ : HasFiniteSupport (fun e => 3 * sq (G (bond e))) :=
    (finite_bond hg).comp (g := fun v => 3 * sq v) (by simp)
  have h₂ : HasFiniteSupport (fun e => 3 * sq (route (rise G) e)) :=
    (finite_route hr).comp (g := fun v => 3 * sq v) (by simp)
  have h := finsum_le_finsum ht (h₁.add h₂) (fun e => by
    simp only [Pi.add_apply,triTest]
    linarith [cart_sq (G (bond e) + route (rise G) e),
      sq_add_le (G (bond e)) (route (rise G) e)])
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib h₁ h₂,← mul_finsum,← mul_finsum,route_sq hr] at h
  rw [sum_bonds (show HasFiniteSupport (fun e => sq (G e)) from hg.comp sq_zero)]
  unfold rise at h
  linarith [show 0 ≤ ∑ᶠ e, sq (G (bond e)) from finsum_nonneg fun _ => sq_nonneg' _]

private def back (e : Bond) : Edge :=
  if e.2 = 0 then (e.1,0) else if e.2 = 1 then (e.1,1) else (e.1-a,2)

private lemma back_bond (e : Edge) : back (bond e) = e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [back]

private lemma bond_back (e : Bond) (he : e.2 ≠ 3) : bond (back e) = e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp_all [back]

private def extend (s : Edge → ℝ) (e : Bond) : ℝ :=
  if e.2 = 3 then 0 else s (back e)

private lemma extend_sq (s : Edge → ℝ) (S : Finset Bond) :
    ∑ e ∈ S, extend s e ^ 2 =
      ∑ e ∈ (S.filter (fun e => e.2 ≠ 3)).image back, s e ^ 2 := by
  have hi : Set.InjOn back ↑(S.filter (fun e => e.2 ≠ 3)) := by
    intro e he f hf h
    rw [← bond_back e (Finset.mem_filter.mp he).2,
      ← bond_back f (Finset.mem_filter.mp hf).2,h]
  rw [Finset.sum_image hi,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.2 = 3 <;> simp [extend,he]

private def toTest (G : Field) (h : Face → V) : Test :=
  ⟨fun x => uncart (h (x,false)),
   fun x => uncart (h (x,true)) - uncart (h (x,false)), -rise G⟩

private lemma toTest_tri (G : Field) (h : Face → V) (f : Face) :
    cart ((toTest G h).tri f) = h f := by
  rcases f with ⟨x,c⟩
  cases c <;> simp [Test.tri,toTest,cart_uncart]

private lemma toTest_dual (G : Field) (h : Face → V) (e : Edge) :
    cart (dual (toTest G h) (bond e)) =
      Orientation.dual h e - cart (route (rise G) e) := by
  have ht : cart (Orientation.dual (toTest G h).tri e) = Orientation.dual h e := by
    simp only [Orientation.dual]
    split
    · rw [cart_sub,toTest_tri,toTest_tri]
    · split <;> rw [cart_sub,toTest_tri,toTest_tri]
  have hw : route (toTest G h).up e = -route (rise G) e := by
    obtain ⟨x,i⟩ := e
    fin_cases i <;> simp [toTest,route]
  rw [dual_bond,hw,← sub_eq_add_neg,cart_sub,ht]

private lemma transfer (G : Field) (s : Edge → ℝ) (h : Face → V)
    (hs : ∀ e, triTest G e = s e • dir e + Orientation.dual h e) (e : Bond) :
    G e = extend s e • vector .square e.2 + dual (toTest G h) e := by
  by_cases he : e.2 = 3
  · rcases e with ⟨x,i⟩
    change i = 3 at he
    subst i
    simp [extend,toTest,rise]
  have ha : ∀ k, (bond k).2 ≠ 3 := by
    rintro ⟨x,i⟩
    fin_cases i <;> simp
  rw [← bond_back e he]
  apply cart_injective
  simp only [extend,ha,↓reduceIte]
  rw [cart_add,cart_smul,dir_bond,toTest_dual,back_bond,
    ← add_sub_assoc,← hs,triTest,cart_add,add_sub_cancel_right]

private lemma remainder_sq (v : V) (i : Dir) (r : ℝ) :
    sq (v - r • vector .square i) ≤ 2 * sq v + 4 * r ^ 2 := by
  have h : sq (-(r • vector .square i)) ≤ 2 * r ^ 2 := by
    fin_cases i <;> simp [sq,dot] <;> nlinarith
  rw [sub_eq_add_neg]
  exact (sq_add_le _ _).trans (by linarith)

theorem split_test (D : Finset Bond) (G : Field) :
    ∃ (s : Bond → ℝ) (h : Test),
      (∀ e, cut D G e = s e • vector .square e.2 + dual h e) ∧
      ∀ S : Finset Bond, (∑ e ∈ S, s e ^ 2) + (∑ e ∈ S, sq (dual h e)) ≤
        422 * ∑ e ∈ D, sq (G e) := by
  have hg : HasFiniteSupport (cut D G) := by
    apply D.finite_toSet.subset
    intro e he
    exact by_contra fun hn => he (by simp [cut,hn])
  let F := triTest (cut D G)
  have hf : HasFiniteSupport F := finite_triTest hg
  let E := hf.toFinset
  have ho (e : Edge) (he : e ∉ E) : F e = 0 := by_contra fun hn => he (hf.mem_toFinset.mpr hn)
  have hF (e : Edge) : cut E F e = F e := by
    by_cases he : e ∈ E
    · simp [cut,he]
    · simp [cut,he,ho e he]
  have hn : ∑ e ∈ E, sq (F e) ≤ 6 * ∑ e ∈ D, sq (G e) := by
    have h := triTest_sq hg
    change ∑ᶠ e, sq (F e) ≤ _ at h
    rw [finsum_eq_sum_of_support_subset _ (s := E),
      finsum_eq_sum_of_support_subset (s := D) (fun e => sq (cut D G e))] at h
    · exact h.trans (mul_le_mul_of_nonneg_left (cut_sq D D G) (by norm_num))
    · exact fun e he => by_contra fun hu => he (by simp [cut,hu])
    · exact fun e he => by_contra fun hu => he (by simp [ho e hu])
  obtain ⟨s,h,hs,hb⟩ := Orientation.split_test E F
  have he := transfer (cut D G) s h (fun e => (hF e).symm.trans (hs e))
  refine ⟨extend s,toTest (cut D G) h,he,fun S => ?_⟩
  have hm : ∑ e ∈ S, extend s e ^ 2 ≤ 84 * ∑ e ∈ D, sq (G e) := by
    rw [extend_sq]
    let L := (S.filter (fun e => e.2 ≠ 3)).image back
    have hz : 0 ≤ ∑ e ∈ L, sq (Orientation.dual h e) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg' _
    linarith [hb L]
  have hr := Finset.sum_le_sum (s := S) fun e _ =>
    remainder_sq (cut D G e) e.2 (extend s e)
  have hsub (e : Bond) : cut D G e - extend s e • vector .square e.2 =
      dual (toTest (cut D G) h) e := by rw [he]; abel
  simp_rw [hsub] at hr
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hr
  linarith [cut_sq D S G]

end Orientation.Ext.Square
