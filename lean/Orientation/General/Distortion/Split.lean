import Orientation.General.KernelTests
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Represent a scalar spring test in the positive definite form given by
the sum of elastic and circulation energies. The two parts of the resulting
functional will be charged to different factors of the comparison kernel. -/
noncomputable section
open Finset
namespace Orientation.Ext.Range

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def bil (Q : QuadraticForm ℝ E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (1/2 : ℝ) • Q.polarBilin

lemma bil_apply (Q : QuadraticForm ℝ E) (x y : E) :
    bil Q x y = (Q (x+y) - Q x - Q y) / 2 := by
  simp only [bil,LinearMap.smul_apply,QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar,smul_eq_mul]
  ring

lemma bil_self (Q : QuadraticForm ℝ E) (x : E) : bil Q x x = Q x := by
  rw [bil_apply,QuadraticMap.map_add_self,nsmul_eq_mul]
  push_cast
  ring

lemma bil_sum (Q P : QuadraticForm ℝ E) (x y : E) :
    bil (Q+P) x y = bil Q x y + bil P x y := by
  simp only [bil_apply,add_apply]
  ring

lemma bil_cauchy (Q : QuadraticForm ℝ E) (hn : ∀ x, 0 ≤ Q x) (x y : E) :
    (bil Q x y)^2 ≤ Q x * Q y := by
  have h (t : ℝ) : 0 ≤ Q y * (t*t) + (2 * bil Q x y) * t + Q x := by
    have hh := bil_apply Q x (t • y)
    rw [map_smul,smul_eq_mul,QuadraticMap.map_smul,smul_eq_mul] at hh
    linarith only [hh,hn (x + t • y)]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

lemma bil_repr [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E)
    (h : ∀ x, Q x = 0 → x = 0) (L : E →ₗ[ℝ] ℝ) : ∃ y, bil Q y = L := by
  have hi : Function.Injective (bil Q) := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    rw [← bil_self,map_sub (bil Q),he,sub_self,LinearMap.zero_apply]
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →ₗ[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi L

end

variable {g : Geometry} {K : Kernel} {Λ : Region} {C S : ℝ}

lemma form_definite (hk : stable g K) (X : ArrayAt g Λ)
    (h : (elasticForm g Λ K + curlForm g Λ) X = 0) : X = 0 := by
  obtain ⟨he,hc⟩ := (add_eq_zero_iff_of_nonneg (elasticForm_nn hk X) (curlForm_nn X)).mp h
  rw [curlForm_eq,curlSq] at hc
  have hclosed : Periodic.Closed g (arrayField X) := by
    intro x i hi
    by_cases hx : x ∈ cells (.fixed Λ)
    · have hh := (sum_eq_zero_iff_of_nonneg
        (fun x _ => sum_nonneg fun _ _ => sq_nonneg' _)).mp hc x hx
      exact sq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg' _)).mp hh i hi)
    · exact circuit_outside _ (outside X) x hx i
  rw [elasticForm_eq] at he
  have hz := strict (array_supported X) hclosed hk he
  funext e
  have hh : arrayField X e.val = 0 := hz e.val.1 e.val.2 ((bond_mem _).mp e.property).1
  simpa [arrayField] using hh

def panels (g : Geometry) (Λ : Region) := cells (.fixed Λ) ×ˢ triangles g

def circulation (X : ArrayAt g Λ) (f : Bond) := circuit (arrayField X) f.1 f.2

lemma curlSum (X : ArrayAt g Λ) :
    ∑ f ∈ panels g Λ, sq (circulation X f) = curlForm g Λ X := by
  rw [panels,sum_product,curlForm_eq]
  rfl

lemma bil_curl (Y X : ArrayAt g Λ) :
    bil (curlForm g Λ) Y X = ∑ f ∈ panels g Λ, dot (circulation Y f) (circulation X f) := by
  rw [bil_apply,← curlSum,← curlSum,← curlSum,← sum_sub_distrib,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun f _ => ?_
  have he : circulation (Y+X) f = circulation Y f + circulation X f := by
    simp only [circulation,arrayField_add,circuit,Pi.add_apply]
    split_ifs <;> abel
  rw [he]
  simp [sq,dot]
  ring

def chargeAt (p : FixedDraw g Λ) (f : Bond) :=
  circuit (installed g Λ p).2 f.1 f.2

lemma chargeAt_sub (p q : FixedDraw g Λ) (f : Bond) :
    chargeAt (p-q) f = chargeAt p f - chargeAt q f := by
  have h : (installed g Λ (p-q)).2 = (installed g Λ p).2 - (installed g Λ q).2 := by
    funext e
    simp only [installed,install,Prod.fst_sub,Pi.sub_apply]
    split <;> simp
  rw [chargeAt,h,circuit_sub]
  rfl

lemma curl_work (Y : ArrayAt g Λ) (p : FixedDraw g Λ) :
    bil (curlForm g Λ) Y (array p) =
      -∑ f ∈ panels g Λ, dot (circulation Y f) (point g (chargeAt p f)) := by
  rw [bil_curl,← sum_neg_distrib]
  refine sum_congr rfl fun f hf => ?_
  have he : circulation (array p) f = -point g (chargeAt p f) :=
    array_circuit p f.1 f.2 (mem_product.mp hf).2
  rw [he]
  simp [dot]
  ring

/-- No small-temperature factor appears in the bound for the part `f`
paid for by the residual Gaussian. -/
theorem split_linear (hk : stable g K) (hs : SymbolBound g K C) (hc : 0 < C)
    (hS : 0 ≤ S) (L : ArrayAt g Λ →ₗ[ℝ] ℝ)
    (hL : ∀ X, L X ^ 2 ≤ S * springForm g Λ X) :
    ∃ (Y : ArrayAt g Λ) (f : ArrayAt g Λ →ₗ[ℝ] ℝ),
      curlForm g Λ Y ≤ C * S ∧
      (∀ X, f X ^ 2 ≤ C * S * elasticForm g Λ K X) ∧
      ∀ p : FixedDraw g Λ, L (array p) =
        -(∑ j ∈ panels g Λ, dot (circulation Y j) (point g (chargeAt p j))) + f (array p) := by
  let Q := elasticForm g Λ K + curlForm g Λ
  obtain ⟨Y,hY⟩ := bil_repr Q (form_definite hk) L
  have hq : Q Y ≤ C * S := by
    have hv := (hL Y).trans (mul_le_mul_of_nonneg_left (form_bound hs Y) hS)
    rw [← hY,bil_self] at hv
    change Q Y ^ 2 ≤ S * (C * Q Y) at hv
    by_cases hy : 0 < Q Y
    · exact le_of_mul_le_mul_right (by linarith only [hv]) hy
    · exact (not_lt.mp hy).trans (mul_nonneg hc.le hS)
  change elasticForm g Λ K Y + curlForm g Λ Y ≤ _ at hq
  refine ⟨Y,bil (elasticForm g Λ K) Y,by linarith [elasticForm_nn hk Y],fun X => ?_,fun p => ?_⟩
  · exact (bil_cauchy _ (elasticForm_nn hk) Y X).trans (mul_le_mul_of_nonneg_right
      (by linarith [curlForm_nn Y]) (elasticForm_nn hk X))
  · rw [← hY]
    unfold Q
    rw [bil_sum,curl_work,add_comm]

end Orientation.Ext.Range
