import Orientation.General.Stability
import Orientation.General.Gaussian
import Orientation.General.FixedIntegral

/-! The three quadratic forms on the same finite-dimensional space,
in physical Cartesian components. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region}

def arrayField (X : ArrayAt g Λ) : Field := fun e =>
  if h : e ∈ bonds g (.fixed Λ) then X ⟨_,h⟩ else 0
def array (p : FixedDraw g Λ) : ArrayAt g Λ := fun e => field g Λ p e

lemma array_sub (p q : FixedDraw g Λ) : array (p-q) = array p - array q := by
  funext e
  simp [array,field_sub]

lemma outside (X : ArrayAt g Λ) (e) (h : e ∉ bonds g (.fixed Λ)) :
    arrayField X e = 0 := by simp [arrayField,h]

lemma arrayField_add (X Y : ArrayAt g Λ) : arrayField (X+Y) = arrayField X + arrayField Y := by
  funext e
  by_cases h : e ∈ bonds g (.fixed Λ) <;> simp [arrayField,h]

lemma arrayField_smul (X : ArrayAt g Λ) (r : ℝ) : arrayField (r • X) = r • arrayField X := by
  funext e
  by_cases h : e ∈ bonds g (.fixed Λ) <;> simp [arrayField,h]

def entry (g : Geometry) (Λ : Region) (x : T) (i : Dir) (l : Axis) : ArrayAt g Λ →ₗ[ℝ] ℝ where
  toFun X := coord (arrayField X (x,i)) l
  map_add' X Y := by rw [arrayField_add]; unfold coord; split <;> simp
  map_smul' r X := by rw [arrayField_smul]; unfold coord; split <;> simp

def extension (g : Geometry) (Λ : Region) (e : Bond) : ArrayAt g Λ →ₗ[ℝ] ℝ where
  toFun X := dot (vector g e.2) (arrayField X e)
  map_add' X Y := by simp [arrayField_add,dot]; ring
  map_smul' r X := by simp [arrayField_smul,dot]; ring

def rot (g : Geometry) (Λ : Region) (x : T) (i : Dir) (l : Axis) : ArrayAt g Λ →ₗ[ℝ] ℝ where
  toFun X := coord (circuit (arrayField X) x i) l
  map_add' X Y := by
    have he : circuit (arrayField (X+Y)) x i =
        circuit (arrayField X) x i + circuit (arrayField Y) x i := by
      simp only [arrayField_add,circuit,Pi.add_apply]
      split_ifs <;> abel
    rw [he]; unfold coord; split <;> simp
  map_smul' r X := by rw [arrayField_smul,circuit_smul]; unfold coord; split <;> simp

def springForm (g : Geometry) (Λ : Region) : QuadraticForm ℝ (ArrayAt g Λ) :=
  ∑ e ∈ bonds g (.fixed Λ), QuadraticMap.linMulLin (extension g Λ e) (extension g Λ e)
def curlForm (g : Geometry) (Λ : Region) : QuadraticForm ℝ (ArrayAt g Λ) :=
  ∑ x ∈ cells (.fixed Λ), ∑ i ∈ triangles g, ∑ l,
    QuadraticMap.linMulLin (rot g Λ x i l) (rot g Λ x i l)
def elasticForm (g : Geometry) (Λ : Region) (K : Kernel) : QuadraticForm ℝ (ArrayAt g Λ) :=
  ∑ z ∈ K.support, ∑ i ∈ dirs g, ∑ j ∈ dirs g, ∑ l, ∑ m, ∑ x ∈ tails g Λ,
    K.block z i j l m • QuadraticMap.linMulLin (entry g Λ x i l) (entry g Λ (x+z) j m)

lemma springForm_eq (X : ArrayAt g Λ) :
    springForm g Λ X = springSq g Λ (arrayField X) := by
  simp [springForm,QuadraticMap.linMulLin,springSq,extension,pow_two]

lemma curlForm_eq (X : ArrayAt g Λ) :
    curlForm g Λ X = curlSq g Λ (arrayField X) := by
  simp [curlForm,QuadraticMap.linMulLin,curlSq,rot,
    Fin.sum_univ_two,coord,sq,dot]

lemma elasticForm_eq (K : Kernel) (X : ArrayAt g Λ) :
    elasticForm g Λ K X = energySum g K (tails g Λ) (arrayField X) := by
  rw [← energy_expand]
  simp only [elasticForm,_root_.sum_apply,smul_apply]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun m _ => sum_congr rfl fun x _ => ?_
  simp [QuadraticMap.linMulLin,entry]
  ring

lemma array_supported (X : ArrayAt g Λ) : Supported (tails g Λ) (arrayField X) :=
  fun _ h _ => outside X _ fun he => h (mem_image_of_mem Prod.fst he)

lemma elasticForm_nn {K : Kernel} (hk : stable g K) (X : ArrayAt g Λ) :
    0 ≤ elasticForm g Λ K X := by
  rw [elasticForm_eq]
  exact energy_nonneg (array_supported X) hk

lemma curlForm_nn (X : ArrayAt g Λ) : 0 ≤ curlForm g Λ X := by
  rw [curlForm_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg' _

lemma form_bound {C : ℝ} {K : Kernel} (hc : SymbolBound g K C) (X : ArrayAt g Λ) :
    springForm g Λ X ≤ C * (elasticForm g Λ K X + curlForm g Λ X) := by
  have h := stability_of_symbol hc (outside X)
  rw [fixed_energy _ _ (outside X),mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  rwa [springForm_eq,elasticForm_eq,curlForm_eq]

def remainder (g : Geometry) (Λ : Region) (K : Kernel) (r t : ℝ) :=
  elasticForm g Λ K + r • curlForm g Λ - t • springForm g Λ

lemma remainder_lower {C r t : ℝ} {K : Kernel} (hk : stable g K) (hc : SymbolBound g K C)
    (ht : 0 ≤ t) (hr : t*C ≤ r) (he : t*C ≤ 1/2) (X : ArrayAt g Λ) :
    elasticForm g Λ K X / 2 ≤ remainder g Λ K r t X := by
  simp only [remainder,sub_apply,add_apply,smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (form_bound hc X) ht,
    mul_le_mul_of_nonneg_right he (elasticForm_nn hk X),
    mul_le_mul_of_nonneg_right hr (curlForm_nn X)]

end Orientation.Ext.Range
