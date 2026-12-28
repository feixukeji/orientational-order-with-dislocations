import Orientation.General.Forms
import Orientation.General.CoreSplit

/-! A finite sample comparison for a spring law transfers to a finite-range
law with the same charges. Only the residual nonnegative quadratic form is
diagonalized, on the finite array of incident bonds. -/
noncomputable section
open Finset Real MeasureTheory
namespace Orientation.Ext.Range

variable {g : Geometry} {Λ : Region} {K : Kernel} {w : Core} {β w₀ t r C : ℝ}

def coefficients (g : Geometry) (i : Dir) := sq (vector g i)
def referenceLaw (g : Geometry) := Law.springs (coefficients g)

lemma coefficients_pos (g : Geometry) (i : Dir) : 0 < coefficients g i := by
  cases g <;> fin_cases i <;>
    norm_num [coefficients,sq,vector,point,step,phys,cart,a,b,dot] <;>
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma array_on (p : FixedDraw g Λ) (x : T) (i : Dir) (hi : i ∈ dirs g) :
    arrayField (array p) (x,i) = field g Λ p (x,i) := by
  by_cases he : (x,i) ∈ bonds g (.fixed Λ)
  · simp [arrayField,array,he]
  have hv := he
  rw [bond_mem,and_iff_right hi,not_or] at hv
  rw [outside _ _ he]
  have hr : rep (.fixed Λ) (x,i) = (x,i) := rfl
  simp [field,raw,installed,install,hr,he,inc,reduce,mobile,hv,phys,cart,point]
  rfl

lemma array_circuit (p : FixedDraw g Λ) (x : T) (i : Dir) (hi : i ∈ triangles g) :
    circuit (arrayField (array p)) x i = -point g (circuit (installed g Λ p).2 x i) := by
  rw [← circuit_raw]
  change _ = circuit (field g Λ p) x i
  cases g
  · fin_cases i <;> norm_num [triangles] at hi <;>
      norm_num [circuit,array_on p _ _ (Periodic.dir0 _),array_on p _ _ (Periodic.dir1 _),
        array_on p _ _ (Periodic.dir2 _)]
  · have h (j : Dir) : j ∈ dirs .square := by simp [dirs]
    simp only [circuit,array_on p _ _ (h _)]

lemma curl_array (p : FixedDraw g Λ) :
    curlForm g Λ (array p) =
      ∑ x ∈ cells (.fixed Λ), ∑ i ∈ triangles g, sq (point g (circuit (installed g Λ p).2 x i)) := by
  rw [curlForm_eq,curlSq]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i hi => ?_
  rw [array_circuit p x i hi]
  simp [sq,dot]

lemma spring_array (p : FixedDraw g Λ) :
    localElastic g (.fixed Λ) (referenceLaw g) (field g Λ p) = springForm g Λ (array p) / 2 := by
  simp only [referenceLaw,localElastic,springForm_eq,springSq]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have hv : 0 < √(sq (vector g e.2)) := sqrt_pos.mpr (coefficients_pos g _)
  simp only [arrayField,he,↓reduceDIte,array,projection,coefficients]
  rw [mul_div_cancel_left₀ _ hv.ne']

lemma elastic_array (K : Kernel) (p : FixedDraw g Λ) :
    localElastic g (.fixed Λ) (.quadratic K) (field g Λ p) = elasticForm g Λ K (array p) / 2 := by
  rw [elasticForm_eq,← fixed_energy _ _ (outside _)]
  unfold localElastic
  apply sum_congr rfl
  intro e he
  have h : arrayField (array p) e = field g Λ p e := array_on p _ _ ((bond_mem _).mp he).1
  rw [h]
  congr 1
  refine sum_congr rfl fun z _ => sum_congr rfl fun i hi => ?_
  simp only [array_on p _ _ hi]

theorem density_factor (hw : coreOK g w₀ w) (hr : r ≤ w₀) (ht : 0 < t) (hl : t ≤ w₀/2)
    (K : Kernel) (β : ℝ) (p : FixedDraw g Λ) :
    density g (.fixed Λ) (.quadratic K) w β 0 0 0 p =
      density g (.fixed Λ) (referenceLaw g) (reduced g w r t) (β*t) 0 0 0 p *
      exp (-β * remainder g Λ K r t (array p) / 2) := by
  change boltzmann g (.fixed Λ) (.quadratic K) w β 0 0 (installed g Λ p) =
    boltzmann g (.fixed Λ) (referenceLaw g) (reduced g w r t) (β*t) 0 0
      (installed g Λ p) * _
  simp only [boltzmann,fixed_distortion,zero_mul,add_zero,show (0:ℝ)^2 = 0 by norm_num,
    zero_div,reduced_cost_top]
  split
  · rw [zero_mul]
  next hf =>
    have he := reduced_cost hw hr ht hl hf
    rw [← exp_add,show raw g (installed g Λ p) = field g Λ p from rfl,
      elastic_array,spring_array]
    simp only [remainder,sub_apply,add_apply,smul_apply,smul_eq_mul,curl_array]
    congr 1
    linarith only [congrArg (fun x => β*x) he]

theorem transfer {N : ℕ} {u : Fin N → ℝ} {M : ℝ} (p : Fin N → FixedDraw g Λ)
    (hk : stable g K) (hc : SymbolBound g K C) (hw : coreOK g w₀ w) (hb : 0 < β)
    (hr : r ≤ w₀) (ht : 0 < t) (hl : t ≤ w₀/2) (hs : t*C ≤ r) (he : t*C ≤ 1/2)
    (h : Joint.Compare (fun i j =>
      density g (.fixed Λ) (referenceLaw g) (reduced g w r t) (β*t) 0 0 0 (p i-p j)) u M) :
    Joint.Compare (fun i j => density g (.fixed Λ) (.quadratic K) w β 0 0 0 (p i-p j)) u M := by
  have h' := h.quadratic hb (remainder g Λ K r t) (fun X =>
    (div_nonneg (elasticForm_nn hk X) (by norm_num)).trans
      (remainder_lower hk hc ht.le hs he X)) (fun i => array (p i))
  simp_rw [density_factor hw hr ht hl,array_sub]
  exact h'

end Orientation.Ext.Range
