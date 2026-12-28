import Orientation.General.Scalar

/-! Passing a uniform symbol estimate to the finite zero-extended arrays. -/
noncomputable section
open MeasureTheory Finset
namespace Orientation.Ext.Range

def SymbolBound (g : Geometry) (K : Kernel) (C : ℝ) : Prop :=
  ∀ θ ∈ bz, ∀ U : Dir → Pol,
    (∑ i ∈ dirs g, ‖∑ l, (coord (vector g i) l : ℂ) * U i l‖^2) ≤
      C * (symbolForm g K θ U + ∑ i ∈ triangles g, ∑ l,
        ‖circuit (fun e j => wave θ e.1 * U e.2 j) 0 i l‖^2)

def springSq (g : Geometry) (Λ : Region) (X : Field) :=
  ∑ e ∈ bonds g (.fixed Λ), dot (vector g e.2) (X e) ^ 2
def curlSq (g : Geometry) (Λ : Region) (X : Field) :=
  ∑ x ∈ cells (.fixed Λ), ∑ i ∈ triangles g, sq (circuit X x i)

variable {g : Geometry} {Λ : Region} {X : Field}

lemma sum_springs (hx : ∀ e, e ∉ bonds g (.fixed Λ) → X e = 0) :
    (∑ i ∈ dirs g, ∑ x ∈ tails g Λ, dot (vector g i) (X (x,i))^2) = springSq g Λ X := by
  have hs : bonds g (.fixed Λ) ⊆ tails g Λ ×ˢ dirs g := fun e he =>
    mem_product.mpr ⟨mem_image_of_mem _ he,(bond_mem _).mp he |>.1⟩
  rw [sum_comm,← sum_product (f := fun e => dot (vector g e.2) (X e)^2)]
  exact (sum_subset hs fun e _ h => by simp [hx _ h,dot]).symm

lemma sum_curls (g : Geometry) (Λ : Region) (X : Field) :
    (∑ i ∈ triangles g, ∑ l : Axis, ∑ x ∈ cells (.fixed Λ),
      coord (circuit X x i) l ^ 2) = curlSq g Λ X := by
  unfold curlSq
  rw [sum_comm (s := cells (.fixed Λ))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [Fin.sum_univ_two,coord,sq,dot,pow_two]

theorem stability_of_symbol {K : Kernel} {C : ℝ} (hk : SymbolBound g K C)
    (hx : ∀ e, e ∉ bonds g (.fixed Λ) → X e = 0) :
    springSq g Λ X ≤ C * (2 * localElastic g (.fixed Λ) (.quadratic K) X + curlSq g Λ X) := by
  have hs : Supported (tails g Λ) X := by
    intro x h i
    exact hx _ fun hm => h (mem_image_of_mem Prod.fst hm)
  let f (i : Dir) (θ : V) := ‖scalar (fun x => dot (vector g i) (X (x,i))) θ‖^2
  let d (i : Dir) (l : Axis) (θ : V) := ‖scalar (fun x => coord (circuit X x i) l) θ‖^2
  let q (θ : V) := symbolForm g K θ (ft (tails g Λ) X θ)
  have hf (i) : Integrable (f i) μ ∧ (∫ θ, f i θ ∂μ) =
      area * ∑ x ∈ tails g Λ, dot (vector g i) (X (x,i))^2 :=
    scalar_norm _ (fun x h => by simp [hs x h,dot])
  have hd (i l) : Integrable (d i l) μ ∧ (∫ θ, d i l θ ∂μ) =
      area * ∑ x ∈ cells (.fixed Λ), coord (circuit X x i) l ^ 2 :=
    scalar_norm _ (fun x h => by simp [circuit_outside _ hx _ h,coord])
  have hD i : Integrable (fun θ => ∑ l, d i l θ) μ :=
    integrable_finsetSum _ fun l _ => (hd i l).1
  have hq : Integrable q μ := symbol_int _ _ _ _
  have hh : (∫ θ, ∑ i ∈ dirs g, f i θ ∂μ) ≤
      ∫ θ, C * (q θ + ∑ i ∈ triangles g, ∑ l, d i l θ) ∂μ := by
    apply integral_mono_ae (integrable_finsetSum _ fun i _ => (hf i).1)
      ((hq.add (integrable_finsetSum _ fun i _ => hD i)).const_mul C)
    have hmem : MeasurableSet bz := measurableSet_Ico.prod measurableSet_Ico
    filter_upwards [ae_restrict_mem hmem] with θ hθ
    simp only [f,d,q,Pi.add_apply,scalar_dir hs,scalar_circuit hs]
    exact hk θ hθ _
  rw [integral_finsetSum _ (fun i _ => (hf i).1),integral_const_mul,
    integral_add hq (integrable_finsetSum _ fun i _ => hD i),
    integral_finsetSum _ (fun i _ => hD i)] at hh
  have hdi i := integral_finsetSum univ (fun l _ => (hd i l).1)
  simp_rw [fun i => (hf i).2,hdi,fun i l => (hd i l).2,← mul_sum] at hh
  unfold q at hh
  rw [parseval hs,sum_springs hx,sum_curls] at hh
  rw [fixed_energy K X hx]
  apply le_of_mul_le_mul_left _ area_pos
  linarith only [hh]

end Orientation.Ext.Range
