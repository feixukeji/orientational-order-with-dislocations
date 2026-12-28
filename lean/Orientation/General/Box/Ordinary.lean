import Orientation.General.Box.Integral
import Orientation.Free.Boundary

/-! Ordinary (unwrapped) phases. Costs on the free box include the dual
bonds crossing its perimeter. On the torus we sum one period. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid
variable (G : Grid)

def zone := if G.periodic then box G.n else box (G.n+1)
def prolong (h : Face → V) (f : Face) :=
  if G.down f ∈ G.F then h (G.down f) else 0

lemma prolong_on (h : Face → V) {f} (hf : f ∈ G.F) : G.prolong h f = h f := by
  simp [prolong,G.down_id hf,hf]

lemma prolong_add (h : Face → V) (x z : T) (j : Bool) :
    G.prolong h (reduce G.dom x+z,j) = G.prolong h (x+z,j) := by
  simp only [prolong,down,G.red_add]
  rfl

lemma prolong_red (h : Face → V) (f : Face) : G.prolong h (G.down f) = G.prolong h f := by
  simpa [down] using G.prolong_add h f.1 0 f.2

lemma prolong_dual (h : Face → V) (e : Edge) :
    dual (G.prolong h) (G.edge e) = dual (G.prolong h) e := by
  have hz (j) : G.prolong h (reduce G.dom e.1,j) = G.prolong h (e.1,j) :=
    G.prolong_red h (e.1,j)
  simp only [dual,edge,sub_eq_add_neg,hz,G.prolong_add]

lemma outside_zone {x : T} (h : Face → V) (hx : x ∉ G.zone) (hw : ¬G.periodic) :
    ∀ i, dual (G.prolong h) (x,i) = 0 := by
  rw [zone,ite_eq_right hw] at hx
  obtain ⟨h₁,h₂,h₃⟩ := Free.outside hx
  intro i
  simp [dual,prolong,down,dom,hw,reduce,F,h₁,h₂,h₃]

lemma price_eq (g : Geometry) (A : Region) (h : Face → V) :
    cost g G.dom A h = ∑ x ∈ G.zone, dualCost g (G.prolong h) x := by
  have he : extend G.dom A h = G.prolong h := by
    funext f
    simp only [extend,prolong,down,F,mem_product,mem_univ,and_true]
    unfold dom
    split <;> rfl
  unfold cost
  rw [he]
  by_cases hw : G.periodic
  · rw [show G.dom = .periodic G.n by simp [dom,hw],zone,ite_eq_left hw]
    rfl
  rw [show G.dom = .free G.n by simp [dom,hw]]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra hn
  apply hx
  rw [zone,ite_eq_right hw] at hn
  obtain ⟨h₁,h₂,h₃⟩ := Free.outside hn
  simp [Free.dual_formula,prolong,down,dom,hw,reduce,F,h₁,h₂,h₃]

lemma dual_nn (g : Geometry) (h : Face → V) (x : T) : 0 ≤ dualCost g h x := by
  unfold dualCost
  split
  · exact sum_nonneg fun _ _ => sq_nonneg' _
  · exact add_nonneg (sq_nonneg' _) (sq_nonneg' _)

lemma cost_nn (g : Geometry) (A : Region) (h : Face → V) : 0 ≤ cost g G.dom A h := by
  rw [G.price_eq]
  exact sum_nonneg fun _ _ => dual_nn _ _ _

lemma ordinary (h : Face → V) {H : ℝ}
    (hh : ∑ x ∈ G.zone, dualCost .tri (G.prolong h) x ≤ H) (t : ℝ) :
    G.Budget (t • G.prolong h) (t^2 * H) := by
  let D := G.zone ×ˢ (univ : Finset (Fin 3))
  let c := fun e => if e ∈ D then t^2 * sq (dual (G.prolong h) e) else 0
  have hn (e) : 0 ≤ c e := by
    unfold c; split
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg' _)
    · exact le_rfl
  refine ⟨fun f => by simp [G.prolong_red],fun f hf => by simp [prolong,hf],0,
    fun _ => Joint.reciprocal_zero,c,hn,?_,?_⟩
  · intro S
    unfold c
    rw [← sum_filter,filter_mem_eq_inter]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S) (s₂ := D))
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg' _)))
    rw [← mul_sum]
    unfold D
    rw [sum_product]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  intro e
  have hd : dual (t • G.prolong h) e = t • dual (G.prolong h) e := by
    simp only [dual,Pi.smul_apply]
    split_ifs <;> simp [smul_sub]
  have hs (v : V) : sq (t • v) = t^2 * sq v := by simp [sq,dot]; ring
  rw [Pi.zero_apply,sub_zero,hd,hs,← G.prolong_dual h e]
  unfold c
  split
  · exact le_rfl
  next he =>
    have hw : ¬G.periodic := fun hw => he (mem_product.mpr
      ⟨by simp only [zone,edge,dom,hw,↓reduceIte]; exact Periodic.red_mem G.pos _,mem_univ _⟩)
    have hm : (G.edge e).1 ∉ G.zone := fun hm => he (mem_product.mpr ⟨hm,mem_univ _⟩)
    rw [show dual (G.prolong h) (G.edge e) = 0 from G.outside_zone h hm hw _,sq_zero,mul_zero]

end Orientation.Ext.Grid
