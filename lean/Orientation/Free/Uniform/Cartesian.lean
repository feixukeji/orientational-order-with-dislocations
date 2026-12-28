import Orientation.Free.Uniform.Extend
import Orientation.Free.Uniform.Displacement

/-! The signed areas of the triangles telescope over the zero boundary
of the extended grid. This gives Korn's second inequality. Subtract the
rigid displacement from the line-average estimate to remove its mass term. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Free.Grid

def area (P Q : Col) :=
  (det₂ Q.1 Q.2 - det₂ P.1 P.2) - (det₂ P.2 Q.2 - det₂ P.1 Q.1)

private lemma shear_ne (P Q : Col) :
    (Q.2.1 - Q.1.1 + (Q.2.2 - P.2.2))^2 ≤ 8 * strain P Q := by
  have h : Q.2.1 - Q.1.1 + (Q.2.2 - P.2.2) =
      shear P Q + ((top P Q - bot P Q) + (side Q - side P)) := by
    unfold shear top bot side
    ring
  rw [h,strain]
  linarith only [two_sq (shear P Q) ((top P Q-bot P Q)+(side Q-side P)),
    two_sq (top P Q-bot P Q) (side Q-side P),two_sub (top P Q) (bot P Q),
    two_sub (side Q) (side P),sq_nonneg (shear P Q)]

lemma full_estimate (P Q : Col) : full P Q ≤ 2 * area P Q + 12 * strain P Q := by
  have he : full P Q = 2 * area P Q + (bot P Q - side P)^2 + (top P Q - side Q)^2 +
      shear P Q ^ 2 + (Q.2.1 - Q.1.1 + (Q.2.2 - P.2.2))^2 := by
    simp [full,area,bot,side,top,shear,sq,dot,det₂]
    ring
  have hn := shear_ne P Q
  rw [he]
  unfold strain at *
  linarith only [hn,two_sub (bot P Q) (side P),two_sub (top P Q) (side Q),
    sq_nonneg (bot P Q),sq_nonneg (top P Q),sq_nonneg (side P),sq_nonneg (side Q),
    sq_nonneg (shear P Q)]

variable {n : ℕ}

lemma area_cancel (hn : 2 ≤ n) (u : Map) :
    ∑ i ∈ outer n, ∑ j ∈ outer n,
      area (col (wide n u) i j) (col (wide n u) (i+1) j) = 0 := by
  let v := wide n u
  let f := fun i j => det₂ (v i j) (v i (j+1))
  let h := fun i j => det₂ (v i j) (v (i+1) j)
  have hm : -m n ≤ (n:ℤ)+m n := by have := (limits hn).1; omega
  have hf (j : ℤ) : ∑ i ∈ outer n, (f (i+1) j - f i j) = 0 := by
    rw [outer,telescope (fun i => f i j) hm]
    simp [f,v,(wide_zero hn u j).2.2.1,(wide_zero hn u j).2.2.2,det₂]
  have hh (i : ℤ) : ∑ j ∈ outer n, (h i (j+1) - h i j) = 0 := by
    rw [outer,telescope (h i) hm]
    simp [h,v,(wide_zero hn u i).1,(wide_zero hn u i).2.1,det₂]
  change ∑ i ∈ outer n, ∑ j ∈ outer n,
    ((f (i+1) j - f i j) - (h i (j+1) - h i j)) = 0
  simp_rw [sum_sub_distrib (f := fun j => f (_+1) j - f _ j),hh,sub_zero]
  rw [sum_comm]
  simp only [hf,sum_const_zero]

lemma wide_grad (hn : 2 ≤ n) (u : Map) :
    grad n u ≤ 12 * ∑ i ∈ outer n, ∑ j ∈ outer n, tile (wide n u) i j := by
  let v := wide n u
  let F := fun i j => full (col v i j) (col v (i+1) j)
  have he (i : ℤ) (hi : i ∈ I n) (j : ℤ) (hj : j ∈ I n) :
      full (col u i j) (col u (i+1) j) = F i j := by
    have hi' : i+1 ∈ L n := by simp [I,L] at *; omega
    have hj' : j+1 ∈ L n := by simp [I,L] at *; omega
    simp only [F,v,col,wide_mid _ (in_L hi) (in_L hj),wide_mid _ (in_L hi) hj',
      wide_mid _ hi' (in_L hj),wide_mid _ hi' hj']
  have hs : I n ⊆ outer n := by
    have := (limits hn).1
    intro i hi
    simp [I,outer] at *
    omega
  have hh : grad n u ≤ ∑ i ∈ outer n, ∑ j ∈ outer n, F i j := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sum_nonneg fun _ _ => full_nn _ _))
    refine sum_le_sum fun i hi => ?_
    rw [sum_congr rfl (he i hi)]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => full_nn _ _)
  apply hh.trans
  apply (sum_le_sum (s := outer n) fun i _ => sum_le_sum (s := outer n) fun j _ =>
    full_estimate (col v i j) (col v (i+1) j)).trans
  simp only [sum_add_distrib,← mul_sum,v,area_cancel hn,mul_zero,zero_add,tile,le_refl]

lemma corner_sum (n : ℕ) (u : Map) {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ∑ i ∈ I n, ∑ j ∈ I n, sq (u (i+a) (j+b)) ≤ mass n u := by
  have hs {z : ℤ} (hz : z = 0 ∨ z = 1) : ∀ i ∈ I n, i+z ∈ L n := by
    intro i hi
    simp [I,L] at hi ⊢
    omega
  apply le_trans _ (sum_inj (fun i => i+a) (by intro i j h; simpa using h) (hs ha)
    (fun i => ∑ j ∈ L n, sq (u i j)) (fun _ => sum_nonneg fun _ _ => sq_nonneg' _))
  exact sum_le_sum fun i _ => sum_inj (fun j => j+b) (by intro i j h; simpa using h) (hs hb)
    (fun j => sq (u (i+a) j)) (fun _ => sq_nonneg' _)

lemma size_sum (n : ℕ) (u : Map) :
    ∑ i ∈ I n, ∑ j ∈ I n, (size (col u i j) + size (col u (i+1) j)) ≤ 4 * mass n u := by
  have h₀ := corner_sum n u (a := 0) (b := 0) (Or.inl rfl) (Or.inl rfl)
  have h₁ := corner_sum n u (a := 0) (b := 1) (Or.inl rfl) (Or.inr rfl)
  have h₂ := corner_sum n u (a := 1) (b := 0) (Or.inr rfl) (Or.inl rfl)
  have h₃ := corner_sum n u (a := 1) (b := 1) (Or.inr rfl) (Or.inr rfl)
  simp only [size,col,add_zero,sum_add_distrib] at h₀ h₁ h₂ ⊢
  linarith only [h₀,h₁,h₂,h₃]

lemma grad_mass (n : ℕ) (u : Map) : grad n u ≤ 16 * mass n u := by
  have hb (x y : V) : sq (x-y) ≤ 2 * sq x + 2 * sq y := by
    simp [sq,dot]
    linarith only [two_sub x.1 y.1,two_sub x.2 y.2]
  have he (P Q : Col) : full P Q ≤ 4*(size P + size Q) := by
    unfold full size
    linarith only [hb Q.1 P.1,hb Q.2 P.2,hb P.2 P.1,hb Q.2 Q.1]
  have h := sum_le_sum (s := I n) fun i _ => sum_le_sum (s := I n) fun j _ =>
    he (col u i j) (col u (i+1) j)
  simp only [← mul_sum] at h
  unfold grad
  linarith only [h,size_sum n u]

lemma second_korn (hn : 2 ≤ n) (u : Map) :
    (n:ℝ)^2 * grad n u ≤
      12 * 334849^2 * ((n:ℝ)^2 * energy n u + 4 * mass n u) := by
  have hs : ∑ i ∈ I n, ∑ j ∈ I n, cost n u i j ≤ (n:ℝ)^2 * energy n u + 4 * mass n u := by
    simp only [cost,aug,add_assoc,sum_add_distrib,← mul_sum,energy,tile]
    have h := size_sum n u
    simp only [sum_add_distrib] at h
    exact add_le_add_right h _
  have hh : (n:ℝ)^2 * (∑ i ∈ outer n, ∑ j ∈ outer n, tile (wide n u) i j) ≤
      ∑ i ∈ outer n, ∑ j ∈ outer n, cost n (wide n u) i j := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact (le_add_of_nonneg_right (size_nn _)).trans (le_add_of_nonneg_right (size_nn _))
  linarith only [mul_le_mul_of_nonneg_left (wide_grad hn u) (sq_nonneg (n:ℝ)),
    hh,wide_bound hn u,hs]

def gridConstant : ℝ := 12 * 334849^2 * (1 + 4*14448)
lemma gridConstant_pos : 0 < gridConstant := by unfold gridConstant; positivity

theorem cartesian_korn (hn : 0 < n) (u : Map) :
    ∃ (c : V) (t : ℝ), grad n (adjust u c t) ≤ gridConstant * energy n u := by
  obtain ⟨c,t,hm⟩ := displacement hn u
  refine ⟨c,t,?_⟩
  by_cases h : 2 ≤ n
  · have hh := second_korn h (adjust u c t)
    rw [adjust_energy] at hh
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
    unfold gridConstant
    linarith only [hh,hm]
  · have he : n = 1 := by omega
    subst n
    unfold gridConstant
    push_cast at hm
    linarith only [grad_mass 1 (adjust u c t),hm,energy_nn 1 u]

end Orientation.Ext.Free.Grid
