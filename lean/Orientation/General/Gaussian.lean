import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Orientation.Joint.Gaussian

/-! Multiplying a comparison kernel by a possibly singular Gaussian. The
finite-dimensional space is the space of fields on the incident bonds. -/
noncomputable section
open Real Finset
namespace Orientation.Joint

variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] {k : ι → ι → ℝ} {u : ι → ℝ} {r β : ℝ}

theorem Compare.quadratic (hc : Compare k u r) (hb : 0 < β)
    (Q : QuadraticForm ℝ E) (hp : ∀ x, 0 ≤ Q x) (p : ι → E) :
    Compare (fun i j => k i j * exp (-β * Q (p i - p j) / 2)) u r := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨w,⟨f⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  have hw (a) : 0 ≤ w a := by
    have h := hp (f.symm (fun i => if i = a then 1 else 0))
    rw [← f.map_app, f.apply_symm_apply,QuadraticMap.weightedSumSquares_apply] at h
    simpa [mul_ite] using h
  let X := fun a i => √(w a) * f (p i) a
  have he (i j : ι) : Q (p i - p j) = ∑ a, (X a i - X a j)^2 := by
    rw [← f.map_app,QuadraticMap.weightedSumSquares_apply]
    have h : f (p i - p j) = f (p i) - f (p j) := f.toLinearEquiv.map_sub _ _
    rw [h]
    apply sum_congr rfl
    intro a _
    rw [Pi.sub_apply,smul_eq_mul,← pow_two]
    unfold X
    rw [← mul_sub,mul_pow,sq_sqrt (hw a)]
  have H := hc.bonds hb univ X 0
  simpa only [he,Pi.zero_apply,zero_smul,sum_const_zero,add_zero,
    show (0:ℝ)^2 = 0 by norm_num,zero_div] using H

theorem Compare.quadratic_shift (hc : Compare k u r) (hb : 0 < β)
    (Q : QuadraticForm ℝ E) (f : E →ₗ[ℝ] ℝ) {M : ℝ} (hm : 0 < M)
    (hp : ∀ x, f x ^ 2 ≤ M * Q x) (p : ι → E) :
    Compare (fun i j => k i j * exp (-β * Q (p i - p j) / 2))
      (u + fun i => f (p i)) (r + M / (2*β)) := by
  let B := Q - M⁻¹ • QuadraticMap.linMulLin f f
  have he (x) : B x = Q x - M⁻¹ * f x ^ 2 := by
    simp [B,QuadraticMap.linMulLin,pow_two]
  have hb' (x) : 0 ≤ B x := by
    rw [he,sub_nonneg,inv_mul_le_iff₀ hm]
    exact hp x
  have H := (hc.quadratic hb B hb' p).bond (show 0 < β / M by positivity)
    (fun i => f (p i)) 1
  rw [one_smul,one_pow,show 1/(2*(β/M)) = M/(2*β) by field_simp] at H
  convert H using 1
  funext i j
  rw [mul_assoc,← exp_add,he,map_sub f]
  congr 2
  ring

end Orientation.Joint
