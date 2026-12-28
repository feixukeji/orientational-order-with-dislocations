import Orientation.Periodic.Response.Phase
import Orientation.Periodic.Response.PositionUpper

/-! Periodic affine response and upper bound for the position character. -/
noncomputable section
open Real
namespace Orientation.Ext.Periodic

variable {g : Geometry} {ν : Dir → ℝ}

lemma response_enlarge {w : Core} {β C A ε η : ℝ} {n : ℕ}
    (h : Response g (.periodic n) (springs g ν) w β C ε) (hb : 0 ≤ β)
    (he : C * ε ≤ A * η) : Response g (.periodic n) (springs g ν) w β A η := by
  intro F
  obtain ⟨hd,hp,hu⟩ := h F
  refine ⟨hd,hp,hu.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hb (sym_nonneg F))]

/-- Absorb the large-winding tail into the low-temperature rate without
introducing any size or core dependence into the constants. -/
theorem response_low_temperature (hν : springOK g ν) {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {n : ℕ}, 4 ≤ n → ∀ {w₀ : ℝ} {w : Core}, coreOK g w₀ w →
      ∀ {β : ℝ}, 1 ≤ β → CosineBound g n ν w β (A * exp (-a * min 1 w₀ * β)) →
      Response g (.periodic n) (springs g ν) w β C (exp (-c * min 1 w₀ * β)) := by
  obtain ⟨B,b,hB,hb,H⟩ := response_of_cosine hν
  refine ⟨B*(A+1),min a b,by positivity,lt_min ha hb,?_⟩
  intro n hn w₀ w hw β hβ hc
  have hl := lt_min zero_lt_one hw.1
  have hp : 0 ≤ β := by linarith
  apply response_enlarge (H hn hw hβ (by positivity) hc) hp
  let l := min 1 w₀
  have h₁ : exp (-a*l*β) ≤ exp (-(min a b)*l*β) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hl.le) hp)
  have h₂ : exp (-b*β) ≤ exp (-(min a b)*l*β) := by
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hp
    rw [neg_mul,neg_le_neg_iff]
    exact (mul_le_of_le_one_right (lt_min ha hb).le (min_le_left _ _)).trans (min_le_right _ _)
  rw [mul_assoc B,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hA.le) h₂) hB.le

end Orientation.Ext.Periodic
