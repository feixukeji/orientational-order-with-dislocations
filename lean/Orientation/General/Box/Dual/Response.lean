import Orientation.General.Box.Joint
import Orientation.Periodic.Response.Basic

/-! The periodic response requires just the slip-only part of the modular
comparison. A constant dual stress is divided by the side length; the
resulting cost is exactly independent of the side length. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid

variable {g : Geometry} {ν : Dir → ℝ} {n : ℕ} {w : Core} {β M ε : ℝ}

def scaledStress (n : ℕ) (V₀ : Dir → V) (e : Bond) := (n:ℝ)⁻¹ • V₀ e.2

lemma scaled_work (g : Geometry) (n : ℕ) (V₀ : Dir → V) (X : Field) :
    (∑ e ∈ bonds g (.periodic n), dot (scaledStress n V₀ e) (X e)) =
      Periodic.constantTest g n V₀ X := by
  rw [Periodic.constantTest,mul_sum]
  exact sum_congr rfl fun _ _ => by simp [scaledStress,dot]; ring

lemma scaled_cost (g : Geometry) (hn : 0 < n) (V₀ : Dir → V) :
    (∑ e ∈ bonds g (.periodic n), sq (scaledStress n V₀ e)) = ∑ i ∈ dirs g, sq (V₀ i) := by
  have he (e : Bond) : sq (scaledStress n V₀ e) = ((n:ℝ)⁻¹)^2 * sq (V₀ e.2) := by
    simp [sq,dot,scaledStress]; ring
  rw [bonds,sum_product]
  simp only [he,sum_const,nsmul_eq_mul,Periodic.card_box,Nat.cast_pow,← mul_sum]
  field_simp

lemma closed_on_cover (hn : 0 < n) (m : Bond → T)
    (hc : ∀ x ∈ cells (.periodic n), ∀ i ∈ triangles g,
      circuit (m ∘ rep (.periodic n)) x i = 0) :
    Periodic.Repeats n (m ∘ rep (.periodic n)) ∧
    Periodic.Closed g (m ∘ rep (.periodic n)) := by
  let Y := m ∘ rep (.periodic n)
  have hr : Periodic.Repeats n Y := by
    intro i x z
    change m (Periodic.red n (x+n • z),i) = m (Periodic.red n x,i)
    rw [Periodic.red_shift]
  refine ⟨hr,fun x i hi => ?_⟩
  have ht : Periodic.Torus n (fun y => circuit Y y i) := by
    intro y z
    have he (v : T) (j : Dir) : Y (v+n • z,j) = Y (v,j) := hr j v z
    simp only [circuit,add_right_comm y (n • z),he]
  exact (ht.red_eq x).symm.trans (hc _ (Periodic.red_mem hn _) _ hi)

lemma scaled_closed (hn : 0 < n) {V₀ : Dir → V} (hv : Periodic.DualStress g ν V₀) :
    ClosedTest g (.periodic n) (scaledStress n V₀) := by
  intro m hm
  obtain ⟨hr,hc⟩ := closed_on_cover hn m hm
  obtain ⟨j,hj⟩ := hv.2.2 n hn _ hr hc
  refine ⟨j,?_⟩
  rw [mul_comm (j:ℝ),← hj,scaled_work]
  unfold Periodic.constantTest
  congr 1
  refine sum_congr rfl fun e he => ?_
  have he' : rep (.periodic n) e = e := Prod.ext (Periodic.red_id (mem_product.mp he).1) rfl
  simp only [Function.comp_apply,he']

lemma stress_cosine_eq (hn : 0 < n) {V₀ : Dir → V} (hv : Periodic.DualStress g ν V₀)
    (p : Periodic.Sample g n) :
    cos (modularPhase g (.periodic n) 0 (scaledStress n V₀) (Periodic.fill g n p)) =
      cos (Periodic.stressPhase g n V₀ p) := by
  rw [Periodic.stressPhase_slip hn hv,cos_neg]
  simp only [modularPhase,Pi.zero_apply,zero_mul,sum_const_zero,zero_add]
  exact congrArg cos (scaled_work g n V₀ (fun e => point g ((Periodic.fill g n p).2 e)))

theorem cosine_of_modular (hn : 0 < n) (he : 0 ≤ ε)
    (hm : ModularBound g (.periodic n) (sample g (.periodic n) (springs g ν) w β 0) β M ε) :
    Periodic.CosineBound g n ν w β ε := by
  intro V₀ hv
  have h := hm 0 _ (scaled_closed hn hv)
  simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero,
    zero_add,scaled_cost g hn] at h
  have heq :
      sample g (.periodic n) (springs g ν) w β 0
        (fun s => cos (modularPhase g (.periodic n) 0 (scaledStress n V₀) s)) =
      Periodic.avg g n ν w β (fun p => cos (Periodic.stressPhase g n V₀ p)) := by
    unfold sample Periodic.avg Periodic.ρ
    simp_rw [← stress_cosine_eq hn hv]
  rw [heq] at h
  unfold Periodic.stressCost
  linarith only [he,h,add_one_le_exp (-(ε * ∑ i ∈ dirs g, sq (V₀ i)))]

theorem response_of_modular (hν : springOK g ν) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {n : ℕ}, 4 ≤ n → ∀ {w₀ : ℝ} {w : Core}, coreOK g w₀ w →
      ∀ {β M ε : ℝ}, 1 ≤ β → 0 ≤ ε →
      ModularBound g (.periodic n) (sample g (.periodic n) (springs g ν) w β 0) β M ε →
      Response g (.periodic n) (springs g ν) w β C (ε + exp (-c*β)) := by
  obtain ⟨C,c,hC,hc,h⟩ := Periodic.response_of_cosine hν
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn w₀ w hw β M ε hb he hm
  exact h hn hw hb he (cosine_of_modular (by omega) he hm)

theorem response_modular_rate (hν : springOK g ν) {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {n : ℕ}, 4 ≤ n → ∀ {w₀ : ℝ} {w : Core}, coreOK g w₀ w →
      ∀ {β M : ℝ}, 1 ≤ β →
      ModularBound g (.periodic n) (sample g (.periodic n) (springs g ν) w β 0)
        β M (A * exp (-a * min 1 w₀ * β)) →
      Response g (.periodic n) (springs g ν) w β C (exp (-c * min 1 w₀ * β)) := by
  obtain ⟨C,c,hC,hc,h⟩ := Periodic.response_low_temperature hν hA ha
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn w₀ w hw β M hb hm
  exact h hn hw hb (cosine_of_modular (by omega) (by positivity) hm)

end Orientation.Ext.Grid
