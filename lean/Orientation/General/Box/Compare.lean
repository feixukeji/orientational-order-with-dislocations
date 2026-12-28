import Orientation.General.Box.Branch

/-! Comparison for the first triangulation, simultaneously on the free
box and the periodic quotient. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

theorem charge_compare :
    ∃ a T : ℝ, 0 < a ∧ 0 < T ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ (G : Grid) (M : Orientation.T →+ Orientation.T), Function.Injective M →
    ∀ (ι : Type) [Fintype ι] (X : ι → Edge → V) (q : ι → Charges),
    (∀ i, G.Realizes M (X i) (q i)) → (∀ i f, f ∉ G.F → q i f = 0) →
    (G.periodic → ∀ i, ∑ f ∈ G.F, q i f = 0) →
    ∀ (h : Face → V) (H : ℝ), G.Budget h H →
      Compare (fun i j => G.elastic X β i j * ∏ f ∈ G.F, atom w β (q i f - q j f))
        (fun i => probe G.F h (q i)) (21600 * exp (-a * min 1 w₀ * β) * H) := by
  obtain ⟨k,hk⟩ := exists_wide
  let A := max (↑(4*k+5000:ℕ):ℝ) localLoss
  have ha : ↑(4*k+5000:ℕ) ≤ A := le_max_left _ _
  have hl : localLoss ≤ A := le_max_right _ _
  have hA : 1 ≤ A := (by exact_mod_cast (show 1 ≤ 4*k+5000 by omega) :
    (1:ℝ) ≤ ↑(4*k+5000:ℕ)).trans ha
  obtain ⟨c,T,hc,hT,hact⟩ := activity A (stressConstant/2) hA
    (half_pos stressConstant_pos)
  refine ⟨c/2,max T (8/c),by positivity,lt_max_of_lt_left hT,?_⟩
  intro w₀ w hw β hb ht G M hM ι _ X q hx hq hn h H hH
  let t := c * (min 1 w₀ * β)
  have ht' : 8 ≤ t := by
    rw [show t = min 1 w₀ * β * c from mul_comm _ _]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
  let P : Family G ι := ⟨q,hq,hn,G.elastic X β,fun i => probe G.F h (q i),
    21600 * exp (-(c/2) * min 1 w₀ * β) * H⟩
  apply separation (P := P) hw hb k
  intro B hp hs hu
  have hw' (i : ↥B) : 1 ≤ weightSq G.F (labels B i) :=
    (show (1:ℝ) ≤ i.val.S.card by exact_mod_cast card_pos.mpr (hu _ i.property).1.1).trans
      (card_weight (hu _ i.property).1)
  let z := G.factorsAt k B β
  have hz (i : ↥B) : |z i| ≤ exp (-t * (weightSq G.F (labels B i) + G.order i.val)) ∧
      |z i| ≤ 1/4 := by
    have hj : (G.order i.val:ℝ) ≤ G.totalFee k i.val :=
      Nat.cast_le.mpr (G.order_fee k (hu _ i.property).1.1)
    obtain ⟨h₁,h₂⟩ := hact w₀ β _ _ _ _ _ hw.1 hb (hw' i)
      (Nat.cast_nonneg (G.countAt k i.val)) le_rfl ((Nat.cast_nonneg _).trans hj)
      (final_bounds (hu _ i.property) ha hl).1 ((le_max_left _ _).trans ht)
      (final_bounds (hu _ i.property) ha hl).2
    have hzi : z i = i.val.K * exp (-β * G.countAt k i.val / (4*(stressConstant/2))) := by
      unfold z factorsAt damp multiplicities weights
      congr 2
      ring
    rw [hzi]
    refine ⟨h₁.trans (exp_le_exp.mpr ?_),h₁.trans h₂⟩
    rw [neg_mul]
    exact mul_le_mul_of_nonpos_left (add_le_add_right hj _) (by linarith : -t ≤ 0)
  obtain ⟨δ,hδ,hd⟩ := phase_cost hu hp hH ht' (fun i => (hz i).1)
  apply (branch hM hx hk hs (fun b h' => ⟨(hu b h').1,(hu b h').2.2.1⟩)
    hb δ (fun i => (hz i).2) hδ).weaken
  change branchCost z δ ≤ 21600 * exp (-(c/2) * min 1 w₀ * β) * H
  rwa [show -(c/2) * min 1 w₀ * β = -t/2 by unfold t; ring]

end Orientation.Ext.Grid
