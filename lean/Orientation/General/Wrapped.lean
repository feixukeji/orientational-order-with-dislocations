import Orientation.General.Sublattice

/-! The phase bound with reciprocal shifts from the square lattice.
The stresses act on the transformed first triangulation. -/
noncomputable section
open Real Finset Filter
open scoped Classical
namespace Orientation.Ext.Square
open Joint

private theorem filtered_compare :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, ∀ s h H, phaseBudget Λ (backTest ∘ h) H →
    ∀ N : ℕ, ∀ p : Fin N → FixedDraw Λ,
      accepts (triSample ∘ p) s h β
        (1/β * extensionCost Λ s + 5400 * exp (-c * min 1 w₀ * β) * H)
        (fun q => ∏ f ∈ faces Λ, atom w β (q f)) := by
  obtain ⟨k,hk⟩ := exists_wide
  let A := max (↑(4*k+5000:ℕ):ℝ) localLoss
  have ha : ↑(4*k+5000:ℕ) ≤ A := le_max_left _ _
  have hl : localLoss ≤ A := le_max_right _ _
  have hA : 1 ≤ A := (by exact_mod_cast (show 1 ≤ 4*k+5000 by omega) :
    (1:ℝ) ≤ ↑(4*k+5000:ℕ)).trans ha
  obtain ⟨c,T,hc,hT,hact⟩ := activity A stressConstant hA stressConstant_pos
  refine ⟨c/2,max T (8/c),by positivity,lt_max_of_lt_left hT,?_⟩
  intro w₀ w hw β hb ht Λ s h H hH N p
  let t := c * (min 1 w₀ * β)
  have ht' : 8 ≤ t := by
    rw [show t = min 1 w₀ * β * c from mul_comm _ _]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
  have hall : ∀ᶠ n in atTop, ∀ i j, retained Λ (alphabet n) (triSample (p i)-triSample (p j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => retained_eventually _ _
  obtain ⟨n,hn⟩ := hall.exists
  let P := triSample ∘ p
  have hcut : (fun i j => elasticFactor β (P i-P j) *
      ∏ f ∈ faces Λ, atom w β (Joint.charge (P i-P j) f)) =
      fun i j => elasticFactor β (P i-P j) *
      ∏ f ∈ faces Λ, onsite w β (alphabet n) (Joint.charge (P i-P j) f) := by
    funext i j
    congr 1
    exact prod_congr rfl fun f hf => (ite_eq_left (hn i j f hf)).symm
  unfold accepts
  rw [hcut]
  apply separation hw hb n k
  intro D hp hs hu
  let B := D.filter fun b => onImage b.q
  have sub : B ⊆ D := filter_subset _ _
  have hgas (i j : Fin N) : gas D (Joint.charge (P i-P j)) = gas B (Joint.charge (P i-P j)) := by
    apply gas_filter D hp (fun b h' => (hu b h').1.2.2.1)
    intro f
    exact ⟨first (p i-p j) f,by simp [P,charge_eq,Joint.charge_sub,first_sub,matrix_sub]⟩
  unfold accepts
  simp_rw [hgas]
  have hpack : packing B := fun _ hi _ hj => hp (sub hi) (sub hj)
  have hsep : separated k B := fun _ hi _ hj => hs _ (sub hi) _ (sub hj)
  obtain ⟨tests⟩ := simultaneous hk (faces Λ) B hpack hsep (fun b h' =>
    ⟨(hu b (sub h')).1,(hu b (sub h')).2.2.1,(hu b (sub h')).2.2.2.1⟩)
  have hterm (b : ↥B) := hu b.val (sub b.property)
  have sound' (b : ↥B) := (hterm b).1
  choose o ho using fun b : ↥B => (sound' b).1
  have hinj : Function.Injective o := by
    intro b d hh
    by_contra hn
    have hd := hpack b.property d.property (fun hv => hn (Subtype.ext hv))
    exact disjoint_left.mp hd (ho b) (hh.symm ▸ ho d)
  let J := fun i : ↥B => level i.val.S
  let z := damp (fun i : ↥B => i.val.K) (testsPer k B) β stressConstant
  have hW (i : ↥B) : 1 ≤ weightSq (faces Λ) (labels B i) := by
    have hh : (1:ℝ) ≤ i.val.S.card := by exact_mod_cast card_pos.mpr (sound' i).1
    exact hh.trans (card_weight (sound' i))
  choose u hs' hn' hw' hle hprobe using fun i : ↥B =>
    pull_labels (mem_filter.mp i.property).2 ((sound' i).inside' (ho i))
      (hterm i).2.2.2.1 (hW i) h
  have hz (i : ↥B) : |z i| ≤ exp (-t * (weightSq (faces Λ) (u i) + J i)) ∧ |z i| ≤ 1/4 := by
    have hj : (J i:ℝ) ≤ total k i.val.S := Nat.cast_le.mpr (level_total k (sound' i).1)
    obtain ⟨h₁,h₂⟩ := hact w₀ β _ _ _ _ _ hw.1 hb (hW i)
      (Nat.cast_nonneg (testsPer k B i)) le_rfl ((Nat.cast_nonneg _).trans hj)
      (terminal_bounds (hterm i) ha hl).1 ((le_max_left _ _).trans ht)
      (terminal_bounds (hterm i) ha hl).2
    refine ⟨h₁.trans (exp_le_exp.mpr ?_),h₁.trans h₂⟩
    rw [neg_mul]
    exact mul_le_mul_of_nonpos_left (add_le_add (hle i) hj) (by linarith : -t ≤ 0)
  have hρ (i : ↥B) : labels B i ≠ 0 := by
    intro he
    have hl' := hW i
    norm_num [he,weightSq] at hl'
  obtain ⟨δ,hδ,hd⟩ := phase_cost (J := J) (z := z) hH hinj
    (fun i => (sound' i).2.1 (ho i)) hs' hn' hw' ht' (fun i => (hz i).1)
  rw [gas_eq]
  apply (branch_compare P hb stressConstant_pos tests hρ _ s h δ (fun i => (hz i).2)
    (fun i => by rw [← hprobe i]; exact hδ i)).weaken
  rw [show -(c/2) * min 1 w₀ * β = -t/2 by unfold t; ring]
  rw [div_mul_eq_mul_div,one_mul]
  exact add_le_add_right hd _

theorem wrapped_compare :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧
    ∀ (ν : Dir → ℝ) (d : ℝ), (∀ i, 0 < ν i) → Buffer ν d →
    ∀ w₀ w, coreOK .square w₀ w → ∀ β : ℝ, 0 < β →
    T ≤ min 1 (w₀/18) * (β/d) → siteThreshold ≤ β*(w₀/2) →
    ∀ Λ : Region, ∀ s h H, phaseBudget Λ (backTest ∘ h) H →
    ∀ N : ℕ, ∀ p : Fin N → FixedDraw Λ,
      Compare (fun i j => density .square (.fixed Λ) (.springs ν) w β 0 0 0 (p i-p j))
        (fun i => obs s h (triSample (p i)))
        (1/(β/d) * extensionCost Λ s + 5400 * exp (-c * min 1 (w₀/18) * (β/d)) * H) := by
  obtain ⟨c,T,hc,hT,ht⟩ := filtered_compare
  refine ⟨c,T,hc,hT,?_⟩
  intro ν d hν hd w₀ w hw β hb hβ hsite Λ s h H hH N p
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hc' := ht _ _ (pushCore_ok hd.1 hw) _ (by positivity) hβ Λ s h H hH N p
  unfold accepts at hc'
  have hh := append_sites hc' (core_second hw) hb hsite (panel Λ) (fun i => second (p i)) 0
  have ha := hh.bonds hb (active Λ) (fun e i => rest ν d (p i) e) 0
  convert ha using 1
  · funext i j
    simp only [Function.comp_apply,density_split hν hd hw,triSample_sub,second_sub,rest_sub]
  · funext i
    simp [dot]
  · simp

end Orientation.Ext.Square
