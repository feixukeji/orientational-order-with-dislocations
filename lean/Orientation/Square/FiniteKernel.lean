import Orientation.Joint.Tests
import Orientation.Joint.Sites

/-! The triangular comparison before integration. A finite family only sees
finitely many charges, so one cutoff works for all entries of its kernel. -/
noncomputable section
open Real Finset Filter
namespace Orientation.Ext.Square
open Joint

private theorem triangular_cutoff :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, ∀ s h H, phaseBudget Λ h H →
    ∀ n N : ℕ, ∀ p : Fin N → Sample Λ,
      accepts p s h β (1/β * extensionCost Λ s + 10800 * exp (-c * min 1 w₀ * β)/2 * H)
        (fun q => ∏ f ∈ faces Λ, onsite w β (alphabet n) (q f)) := by
  obtain ⟨k,hk⟩ := exists_wide
  let A := max (↑(4*k+5000:ℕ):ℝ) localLoss
  have ha : ↑(4*k+5000:ℕ) ≤ A := le_max_left _ _
  have hl : localLoss ≤ A := le_max_right _ _
  have hA : 1 ≤ A := (by exact_mod_cast (show 1 ≤ 4*k+5000 by omega) :
    (1:ℝ) ≤ ↑(4*k+5000:ℕ)).trans ha
  obtain ⟨c,T,h₁,h₂,he⟩ := endpoint A stressConstant hA stressConstant_pos
  refine ⟨c,T,h₁,h₂,?_⟩
  intro w₀ w hw β hb hβ Λ s h H hH n N p
  apply separation hw hb n k
  intro B hp hs hu
  obtain ⟨tests⟩ := simultaneous hk (faces Λ) B hp hs (fun b h' =>
    ⟨(hu b h').1,(hu b h').2.2.1,(hu b h').2.2.2.1⟩)
  have hb' (b : ↥B) := (hu b b.property).1
  choose o ho using fun b : ↥B => (hb' b).1
  have hinj : Function.Injective o := by
    intro b d hh
    by_contra hn
    have hd := hp b.property d.property (fun hv => hn (Subtype.ext hv))
    exact disjoint_left.mp hd (ho b) (hh.symm ▸ ho d)
  rw [gas_eq]
  apply he w₀ β hw.1 hb hβ Λ N p s h H hH ↥B (labels B) _ _ o
    (fun b => level b.val.S) (testsPer k B) (fun b => total k b.val.S)
    hinj (fun b => (hb' b).2.1 (ho b)) (fun b => (hb' b).inside' (ho b))
    (fun b => (hu b b.property).2.2.2.1) _ _ _ _ tests
  · intro i
    have hh : (1:ℝ) ≤ i.val.S.card := by exact_mod_cast card_pos.mpr (hb' i).1
    exact hh.trans (card_weight (hb' i))
  · intro i
    exact Nat.cast_le.mpr (level_total k (hb' i).1)
  · exact fun i => (terminal_bounds (hu i i.property) ha hl).1
  · exact fun i => (terminal_bounds (hu i i.property) ha hl).2

theorem triangular_compare :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, ∀ h H, phaseBudget Λ h H →
    ∀ N : ℕ, ∀ p : Fin N → Sample Λ,
      Compare (fun i j => elasticFactor β (p i-p j) *
        ∏ f ∈ faces Λ, atom w β (Joint.charge (p i-p j) f))
        (fun i => -∑ f ∈ faces Λ, dot (h f) (lat (Joint.charge (p i) f)))
        (5400 * exp (-c * min 1 w₀ * β) * H) := by
  obtain ⟨c,T,hc,hT,ht⟩ := triangular_cutoff
  refine ⟨c,T,hc,hT,?_⟩
  intro w₀ w hw β hb hβ Λ h H hH N p
  have hall : ∀ᶠ n in atTop, ∀ i j, retained Λ (alphabet n) (p i-p j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => retained_eventually _ _
  obtain ⟨n,hn⟩ := hall.exists
  have hq := ht w₀ w hw β hb hβ Λ 0 h H hH n N p
  unfold accepts at hq
  convert hq using 1
  · funext i j
    congr 1
    exact prod_congr rfl fun f hf => (ite_eq_left (hn i j f hf)).symm
  · funext i
    simp [obs_eq]
  · rw [show extensionCost Λ 0 = 0 by simp [extensionCost]]
    ring

theorem append_sites {ι α : Type} [Fintype ι] {k : ι → ι → ℝ} {u : ι → ℝ}
    {r w₀ β : ℝ} {w : Core} (hc : Compare k u r)
    (hw : admissibleCore w₀ w) (hb : 0 < β) (ht : siteThreshold ≤ β*w₀)
    (F : Finset α) (m : ι → α → T) (h : α → V) :
    Compare (fun i j => k i j * ∏ f ∈ F, atom w β (m i f - m j f))
      (fun i => u i - ∑ f ∈ F, dot (h f) (lat (m i f)))
      (r + 3/2 * exp (-(β*w₀)/2) * ∑ f ∈ F, sq (h f)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hc
  | @insert f F hf ih =>
    have hall : ∀ᶠ n in atTop, ∀ i j, m i f - m j f ∈ alphabet n :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => alphabet_exhausts _
    obtain ⟨n,hn⟩ := hall.exists
    have hh := ih.site hw hb ht n (fun i => m i f) (h f)
    convert hh using 1
    · funext i j
      simp only [prod_insert hf,onsite,hn,↓reduceIte]
      ring
    · funext i
      simp only [sum_insert hf,Pi.add_apply]
      ring
    · rw [sum_insert hf]
      ring

end Orientation.Ext.Square
