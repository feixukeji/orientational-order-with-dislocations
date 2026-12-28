import Orientation.General.Box.Packing

/-! Preservation of the isolated-subset condition and the account for
discarded factors. The scale in `cuts` uses the charge of the subset. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

variable {G : Grid} {k j : ℕ} {b c d : Block} {B : Finset Block}

private lemma cut_side {E S : Finset Face} (hl : G.active k j b) (hi : G.cuts k b)
    (he : E.Nonempty) (hs : E ⊆ b.S) (hj : freeze k (G.scale E b.q) < j)
    (hu : b.S ⊆ S) : G.close (freeze k (G.scale E b.q)) E (S \ E) := by
  by_cases hh : E = b.S
  · subst E
    exact False.elim (hj.not_ge hl)
  exact (hi E he hs hh).mono le_rfl Subset.rfl (sdiff_subset_sdiff hu Subset.rfl)

lemma join_cuts (hb : sound G.F b) (hc : sound G.F c) (hd : Disjoint b.S c.S)
    (hl : G.active k j b) (hr : G.active k j c) (hi : G.cuts k b) (hi' : G.cuts k c)
    (hb' : G.connected j b.S) (hc' : G.connected j c.S) (hn : G.close j b.S c.S)
    (hprev : ∀ i, i < j → ¬G.close i b.S c.S) (ε : Bool) :
    G.cuts k (b.join c ε) := by
  intro E he hs hp
  change E ⊆ b.S ∪ c.S at hs
  change G.close _ E ((b.S ∪ c.S) \ E)
  by_cases ht : j ≤ freeze k (G.scale E (b.join c ε).q)
  · exact ((hb'.union hc' hn).cut he hs hp).mono ht Subset.rfl Subset.rfl
  have hj := lt_of_not_ge ht
  by_cases h₁ : E ⊆ b.S
  · have hz : G.scale E (b.join c ε).q = G.scale E b.q := by
      apply G.scale_eq
      rw [show (∑ f ∈ E, (b.join c ε).q f) = ∑ f ∈ E, b.q f by
        apply sum_congr rfl
        intro f hf
        have h := hc.2.2.1 f (disjoint_left.mp hd (h₁ hf))
        cases ε <;> simp [Block.join,h]]
    rw [hz] at hj ⊢
    exact cut_side hl hi he h₁ hj subset_union_left
  have h₂ : E ⊆ c.S := by
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h₁
    have hx'' := (mem_union.mp (hs hx)).resolve_left hx'
    intro y hy
    apply (mem_union.mp (hs hy)).resolve_left
    intro hy'
    exact hprev _ ((freeze_ge _ _).trans_lt hj) ⟨y,hy',x,hx'',(G.spec E _).1 y hy x hx⟩
  have hz : G.scale E (b.join c ε).q = G.scale E c.q := by
    apply G.scale_eq
    have heq (f : Face) (hf : f ∈ E) := hb.2.2.1 f (disjoint_right.mp hd (h₂ hf))
    cases ε <;> simp [Block.join,sum_add_distrib,sum_eq_zero heq]
  rw [hz] at hj ⊢
  exact cut_side hr hi' he h₂ hj subset_union_right

def chargeFee (G : Grid) (S : Finset Face) (k j : ℕ) (b : Block) :=
  debt S b + if G.active k j b ∧ G.close j b.S S then 1 else 0
def paidAt (G : Grid) (j : ℕ) (B : Finset Block) :=
  ∀ S, ∑ b ∈ B, debt S b ≤ 1352 * G.fees S j
def payingAt (G : Grid) (k j : ℕ) (B : Finset Block) :=
  ∀ S, ∑ b ∈ B, G.chargeFee S k j b ≤ 1352 * G.fees S (j+1)

lemma paidAt.start (h : G.paidAt j B) (hp : packing B) (ha : ∀ b ∈ B, b.S ⊆ G.F)
    (hs : G.sparseAt k j B) : G.payingAt k j B := by
  intro S
  let A := B.filter (fun b => G.active k j b ∧ G.close j b.S S)
  have hsub : A ⊆ B := filter_subset _ _
  have ha' : packing A := fun _ hx _ hy => hp (hsub hx) (hsub hy)
  have hs' : G.sparseAt k j A := fun _ hx _ hy => hs _ (hsub hx) _ (hsub hy)
  have hn := G.near_count ha' S (fun _ hx => ha _ (hsub hx)) hs'
    (fun _ h' => (mem_filter.mp h').2.1) (fun _ h' => (mem_filter.mp h').2.2)
  have he : (∑ b ∈ B, G.chargeFee S k j b) = (∑ b ∈ B, debt S b) + A.card := by
    simp [chargeFee,A,sum_add_distrib]
  rw [he,fees,sum_range_succ,mul_add]
  exact Nat.add_le_add (h S) hn

lemma payingAt.finish (h : G.payingAt k j B) : G.paidAt (j+1) B := by
  intro S
  exact (sum_le_sum (fun _ _ => Nat.le_add_right _ _)).trans (h S)

lemma paidAt.member (h : G.paidAt j B) (hb : b ∈ B) :
    b.fee ≤ 1352 * G.fees b.S j := by
  have hh := single_le_sum (f := debt b.S) (fun _ _ => Nat.zero_le _) hb
  rw [show debt b.S b = b.fee by simp [debt]] at hh
  exact hh.trans (h _)

lemma fee_move (hb : sound G.F b) (hc : sound G.F c) (hl : G.active k j b)
    (hr : G.active k j c) (hn : G.close j b.S c.S) (hd : Outcome b c d) (S : Finset Face) :
    G.chargeFee S k j d ≤ G.chargeFee S k j b + G.chargeFee S k j c := by
  by_cases hs : d.S ⊆ S
  · have hh : G.close j b.S S ∧ G.close j c.S S := by
      have h₁ (h' : b.S ⊆ S) : G.close j b.S S ∧ G.close j c.S S :=
        ⟨(G.close_self hb.1 j).mono le_rfl Subset.rfl h',hn.symm.mono le_rfl Subset.rfl h'⟩
      have h₂ (h' : c.S ⊆ S) : G.close j b.S S ∧ G.close j c.S S :=
        ⟨hn.mono le_rfl Subset.rfl h',(G.close_self hc.1 j).mono le_rfl Subset.rfl h'⟩
      cases hd with
      | left => exact h₁ hs
      | right => exact h₂ hs
      | join ε => exact h₁ (subset_union_left.trans hs)
    have hh' := hd.debt S
    simp only [chargeFee,hl,hr,hh.1,hh.2,and_self,↓reduceIte]
    split <;> omega
  · have he : debt S d = 0 := by simp [debt,hs]
    simp only [chargeFee,he,zero_add]
    split
    next h =>
      rcases close_union.mp (h.2.mono le_rfl hd.subset Subset.rfl) with h'|h'
      · simp only [h',hl,and_self,↓reduceIte]; omega
      · simp only [h',hr,and_self,↓reduceIte]; omega
    · exact Nat.zero_le _

lemma payingAt.move (hp : G.payingAt k j (insert b (insert c B)))
    (hb : sound G.F b) (hc : sound G.F c) (hl : G.active k j b) (hr : G.active k j c)
    (hn : G.close j b.S c.S) (hd : Outcome b c d) (hb' : b ∉ insert c B)
    (hc' : c ∉ B) (hd' : d ∉ B) : G.payingAt k j (insert d B) := by
  intro S
  have hh := hp S
  rw [sum_insert hb',sum_insert hc'] at hh
  rw [sum_insert hd']
  exact (Nat.add_le_add_right (fee_move hb hc hl hr hn hd S) _).trans (by rwa [add_assoc])

end Orientation.Ext.Grid
