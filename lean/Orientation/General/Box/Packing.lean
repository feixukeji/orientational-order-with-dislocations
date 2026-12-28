import Orientation.General.Box.Scales

/-! The packing constant on the torus is the planar one: lift each mark
to a closest copy of a covering ball. Distinct lifted marks are at least
as far apart as their projections. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint
variable (G : Grid)

def spacedAt (r : ℕ) (P : Finset Face) := ∀ f ∈ P, ∀ g ∈ P, f ≠ g → r < G.apart f g
private lemma net_exists (S : Finset Face) (j : ℕ) :
    ∃ P : Finset Face, P ⊆ S ∧ G.spacedAt (2^j) P ∧
      ∀ Q : Finset Face, Q ⊆ S → G.spacedAt (2^j) Q → Q.card ≤ P.card := by
  let D := S.powerset.filter (G.spacedAt (2^j))
  have h : D.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ hf => (notMem_empty _ hf).elim⟩⟩
  obtain ⟨P,hp,hm⟩ := exists_max_image D Finset.card h
  obtain ⟨hs,hf⟩ := mem_filter.mp hp
  exact ⟨P,mem_powerset.mp hs,hf,fun Q hq hh => hm Q (mem_filter.mpr ⟨mem_powerset.mpr hq,hh⟩)⟩

def netAt (S : Finset Face) (j : ℕ) := (G.net_exists S j).choose
def num (S : Finset Face) (j : ℕ) := (G.netAt S j).card
def fees (S : Finset Face) (n : ℕ) := ∑ j ∈ range n, G.num S j
lemma subset_net (S j) : G.netAt S j ⊆ S := (G.net_exists S j).choose_spec.1
lemma spaced_net (S j) : G.spacedAt (2^j) (G.netAt S j) :=
  (G.net_exists S j).choose_spec.2.1
lemma le_num {j : ℕ} {S P : Finset Face} (hs : P ⊆ S) (hp : G.spacedAt (2^j) P) :
    P.card ≤ G.num S j := (G.net_exists S j).choose_spec.2.2 P hs hp
lemma num_le (S j) : G.num S j ≤ S.card := card_le_card (G.subset_net _ _)
lemma num_anti (S : Finset Face) {j i : ℕ} (h : i ≤ j) : G.num S j ≤ G.num S i :=
  G.le_num (G.subset_net S j) fun f hf g hg hn =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (G.spaced_net S j f hf g hg hn)
lemma covers {S : Finset Face} {f : Face} (hf : f ∈ S) (j : ℕ) :
    ∃ g ∈ G.netAt S j, G.apart f g ≤ 2^j := by
  by_contra! h
  have hn : f ∉ G.netAt S j := fun hh => by simpa using h f hh
  have hh : G.spacedAt (2^j) (insert f (G.netAt S j)) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with h₁|h₁ <;> rcases mem_insert.mp hy with h₂|h₂
    · exact (hxy (h₁.trans h₂.symm)).elim
    · rw [h₁]; exact h y h₂
    · rw [h₂,G.apart_comm]; exact h x h₁
    · exact G.spaced_net S j x h₁ y h₂ hxy
  have hc := G.le_num (insert_subset hf (G.subset_net S j)) hh
  rw [card_insert_of_notMem hn,num] at hc
  omega

lemma fees_ge {S : Finset Face} (hn : S.Nonempty) (n : ℕ) : n ≤ G.fees S n := by
  obtain ⟨f,hf⟩ := hn
  have h (j : ℕ) : 1 ≤ G.num S j := by
    obtain ⟨g,hg,_⟩ := G.covers hf j
    exact card_pos.mpr ⟨g,hg⟩
  simpa [fees] using (sum_le_sum (s := range n) (f := fun _ => 1) (g := G.num S)
    fun i _ => h i)

lemma pack {ι : Type} (B : Finset ι) (p : ι → Face) (P : Finset Face) (r R : ℕ)
    (hs : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (p i).2 = (p j).2 → r < G.apart (p i) (p j))
    (hc : ∀ i ∈ B, ∃ g ∈ P, G.apart (p i) g ≤ R) :
    B.card * (r+1)^2 ≤ P.card * ((4*(R+r)+1)^2 * 2) := by
  have hh (i) (hi : i ∈ B) : ∃ z, ∃ g ∈ P, sep (G.lift (p i) z) g ≤ R := by
    obtain ⟨g,hg,he⟩ := hc i hi
    obtain ⟨z,hz⟩ := G.realize g (p i)
    exact ⟨z,g,hg,by rw [sep_comm]; exact hz.trans ((G.apart_comm _ _).le.trans he)⟩
  choose! z hz using hh
  exact tile_count B (fun i => G.lift (p i) (z i)) P r R
    (fun i hi j hj hne he => (hs i hi j hj hne he).trans_le (G.apart_lifts _ _ _ _)) hz

variable {G} {k j : ℕ} {B : Finset Block}

theorem near_count (hp : packing B) (S : Finset Face) (ha : ∀ b ∈ B, b.S ⊆ G.F)
    (hs : G.sparseAt k j B) (hl : ∀ b ∈ B, G.active k j b) (hn : ∀ b ∈ B, G.close j b.S S) :
    B.card ≤ 1352 * G.num S j := by
  have hh (b : Block) (hb : b ∈ B) : ∃ f ∈ b.S, ∃ g ∈ G.netAt S j, G.apart f g ≤ 2*2^j := by
    obtain ⟨f,hf,x,hx,he⟩ := hn b hb
    obtain ⟨g,hg,hd⟩ := G.covers hx j
    exact ⟨f,hf,g,hg,(G.apart_tri f x g).trans (by omega)⟩
  choose! p h₁ h₂ using hh
  let r := (2^j:ℕ)/2
  have hd (b : Block) (hb : b ∈ B) (c : Block) (hc : c ∈ B) (hne : b ≠ c)
      (heq : (p b).2 = (p c).2) : r < G.apart (p b) (p c) := by
    cases j with
    | zero =>
      exact G.apart_pos (ha b hb (h₁ b hb)) (ha c hc (h₁ c hc))
        (fun he => disjoint_left.mp (hp hb hc hne) (h₁ b hb) (he.symm ▸ h₁ c hc)) heq
    | succ j =>
      by_contra! ht
      apply hs b hb c hc hne j (by omega) ((hl b hb).earlier (by omega)) ((hl c hc).earlier (by omega))
      exact ⟨p b,h₁ b hb,p c,h₁ c hc,by simpa [r,pow_succ] using ht⟩
  have h := G.pack B p (G.netAt S j) r (2*2^j) hd h₂
  have hb : 4*(2*2^j+r)+1 ≤ 26*(r+1) := by unfold r; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r+1)^2 by positivity)
  apply h.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hb 2))).trans_eq
  unfold num
  ring

end Orientation.Ext.Grid
