import Orientation.General.Box.Grid

/-! A nonneutral block must reach the wall before it freezes. On a torus
this means that every nonneutral block survives at least to the diameter. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint
variable (G : Grid)

def fitsAt (S : Finset Face) (q : Charges) (j : ℕ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, G.apart x y ≤ 2^j) ∧
  (∑ x ∈ S, q x = 0 ∨ ∀ x ∈ S, G.depth x ≤ 2^j)

lemma exists_fit (S : Finset Face) (q : Charges) : ∃ j, G.fitsAt S q j := by
  let j := max (level S) G.n
  refine ⟨j,fun x hx y hy => (G.apart_le x y).trans ((fits_level S x hx y hy).trans
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))),Or.inr fun x _ => ?_⟩
  exact (G.depth_le x).trans ((le_max_right _ _).trans (Nat.lt_two_pow_self (n := j)).le)

def scale (S : Finset Face) (q : Charges) := Nat.find (G.exists_fit S q)
def order (b : Block) := G.scale b.S b.q
def freeze (k d : ℕ) := k + d + d/2
def last (k : ℕ) (b : Block) := freeze k (G.order b)
def active (k j : ℕ) (b : Block) := j ≤ G.last k b
def close (j : ℕ) (S T : Finset Face) := ∃ f ∈ S, ∃ g ∈ T, G.apart f g ≤ 2^j
def sparseAt (k j : ℕ) (B : Finset Block) :=
  ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ∀ i, i < j → G.active k i b → G.active k i c →
    ¬G.close i b.S c.S
def apartAt (k : ℕ) (B : Finset Block) :=
  ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ¬G.close (min (G.last k b) (G.last k c)) b.S c.S
def cuts (k : ℕ) (b : Block) :=
  ∀ E : Finset Face, E.Nonempty → E ⊆ b.S → E ≠ b.S →
    G.close (freeze k (G.scale E b.q)) E (b.S \ E)
def connected (j : ℕ) (S : Finset Face) :=
  ∀ E : Finset Face, (∀ f ∈ S, ∀ g ∈ S, G.apart f g ≤ 2^j → (f ∈ E ↔ g ∈ E)) →
    ∀ f ∈ S, ∀ g ∈ S, f ∈ E ↔ g ∈ E

variable {G} {S T U V : Finset Face} {q r : Charges} {b c d : Block} {i j k : ℕ}

lemma freeze_mono (k : ℕ) (h : i ≤ j) : freeze k i ≤ freeze k j := by unfold freeze; omega
lemma freeze_ge (k i : ℕ) : i ≤ freeze k i := by unfold freeze; omega

lemma spec (G : Grid) (S q) : G.fitsAt S q (G.scale S q) := Nat.find_spec (G.exists_fit S q)
lemma scale_le : G.scale S q ≤ j ↔ G.fitsAt S q j := by
  refine ⟨?_,Nat.find_min' _⟩
  intro h
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨fun f hf g hg => ((G.spec S q).1 f hf g hg).trans hu,
    (G.spec S q).2.imp_right fun hh f hf => (hh f hf).trans hu⟩

lemma scale_eq (G : Grid) (he : (∑ f ∈ S, q f) = 0 ↔ (∑ f ∈ S, r f) = 0) :
    G.scale S q = G.scale S r := by
  apply le_antisymm <;> rw [scale_le] <;> unfold fitsAt
  · rw [he]; exact G.spec S r
  · rw [← he]; exact G.spec S q

lemma order_le (h : b.S ⊆ G.F) {m : ℕ} (hm : G.n ≤ 2^m) : G.order b ≤ m :=
  scale_le.mpr ⟨fun _ hx _ hy => (G.apart_diam (h hx) (h hy)).trans hm,
    Or.inr fun x _ => (G.depth_le x).trans hm⟩

lemma close.symm (h : G.close j S T) : G.close j T S := by
  obtain ⟨f,hf,g,hg,hh⟩ := h
  exact ⟨g,hg,f,hf,(G.apart_comm _ _).le.trans hh⟩
lemma close.mono (h : G.close i S T) (hij : i ≤ j) (hs : S ⊆ U) (ht : T ⊆ V) :
    G.close j U V := by
  obtain ⟨f,hf,g,hg,hh⟩ := h
  exact ⟨f,hs hf,g,ht hg,hh.trans (Nat.pow_le_pow_right (by decide) hij)⟩
lemma close_union : G.close j (S ∪ T) U ↔ G.close j S U ∨ G.close j T U := by
  simp only [close,mem_union,or_and_right,exists_or]
lemma close_self (G : Grid) (hn : S.Nonempty) (j : ℕ) : G.close j S S := by
  obtain ⟨f,hf⟩ := hn
  exact ⟨f,hf,f,hf,by simp⟩

lemma active.earlier (h : G.active k j b) (hij : i ≤ j) : G.active k i b := hij.trans h

lemma active_move (h : Outcome b c d) (hb : sound G.F b) (hc : sound G.F c)
    (hl : G.active k j b) (hr : G.active k j c)
    (hs : ∀ i, i < j → ¬G.close i b.S c.S) : G.active k j d := by
  cases h with
  | left => exact hl
  | right => exact hr
  | join ε =>
    apply le_trans _ (freeze_ge _ _)
    by_contra! hh
    obtain ⟨x,hx⟩ := hb.1
    obtain ⟨y,hy⟩ := hc.1
    exact hs _ hh ⟨x,hx,y,hy,(G.spec _ (b.join c ε).q).1 x (mem_union_left _ hx)
      y (mem_union_right _ hy)⟩

lemma connected.mono (h : G.connected i S) (hle : i ≤ j) : G.connected j S :=
  fun E hh => h E fun f hf g hg he => hh f hf g hg
    (he.trans (Nat.pow_le_pow_right (by decide) hle))

lemma connected.union (hs : G.connected j S) (ht : G.connected j T) (hn : G.close j S T) :
    G.connected j (S ∪ T) := by
  obtain ⟨x,hx,y,hy,he⟩ := hn
  intro E h f hf g hg
  have h₁ := hs E fun u hu v hv => h u (mem_union_left _ hu) v (mem_union_left _ hv)
  have h₂ := ht E fun u hu v hv => h u (mem_union_right _ hu) v (mem_union_right _ hv)
  have hp := h x (mem_union_left _ hx) y (mem_union_right _ hy) he
  have hx' (z : Face) (hz : z ∈ S ∪ T) : z ∈ E ↔ x ∈ E := by
    rcases mem_union.mp hz with h'|h'
    · exact h₁ _ h' x hx
    · exact (h₂ _ h' y hy).trans hp.symm
  exact (hx' _ hf).trans (hx' _ hg).symm

lemma connected.cut (h : G.connected j S) (hne : T.Nonempty) (hs : T ⊆ S) (hp : T ≠ S) :
    G.close j T (S \ T) := by
  obtain ⟨x,hx⟩ := hne
  by_contra hn
  have hh : ∀ f ∈ S, ∀ g ∈ S, G.apart f g ≤ 2^j → (f ∈ T ↔ g ∈ T) := by
    intro f hf g hg hfg
    exact ⟨fun he => by_contra fun hg' => hn ⟨f,he,g,mem_sdiff.mpr ⟨hg,hg'⟩,hfg⟩,
      fun he => by_contra fun hf' => hn ⟨g,he,f,mem_sdiff.mpr ⟨hf,hf'⟩,
        (G.apart_comm g f).le.trans hfg⟩⟩
  exact hp (Subset.antisymm hs (fun y hy => (h T hh _ (hs hx) _ hy).mp hx))

end Orientation.Ext.Grid
