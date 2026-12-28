import Orientation.General.Box.Separation

/-! Counting and placement of the annuli. The extra sixteen dyadic steps
ensure clearance of the whole stress stencil in a free box. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

def outer (k t : ℕ) := outerR (k+16) t
def ring (G : Grid) (S : Finset Face) (k t : ℕ) (p : Face) :=
  ∀ f ∈ S, G.apart p f ≤ outer k t → G.apart p f ≤ innerR t
def centers (G : Grid) (S : Finset Face) (k t : ℕ) :=
  (G.netAt S (k+18*t+26)).filter (G.ring S k t)
def inner (G : Grid) (S : Finset Face) (t : ℕ) (p : Face) :=
  S.filter (fun f => G.apart p f ≤ innerR t)
def events (G : Grid) (k : ℕ) (b : Block) :=
  (range (G.order b / 12)).sigma (G.centers b.S k)
def countAt (G : Grid) (k : ℕ) (b : Block) := (G.events k b).card

variable {G : Grid} {k t : ℕ} {b : Block} {p q : Face} {S : Finset Face}

lemma far_centers (hx : p ∈ G.netAt S (k+18*t+26)) (hy : q ∈ G.netAt S (k+18*t+26))
    (hn : p ≠ q) : 4 * outer k t < G.apart p q := by
  have h := G.spaced_net S (k+18*t+26) p hx q hy hn
  rw [show k+18*t+26 = k+16+18*t+8+2 by omega,pow_add] at h
  unfold outer outerR
  omega

theorem center_count (G : Grid) (S : Finset Face) (k t : ℕ) :
    2 * G.num S (k+18*t+26) ≤ (G.centers S k t).card + G.num S (12*t) := by
  let P := G.netAt S (k+18*t+26)
  let Q := P.filter fun x => ¬G.ring S k t x
  have hs : Q ⊆ P := filter_subset _ _
  have hr : 256 * innerR t ≤ outer k t := radii _ _
  have hh (x : Face) (hx : x ∈ Q) :
      ∃ y ∈ S, G.apart x y ≤ outer k t ∧ innerR t < G.apart x y := by
    have h := (mem_filter.mp hx).2
    unfold Grid.ring at h
    push Not at h
    exact h
  choose! f hf hd he using hh
  have hx (x : Face) (hp : x ∈ P) (y : Face) (hq : y ∈ Q) :
      innerR t < G.apart x (f y) := by
    by_cases hn : x = y
    · subst x; exact he y hq
    have h := far_centers hp (hs hq) hn
    have h' := G.apart_tri x (f y) y
    rw [G.apart_comm (f y) y] at h'
    have := hd y hq
    omega
  have hy (x : Face) (hp : x ∈ Q) (y : Face) (hq : y ∈ Q) (hn : x ≠ y) :
      innerR t < G.apart (f x) (f y) := by
    have h := far_centers (hs hp) (hs hq) hn
    have h₁ := G.apart_tri x (f x) y
    have h₂ := G.apart_tri (f x) (f y) y
    rw [G.apart_comm (f y) y] at h₂
    have := hd x hp
    have := hd y hq
    omega
  have hin : Set.InjOn f Q := by
    intro x hp y hq heq
    by_contra hn
    have h := hy x hp y hq hn
    simp [heq] at h
  have hdis : Disjoint P (Q.image f) := by
    apply disjoint_left.mpr
    intro x hp hq
    obtain ⟨y,hm,rfl⟩ := mem_image.mp hq
    simpa using hx _ hp y hm
  have hsp : G.spacedAt (2^(12*t)) (P ∪ Q.image f) := by
    intro x h₁ y h₂ hn
    rcases mem_union.mp h₁ with h₁|h₁ <;> rcases mem_union.mp h₂ with h₂|h₂
    · have := far_centers h₁ h₂ hn
      change innerR t < _
      omega
    · obtain ⟨y',hh',rfl⟩ := mem_image.mp h₂
      exact hx _ h₁ _ hh'
    · obtain ⟨x',hh',rfl⟩ := mem_image.mp h₁
      rw [G.apart_comm]
      exact hx _ h₂ _ hh'
    · obtain ⟨x',h₁',rfl⟩ := mem_image.mp h₁
      obtain ⟨y',h₂',rfl⟩ := mem_image.mp h₂
      exact hy _ h₁' _ h₂' (fun h => hn (congrArg f h))
  have hu := G.le_num (union_subset (G.subset_net _ _)
    (image_subset_iff.mpr hf)) hsp
  rw [card_union_of_disjoint hdis,card_image_of_injOn hin] at hu
  have H : (G.centers S k t).card + Q.card = P.card := card_filter_add_card_filter_not _
  change 2 * P.card ≤ _
  omega

def Chosen (G : Grid) (k : ℕ) (b : Block) (t : ℕ) (p : Face) :=
  12*t+12 ≤ G.order b ∧ p ∈ G.centers b.S k t
lemma Chosen.mem (h : G.Chosen k b t p) : p ∈ b.S :=
  G.subset_net _ _ (mem_filter.mp h.2).1
lemma Chosen.clear (h : G.Chosen k b t p) (hi : G.cuts k b) :
    (∑ f ∈ G.inner b.S t p, b.q f) ≠ 0 ∧ 256*innerR t < G.depth p := by
  let E := G.inner b.S t p
  have hn : E.Nonempty := ⟨p,mem_filter.mpr ⟨h.mem,by simp⟩⟩
  have hdist (f) (hf : f ∈ E) : G.apart p f ≤ innerR t := (mem_filter.mp hf).2
  have hu : 12*t+10 < G.scale E b.q := by
    by_contra! hl
    have hne : E ≠ b.S := fun he => by
      rw [he] at hl; have ht := h.1; unfold order at ht; omega
    obtain ⟨x,hx,y,hy,hxy⟩ := hi E hn (filter_subset _ _) hne
    have hb : freeze k (G.scale E b.q) ≤ k+18*t+15 := by unfold freeze; omega
    have hr : 2 * 2^(k+18*t+15) ≤ outer k t := by
      rw [outer,outerR,show k+16+18*t+8 = k+18*t+15+9 by omega,pow_add 2 (k+18*t+15) 9]
      omega
    have h' : G.apart p y ≤ outer k t := by
      have := hxy.trans (Nat.pow_le_pow_right (by decide) hb)
      have hr' : 256 * innerR t ≤ outer k t := radii _ _
      have := hdist x hx
      have := G.apart_tri p x y
      omega
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hy).1,(mem_filter.mp h.2).2 y (mem_sdiff.mp hy).1 h'⟩)
  have hm : 2^(12*t+10) = innerR t * 1024 := by rw [pow_add]; rfl
  have hd (x) (hx : x ∈ E) (y) (hy : y ∈ E) : G.apart x y ≤ 2^(12*t+10) := by
    have hh := G.apart_tri x p y
    rw [G.apart_comm x p] at hh
    have := hdist x hx
    have := hdist y hy
    omega
  constructor
  · exact fun hz => hu.not_ge (scale_le.mpr ⟨hd,Or.inl hz⟩)
  · by_contra! hh
    apply hu.not_ge
    refine scale_le.mpr ⟨hd,Or.inr fun x hx => ?_⟩
    have h' := G.depth_lip x p
    rw [G.apart_comm x p] at h'
    have := hdist x hx
    omega

end Orientation.Ext.Grid
