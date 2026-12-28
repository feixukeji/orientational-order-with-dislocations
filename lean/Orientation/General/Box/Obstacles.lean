import Orientation.General.Box.Chart

/-! Each block close enough to obstruct a selected annulus is neutral
and small. Lifting its support preserves the separation needed by the
planar affine replacement theorem. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

def obstaclesAt (G : Grid) (B : Finset Block) (b : Block) (t : ℕ) (p : Face) :=
  B.filter fun c => b ≠ c ∧ ∃ f ∈ c.S, G.apart p f ≤ 22*innerR t
def lifted (G : Grid) (p : Face) (c : Block) : Block :=
  let S := c.S.image (G.around p)
  ⟨S,fun f => if f ∈ S then a else 0,0,0⟩
def patches (G : Grid) (B : Finset Block) (b : Block) (t : ℕ) (p : Face) :=
  (G.obstaclesAt B b t p).image (G.lifted p)

variable {G : Grid} {B : Finset Block} {k t : ℕ} {p f : Face} {b c : Block}

structure Event (G : Grid) (B : Finset Block) (k : ℕ) (b : Block) (t : ℕ) (p : Face) : Prop where
  wide : Joint.wide k
  apart : G.apartAt k B
  ok : ∀ d ∈ B, sound G.F d
  member : b ∈ B
  select : G.Chosen k b t p
  clear : 256*innerR t < G.depth p

namespace Event
variable (H : G.Event B k b t p)
include H

lemma center_mem : p ∈ G.F := (H.ok _ H.member).2.1 H.select.mem

lemma smaller (h : c ∈ G.obstaclesAt B b t p) :
    G.order c ≤ G.order b ∧ 80000 * 2^(G.order c) < 22*innerR t ∧
      2^(G.last k c) < 22*innerR t := by
  obtain ⟨hc,hn,q,hq,hd⟩ := mem_filter.mp h
  have hl : G.order c ≤ G.order b := by
    by_contra! hu
    have hh := gap H.wide H.apart hc H.member hn.symm hu.le hq H.select.mem
    rw [G.apart_comm q p] at hh
    have := small H.select
    have := inner_ge t
    omega
  have hh := H.apart _ H.member _ hc hn
  rw [min_eq_right (show G.last k c ≤ G.last k b from freeze_mono _ hl)] at hh
  exact ⟨hl,(gap H.wide H.apart H.member hc hn hl H.select.mem hq).trans_le hd,
    (lt_of_not_ge fun he => hh ⟨p,H.select.mem,q,hq,he⟩).trans_le hd⟩

lemma cluster_close (h : c ∈ G.obstaclesAt B b t p) (hf : f ∈ c.S) :
    G.apart p f ≤ 23*innerR t := by
  have ht := (H.smaller h).2.1
  obtain ⟨_,_,q,hq,hd⟩ := mem_filter.mp h
  have hu : G.apart q f ≤ 2^G.order c := (G.spec c.S c.q).1 q hq f hf
  have := G.apart_tri p q f
  omega

lemma balanced (h : c ∈ G.obstaclesAt B b t p) : ∑ x ∈ c.S, c.q x = 0 := by
  by_contra hn
  have ht := (H.smaller h).2.1
  obtain ⟨_,_,q,hq,hd⟩ := mem_filter.mp h
  have hh : G.depth q ≤ 2^G.order c := ((G.spec c.S c.q).2.resolve_left hn) q hq
  have := G.depth_lip p q
  have := H.clear
  omega

lemma same_level (h : c ∈ G.obstaclesAt B b t p) :
    level (G.lifted p c).S = G.order c := by
  have he (x) (hx : x ∈ c.S) (y) (hy : y ∈ c.S) :
      sep (G.around p x) (G.around p y) = G.apart x y :=
    near_pair H.clear ((H.cluster_close h hx).trans (by omega))
      ((H.cluster_close h hy).trans (by omega))
  apply le_antisymm
  · apply level_le.mpr
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [he _ hu _ hv]
    exact (G.spec _ _).1 _ hu _ hv
  · refine scale_le.mpr ⟨fun x hx y hy => ?_,Or.inl (H.balanced h)⟩
    rw [← he _ hx _ hy]
    exact fits_level _ _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

lemma patch_separated : separated k (G.patches B b t p) := by
  intro x hx y hy hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have hh := H.apart u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    (fun he => hne (congrArg _ he))
  unfold stop
  rw [H.same_level hu,H.same_level hv]
  rintro ⟨f,hf,q,hq,hd⟩
  obtain ⟨f,hf',rfl⟩ := mem_image.mp hf
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hq
  exact hh ⟨f,hf',q,hq',(G.around_pair _ _ _ _).trans hd⟩

lemma patch_sound (d) (hd : d ∈ G.patches B b t p) :
    sound (G.F.image (G.around p)) d := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  have hh := H.ok _ (mem_filter.mp hu).1
  exact ⟨hh.1.image _,image_subset_image hh.2.1,
    fun x hx => by
      change x ∉ u.S.image (G.around p) at hx
      simp only [lifted,hx,↓reduceIte],
    fun x hx => by
      change x ∈ u.S.image (G.around p) at hx
      simp only [lifted,hx,↓reduceIte]; simp [a]⟩

lemma patch_bounds (d) (hd : d ∈ G.patches B b t p) :
    dist (site d) p.1 ≤ 24*innerR t ∧ (2:ℝ)^stop k d.S ≤ 24*innerR t ∧
    100*Joint.size d ≤ innerR t := by
  have hm := (H.patch_sound _ hd).root_mem
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  obtain ⟨x,hx,he⟩ := mem_image.mp hm
  have h₁ : sep p (root (G.lifted p u)) ≤ 23*innerR t := by
    rw [← he,around_eq]
    exact H.cluster_close hu hx
  obtain ⟨_,hs,hf⟩ := H.smaller hu
  refine ⟨?_,?_,?_⟩
  · rw [site,dist_comm,← sep_dist]
    exact_mod_cast (show sep p (root (G.lifted p u)) ≤ 24*innerR t by omega)
  · unfold stop
    rw [H.same_level hu]
    exact_mod_cast (show 2^G.last k u ≤ 24*innerR t by omega)
  · rw [size_eq,H.same_level hu]
    exact_mod_cast (show 100*(8*2^G.order u) ≤ innerR t by omega)

theorem make (l : Slope) (hg : ∀ x, |l x| ≤ 2*‖x‖) :
    ∃ w : Jet, testShape ∅ b t p l w ∧ patched (G.patches B b t p) w ∧
      ∑ e ∈ ringEdges p t w, stressOf w e ^ 2 ≤ stressConstant := by
  obtain ⟨w,hw,hi,ho,u,hu,hcost⟩ :=
    build_jet H.wide H.patch_separated H.patch_sound p _ (inner_ge t)
      (G.patches B b t p) Subset.rfl (fun d h => (H.patch_bounds _ h).1)
      (fun d h => (H.patch_bounds _ h).2.1) (fun d h => (H.patch_bounds _ h).2.2) l hg
  refine ⟨w,⟨by simp [obstacles,patched],hi,ho⟩,hw,?_⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 3000))
  rw [mul_sum]
  exact sum_le_sum fun e he => stress_bound (hu e he)

end Event
end Orientation.Ext.Grid
