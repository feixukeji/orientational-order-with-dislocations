import Orientation.General.Box.Obstacles

/-! Nonzero annuli stay disjoint after projection from the covering plane. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

def base (e : Edge) : Face := (e.1,true)
def edge (G : Grid) (e : Edge) : Edge := (reduce G.dom e.1,e.2)

structure Shape (G : Grid) (B : Finset Block) (k : ℕ) (b : Block) (t : ℕ) (p : Face)
    (l : Slope) (w : Jet) : Prop extends G.Event B k b t p where
  shape : testShape ∅ b t p l w
  patch : patched (G.patches B b t p) w

namespace Shape
variable {G : Grid} {B : Finset Block} {k t u : ℕ} {p q : Face} {b c : Block}
  {v w : Jet} {l m : Slope} {e f : Edge}
  (H : G.Shape B k b t p l w) (I : G.Shape B k c u q m v)

include H in
lemma band (he : e ∈ ringEdges p t w) :
    4*innerR t ≤ sep p (base e) ∧ sep p (base e) ≤ 20*innerR t := by
  have h := H.shape.ring (mem_filter.mp he).2
  rw [sep_comm]
  have hh : (sep (base e) p : ℝ) = dist e.1 p.1 := sep_dist _ _
  rw [← hh] at h
  exact_mod_cast h

include H in
lemma band_down (he : e ∈ ringEdges p t w) :
    4*innerR t ≤ G.apart p (G.down (base e)) ∧
    G.apart p (G.down (base e)) ≤ 20*innerR t := by
  have hd := H.band he
  rwa [← around_eq,around_short H.clear H.toEvent.center_mem (hd.2.trans (by omega))]

include H in
lemma injective : Set.InjOn G.edge ↑(ringEdges p t w) := by
  intro e he f hf hh
  have hf₁ := congrArg Prod.fst hh
  have hf₂ := congrArg Prod.snd hh
  have h : G.down (base e) = G.down (base f) := Prod.ext hf₁ rfl
  have he' := (H.band he).2
  have hf' := (H.band hf).2
  have ha := congrArg Prod.fst (short_unique H.clear (by omega) (by omega) h)
  exact Prod.ext ha hf₂

include H in
lemma avoids (hc : c ∈ G.obstaclesAt B b t p) (hq : q ∈ c.S)
    (he : e ∈ ringEdges p t w)
    (hd : G.apart (G.down (base e)) q ≤ 2^G.order c) : False := by
  have ha := H.toEvent.cluster_close hc hq
  have hb := (H.band_down he).2
  have ht := near_pair H.clear (f := G.down (base e)) (q := q) (by omega) (by omega)
  have hh := (H.band he).2
  rw [around_short H.clear H.toEvent.center_mem (by omega)] at ht
  let d := G.lifted p c
  have hdm : d ∈ G.patches B b t p := mem_image_of_mem _ hc
  have hds := H.toEvent.patch_sound _ hdm
  have hq' : G.around p q ∈ d.S := mem_image_of_mem _ hq
  have h₁ := hds.diameter hq'
  have h₂ : dist e.1 (G.around p q).1 ≤ (2:ℝ)^G.order c := by
    have ha' : sep (base e) (G.around p q) ≤ 2^G.order c := ht.le.trans hd
    have hb' : (sep (base e) (G.around p q) : ℝ) ≤ (2:ℝ)^G.order c := by exact_mod_cast ha'
    rw [sep_dist] at hb'
    exact hb'
  have hsize : Joint.size d = 8*(2:ℝ)^G.order c := by
    rw [size_eq,show level d.S = G.order c from H.toEvent.same_level hc]
  obtain ⟨y,hy,hflat⟩ := H.patch _ hdm
  apply (mem_filter.mp he).2
  apply stress_flat hy
  intro x hx
  apply hflat
  linarith [dist_triangle x e.1 (site d),dist_triangle e.1 (G.around p q).1 (site d),size_ge d]

include H I in
lemma block_eq (he : e ∈ ringEdges p t w) (hf : f ∈ ringEdges q u v)
    (h : G.down (base e) = G.down (base f)) (hl : G.order c ≤ G.order b) : b = c := by
  by_contra hn
  have hh := gap H.wide H.apart H.member I.member hn hl H.select.mem I.select.mem
  have h₁ := (H.band_down he).2
  have h₂ := (I.band_down hf).2
  rw [G.apart_comm,h.symm] at h₂
  have h₃ := small I.select
  have hd : G.apart p q ≤ 22 * innerR t := by
    have := G.apart_tri p (G.down (base e)) q
    omega
  have hc : c ∈ G.obstaclesAt B b t p :=
    mem_filter.mpr ⟨I.member,hn,q,I.select.mem,hd⟩
  exact H.avoids hc I.select.mem he (by omega)

include H in
lemma scale_le (I : G.Shape B k b u q m v) (he : e ∈ ringEdges p t w)
    (hf : f ∈ ringEdges q u v) (h : G.down (base e) = G.down (base f)) : t ≤ u := by
  by_contra! ht
  have h₁ := H.band_down he
  have h₂ := (I.band_down hf).2
  rw [h] at h₁
  have h₃ : 4096 * innerR u ≤ innerR t := by exact_mod_cast scale_gap ht
  have h₄ : 256 * innerR t ≤ outer k t := radii _ _
  have hd : G.apart p q ≤ outer k t := by
    have := G.apart_tri p (G.down (base f)) q
    rw [G.apart_comm q] at h₂
    omega
  have hh := (mem_filter.mp H.select.2).2 _ I.select.mem hd
  have := G.apart_tri p q (G.down (base f))
  have := inner_ge u
  omega

include H I in
theorem unique (he : e ∈ ringEdges p t w) (hf : f ∈ ringEdges q u v)
    (h : G.edge e = G.edge f) : b = c ∧ t = u ∧ p = q := by
  have hf₁ := congrArg Prod.fst h
  have hd : G.down (base e) = G.down (base f) := Prod.ext hf₁ rfl
  have hbc : b = c := by
    rcases le_total (G.order c) (G.order b) with hl|hl
    · exact H.block_eq I he hf hd hl
    · exact (I.block_eq H hf he hd.symm hl).symm
  subst c
  have htu := le_antisymm (H.scale_le I he hf hd) (I.scale_le H hf he hd.symm)
  subst u
  refine ⟨rfl,rfl,?_⟩
  by_contra hn
  have h₁ := far_centers (mem_filter.mp H.select.2).1 (mem_filter.mp I.select.2).1 hn
  have h₂ := (H.band_down he).2
  have h₃ := (I.band_down hf).2
  rw [hd] at h₂
  rw [G.apart_comm q] at h₃
  have h₄ : 256*innerR t ≤ outer k t := radii _ _
  have := G.apart_tri p (G.down (base f)) q
  omega

end Shape
end Orientation.Ext.Grid
