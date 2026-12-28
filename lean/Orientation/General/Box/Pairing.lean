import Orientation.General.Box.Disjoint

/-! Diagonal pairings for an arbitrary injective integral transformation
of the charge labels. This lets the same tests treat the square springs. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

def evaluate (G : Grid) (M : T →+ T) (p : Face) (w : Jet) : Charges →+ ℝ where
  toFun r := ∑ f ∈ G.F, dot (fieldOf w (G.around p f)) (lat (M (r f)))
  map_zero' := by simp [dot]
  map_add' x y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun f _ => by simp [dot]; ring

variable {G : Grid} {B : Finset Block} {k t : ℕ} {p f : Face} {b c : Block}
  {w : Jet} {l : Slope}

lemma eval_eq (h : sound G.F b) (M : T →+ T) (p : Face) (w : Jet) :
    G.evaluate M p w b.q =
      ∑ f ∈ b.S, dot (fieldOf w (G.around p f)) (lat (M (b.q f))) :=
  (sum_subset h.2.1 (fun f _ hf => by simp [h.2.2.1 f hf,dot])).symm

lemma const_eval (S : Finset Face) (v : V) (M : T →+ T) (r : Charges) :
    ∑ f ∈ S, dot v (lat (M (r f))) = dot v (lat (M (∑ f ∈ S, r f))) := by
  rw [map_sum M]
  exact sum_work v S (fun f => M (r f))

namespace Shape
variable (H : G.Shape B k b t p l w)
include H

lemma near (hd : G.apart p f ≤ innerR t) : fieldOf w (G.around p f) = onSlope l := by
  apply H.shape.near_field
  rw [dist_comm,← sep_dist,around_eq]
  exact_mod_cast hd

lemma far (hd : 22*innerR t ≤ G.apart p f) : fieldOf w (G.around p f) = 0 := by
  apply H.shape.far_field
  rw [dist_comm,← sep_dist,around_eq]
  exact_mod_cast hd

lemma own (M : T →+ T) : G.evaluate M p w b.q =
    dot (onSlope l) (lat (M (∑ f ∈ G.inner b.S t p, b.q f))) := by
  rw [eval_eq (H.ok _ H.member),← const_eval]
  apply Eq.trans (sum_subset (f := fun f => dot (fieldOf w (G.around p f)) (lat (M (b.q f))))
    (show G.inner b.S t p ⊆ b.S from filter_subset _ _) ?_).symm
  · apply sum_congr rfl
    intro f hf
    rw [H.near (mem_filter.mp hf).2]
  intro f hf hn
  have hh : outer k t < G.apart p f := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨hf,(mem_filter.mp H.select.2).2 f hf he⟩)
  have hr : 256*innerR t ≤ outer k t := radii _ _
  simp [H.far (f := f) (by omega),dot]

lemma other (M : T →+ T) (hc : c ∈ B) (hne : b ≠ c) : G.evaluate M p w c.q = 0 := by
  rw [eval_eq (H.ok c hc)]
  by_cases h : c ∈ G.obstaclesAt B b t p
  · let d := G.lifted p c
    have hm : d ∈ G.patches B b t p := mem_image_of_mem _ h
    obtain ⟨v,hv,h'⟩ := H.patch _ hm
    have hr := H.toEvent.patch_sound _ hm
    have he (f : Face) (hf : f ∈ c.S) : fieldOf w (G.around p f) = onSlope (v 0).2 := by
      apply field_flat hv
      intro x hh
      apply h'
      have hd := hr.diameter (f := G.around p f) (mem_image_of_mem _ hf)
      linarith [hd,size_ge d,dist_triangle x (G.around p f).1 (site d)]
    rw [sum_congr rfl (g := fun f => dot (onSlope (v 0).2) (lat (M (c.q f))))
      (by intro f hf; rw [he f hf]),const_eval,H.toEvent.balanced h]
    simp [dot]
  · apply sum_eq_zero
    intro f hf
    have hu : 22*innerR t ≤ G.apart p f :=
      le_of_not_ge fun h' => h (mem_filter.mpr ⟨hc,hne,f,hf,h'⟩)
    simp [H.far hu,dot]

end Shape

abbrev Index (G : Grid) (k : ℕ) (B : Finset Block) := Σ b : ↥B, ↥(G.events k b.val)
def stage (i : G.Index k B) := i.2.val.1
def mark (i : G.Index k B) := i.2.val.2

lemma event (i : G.Index k B) : G.Chosen k i.1.val (stage i) (mark i) := by
  obtain ⟨ht,hp⟩ := mem_sigma.mp i.2.property
  have hh : stage i < G.order i.1.val / 12 := mem_range.mp ht
  exact ⟨by omega,hp⟩

lemma event_inj {i j : G.Index k B} (hb : i.1.val = j.1.val)
    (ht : stage i = stage j) (hp : mark i = mark j) : i = j := by
  obtain ⟨b,n⟩ := i
  obtain ⟨c,m⟩ := j
  have hbc : b = c := Subtype.ext hb
  subst c
  have he : n.val = m.val := by
    have h₁ : n.val.1 = m.val.1 := ht
    have h₂ : n.val.2 = m.val.2 := hp
    exact Sigma.ext h₁ (heq_of_eq h₂)
  rw [show n = m from Subtype.ext he]

theorem simultaneous (M : T →+ T) (hM : Function.Injective M) (hk : wide k)
    (hs : G.apartAt k B) (hb : ∀ b ∈ B, sound G.F b ∧ G.cuts k b) :
    ∃ (l : G.Index k B → Slope) (w : G.Index k B → Jet),
      (∀ i, G.Shape B k i.1.val (stage i) (mark i) (l i) (w i)) ∧
      (∀ i, ∑ e ∈ ringEdges (mark i) (stage i) (w i), stressOf (w i) e ^ 2 ≤ stressConstant) ∧
      ∀ i, 1 ≤ G.evaluate M (mark i) (w i) i.1.val.q := by
  have hh (i : G.Index k B) := (event i).clear (hb _ i.1.property).2
  have hr (i : G.Index k B) : G.Event B k i.1.val (stage i) (mark i) :=
    ⟨hk,hs,fun _ h => (hb _ h).1,i.1.property,event i,(hh i).2⟩
  have hq (i : G.Index k B) :
      M (∑ f ∈ G.inner i.1.val.S (stage i) (mark i), i.1.val.q f) ≠ 0 :=
    fun hz => (hh i).1 (hM (hz.trans (map_zero M).symm))
  choose l hl ha using fun i => align (hq i)
  choose w hw hpatch hcost using fun i => (hr i).make (l i) (hl i)
  have H (i) : G.Shape B k i.1.val (stage i) (mark i) (l i) (w i) :=
    ⟨hr i,hw i,hpatch i⟩
  exact ⟨l,w,H,hcost,fun i => (ha i).trans_eq ((H i).own M).symm⟩

end Orientation.Ext.Grid
