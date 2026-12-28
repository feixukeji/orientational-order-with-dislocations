import Orientation.General.Box.Move

/-! The primal cluster expansion on a finite family of samples. Only a
periodic array has the constraint on the total charge. -/
noncomputable section
open Real Finset Filter
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

structure Family (G : Grid) (ι : Type) where
  q : ι → Charges
  support : ∀ i f, f ∉ G.F → q i f = 0
  zeroSum : G.periodic → ∀ i, ∑ f ∈ G.F, q i f = 0
  kernel : ι → ι → ℝ
  obs : ι → ℝ
  cost : ℝ

namespace Family
variable {G : Grid} {ι : Type} [Fintype ι] (P : G.Family ι)

def accepts (w : Charges → ℝ) :=
  Compare (fun i j => P.kernel i j * w (P.q i - P.q j)) P.obs P.cost

variable {P} {w v : Charges → ℝ}
lemma accepts.add (h : P.accepts w) (h' : P.accepts v) : P.accepts (w+v) := by
  unfold Family.accepts at *
  simp only [Pi.add_apply,mul_add]
  exact h.add h'

lemma accepts.scale (h : P.accepts w) {a : ℝ} (ha : 0 ≤ a) : P.accepts (a • w) := by
  unfold Family.accepts at *
  convert Compare.scale h ha using 1
  funext i j
  simp [mul_left_comm]

lemma accepts.sum {α : Type} (D : Finset α) (f : α → Charges → ℝ)
    (h : ∀ i ∈ D, P.accepts (f i)) : P.accepts (∑ i ∈ D, f i) := by
  unfold Family.accepts at *
  simp only [Finset.sum_apply,mul_sum]
  exact Compare.sum D _ h

lemma accepts.congr (h : P.accepts w) (he : ∀ i j, w (P.q i-P.q j) = v (P.q i-P.q j)) :
    P.accepts v := by
  unfold Family.accepts at *
  simp_rw [he] at h
  exact h

variable {w₀ β : ℝ} {W : Core} {b c : Block} {B : Finset Block}

lemma expand (hw : admissibleCore w₀ W) (n : ℕ)
    (ha : ∀ B : Finset Block, packing B → (∀ b ∈ B, initial G.F W β b) → P.accepts (gas B))
    (D : Finset Face) (hd : D ⊆ G.F) (B : Finset Block) (hp : packing B)
    (hb : ∀ b ∈ B, initial G.F W β b) (hv : ∀ b ∈ B, Disjoint D b.S) :
    P.accepts (mixed W β n D B) := by
  induction D using Finset.induction_on generalizing B with
  | empty =>
    have he : clear ∅ = id := by funext q f; simp [clear]
    simpa [show mixed W β n ∅ B = gas B by funext q; simp [mixed,he]] using ha B hp hb
  | @insert f D hf ih =>
    have hs : D ⊆ G.F := (subset_insert _ _).trans hd
    have hv' (b : Block) (h' : b ∈ B) : f ∉ b.S :=
      disjoint_left.mp (hv b h') (mem_insert_self _ _)
    have hx (b : Block) (h' : b ∈ B) : Disjoint D b.S :=
      Disjoint.mono_left (subset_insert _ _) (hv b h')
    rw [mixture_step hw β n D B hf hv']
    apply accepts.add ((ih hs B hp hb hx).scale (sub_nonneg.mpr (ticket_sum _)))
    apply accepts.sum
    intro a hh
    apply accepts.scale _ (ticket_pos _).le
    apply ih hs
    · exact packing_insert hp fun b h' => by simpa [Joint.point] using hv' b h'
    · intro b h'
      rcases mem_insert.mp h' with rfl | h'
      · exact ⟨f,hd (mem_insert_self _ _),a,(mem_erase.mp hh).1,rfl⟩
      exact hb _ h'
    · intro b h'
      rcases mem_insert.mp h' with rfl | h'
      · simpa [Joint.point] using hf
      exact hx _ h'

lemma expand_core (hw : admissibleCore w₀ W)
    (ha : ∀ B : Finset Block, packing B → (∀ b ∈ B, initial G.F W β b) → P.accepts (gas B)) :
    P.accepts (fun q => ∏ f ∈ G.F, atom W β (q f)) := by
  have hall : ∀ᶠ n in atTop, ∀ i j, ∀ f ∈ G.F, (P.q i - P.q j) f ∈ alphabet n :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      (eventually_all_finset G.F).mpr fun _ _ => alphabet_exhausts _
  obtain ⟨n,hn⟩ := hall.exists
  apply (expand hw n ha G.F (Subset.refl _) ∅
    (by simp [packing]) (by simp) (by simp)).congr
  intro i j
  have hc : clear G.F (P.q i-P.q j) = 0 := by
    funext f
    by_cases hf : f ∈ G.F <;> simp [clear,hf,P.support]
  simp only [mixed,hc,show gas ∅ 0 = 1 by simp [gas,factors,spike,remQ],mul_one]
  exact prod_congr rfl fun f hf => ite_eq_left (hn i j f hf)

lemma pair (hb : sound G.F b) (hc : sound G.F c) (hd : Disjoint b.S c.S)
    (h₁ : Joint.apart b B) (h₂ : Joint.apart c B)
    (ha : ∀ d, Outcome b c d → P.accepts (gas (insert d B))) :
    P.accepts (gas (insert b (insert c B))) := by
  have hh : Joint.apart b (insert c B) := by
    intro i hi
    rcases mem_insert.mp hi with h'|h'
    · rw [h']; exact hd
    · exact h₁ i h'
  have ht (d) (ho : Outcome b c d) : P.accepts (act d (gas B)) := by
    have hs := ho.sound' hb hc hd
    have hu := ho.apart' h₁ h₂
    rw [← gas_insert hs.2.2.1 hu (hu.fresh hs.1)]
    exact ha d ho
  rw [gas_insert hb.2.2.1 hh (hh.fresh hb.1),gas_insert hc.2.2.1 h₂ (h₂.fresh hc.1),
    Block.convex]
  exact ((ht _ .left).scale (by norm_num)).add ((ht _ .right).scale (by norm_num)) |>.add
    (((ht _ (.join true)).add (ht _ (.join false))).scale (by norm_num))

lemma trim (h : G.periodic) (hB : ∀ c ∈ B, neutral G.F c) (hb : sound G.F b)
    (hn : ¬neutral G.F b) (hd : Joint.apart b B) (ha : P.accepts (gas B)) :
    P.accepts (gas (insert b B)) := by
  rw [gas_insert hb.2.2.1 hd (hd.fresh hb.1)]
  apply ha.congr
  intro i j
  have h₁ : gas B (P.q i-P.q j-b.q) = 0 := by
    by_contra hh
    have hh' := gas_neutral hB _ hh
    simp only [Pi.sub_apply,sum_sub_distrib,P.zeroSum h,sub_zero,zero_sub,neg_eq_zero] at hh'
    exact hn hh'
  have h₂ : gas B (P.q i-P.q j+b.q) = 0 := by
    by_contra hh
    have hh' := gas_neutral hB _ hh
    simp only [Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib,P.zeroSum h,
      sub_zero,zero_add] at hh'
    exact hn hh'
  simp [act,h₁,h₂]

end Family
end Orientation.Ext.Grid
