import Orientation.Square.Compare

/-! Charges in the image of the square slip group. A terminal cluster whose
label is outside this subgroup contributes only the vacuum. In the phase
estimate the reciprocal lattice is that of the original square charges. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Square
open Joint

def onImage (q : Charges) : Prop := ∀ f, ∃ m, q f = matrixZ m
lemma onImage.neg {q : Charges} (h : onImage q) : onImage (-q) := by
  intro f
  obtain ⟨m,hm⟩ := h f
  exact ⟨-m,by simp [matrix_neg,hm]⟩

lemma onImage.restrict {q : Charges} (h : onImage q) (S : Finset Face) :
    onImage (restrictQ S q) := by
  intro f
  by_cases hf : f ∈ S
  · simpa [hf] using h f
  · exact ⟨0,by simp [hf,matrixZ]; rfl⟩

lemma gas_drop {B : Finset Block} {b : Block} (hd : apart b B) (hs : tight b)
    (hf : b ∉ B) (hb : ¬onImage b.q) {q : Charges} (hq : onImage q) :
    gas (insert b B) q = gas B q := by
  have hz (r : Charges) (hr : gas B r ≠ 0) : restrictQ b.S r = 0 := by
    have he : remQ B r = 0 := by
      by_contra hn
      simp [gas,spike,hn] at hr
    rw [← restrict_rem hd,he,map_zero]
  have h₁ : gas B (q-b.q) = 0 := by
    by_contra hn
    have he := hz _ hn
    rw [map_sub,restrictQ_fixed hs,sub_eq_zero] at he
    exact hb (he ▸ hq.restrict b.S)
  have h₂ : gas B (q+b.q) = 0 := by
    by_contra hn
    have he := hz _ hn
    rw [map_add,restrictQ_fixed hs,add_eq_zero_iff_neg_eq] at he
    exact hb (he ▸ (hq.restrict b.S).neg)
  rw [gas_insert hs hd hf,act,h₁,h₂]
  ring

lemma gas_filter (B : Finset Block) (hp : packing B) (hs : ∀ b ∈ B, tight b)
    {q : Charges} (hq : onImage q) :
    gas B q = gas (B.filter fun b => onImage b.q) q := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : ∀ b ∈ B, onImage b.q
    · rw [filter_true_of_mem h]
    push Not at h
    obtain ⟨b,hb,h'⟩ := h
    have hd : apart b (B.erase b) := fun c hc =>
      hp hb (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
    have he := gas_drop hd (hs b hb) (notMem_erase _ _) h' hq
    rw [insert_erase hb] at he
    rw [he,ih _ (erase_ssubset hb) (fun _ hx _ hy =>
      hp (mem_erase.mp hx).2 (mem_erase.mp hy).2) (fun _ hx => hs _ (mem_erase.mp hx).2)]
    have hfilter : (B.erase b).filter (fun c => onImage c.q) =
        B.filter (fun c => onImage c.q) := by
      ext c
      by_cases hc : c = b <;> simp [hc,h']
    rw [hfilter]

def backTest (v : V) := invT (squareTest v)

lemma backTest_dot (v : V) (m : T) : dot (backTest v) (lat m) = dot v (lat (matrixZ m)) := by
  rw [← faceMap_squareTest v,faceMap_dot,faceMap_squareTest]
  exact second_dot _ _

lemma image_sq (m : T) : sq (lat m) ≤ sq (lat (matrixZ m)) := by
  rw [lattice_square,lattice_square]
  simp only [matrixZ]
  push_cast
  nlinarith [sq_nonneg ((m.1:ℝ)-(m.2:ℝ)),sq_nonneg ((m.1:ℝ)+(m.2:ℝ))]

lemma pull_labels {F : Finset Face} {q : Charges} {o : Face} {n : ℕ}
    (hi : onImage q) (hs : inside F q o n) (hn : ∑ f ∈ F, q f = 0)
    (hw : 1 ≤ weightSq F q) (h : Face → V) :
    ∃ u, inside F u o n ∧ (∑ f ∈ F, u f = 0) ∧ 1 ≤ weightSq F u ∧
      weightSq F u ≤ weightSq F q ∧ probe F (backTest ∘ h) u = probe F h q := by
  choose u hu using hi
  have hz : matrixZ 0 = 0 := by simp [matrixZ]
  have hne (f) (hf : u f ≠ 0) : q f ≠ 0 := by rw [hu,← hz]; exact matrix_inj.ne hf
  refine ⟨u,fun f hf hh => hs f hf (hne _ hh),?_,?_,?_,?_⟩
  · let A : T →+ T := ⟨⟨matrixZ,hz⟩,matrix_add⟩
    apply matrix_inj
    change A _ = _
    rw [map_sum,hz,← hn]
    exact sum_congr rfl fun f _ => (hu f).symm
  · by_cases h₀ : ∀ f ∈ F, u f = 0
    · have he : weightSq F q = 0 := sum_eq_zero fun f hf => by simp [hu,h₀ f hf,hz]
      linarith
    push Not at h₀
    obtain ⟨i,hi,he⟩ := h₀
    exact (lattice_gap he).trans (single_le_sum (f := fun f => sq (lat (u f)))
      (fun _ _ => sq_nonneg' _) hi)
  · exact sum_le_sum fun f _ => by rw [hu]; exact image_sq _
  · exact sum_congr rfl fun f _ => by simp [backTest_dot,hu]

end Orientation.Ext.Square
