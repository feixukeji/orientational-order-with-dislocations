import Orientation.General.Box.Gram

/-! Modular phase costs on a free box and on the torus. Charge tests are
read on the cover; the cost counts each projected edge at most once. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

structure Budget (G : Grid) (h : Face → V) (H : ℝ) : Prop where
  repeats : ∀ f, h (G.down f) = h f
  exterior : ∀ f, G.down f ∉ G.F → h f = 0
  cost : ∃ R : Edge → V, (∀ e, reciprocal (R e)) ∧
    ∃ c : Edge → ℝ, (∀ e, 0 ≤ c e) ∧ (∀ S : Finset Edge, ∑ e ∈ S, c e ≤ H) ∧
      ∀ e, sq (dual h e - R e) ≤ c (G.edge e)

def vicinity (G : Grid) (p : Face) (j : ℕ) := (nearby p j).image G.edge

variable {G : Grid} {α : Type} [Fintype α] {o : α → Face}
  (ho : Function.Injective o) (hf : ∀ i, o i ∈ G.F) (J : α → ℕ)

include ho hf in
lemma multiplicity (e : Edge) :
    ∑ i ∈ univ.filter (fun i => e ∈ G.vicinity (o i) (J i)), decay (J i) ≤ 100 := by
  let a := G.around (base e) ∘ o
  have ha : Function.Injective a := fun i j h =>
    ho ((Shape.around_inj G (base e)) (hf _) (hf _) h)
  apply le_trans _ (root_multiplicity a ha J e)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (decay_pos _).le)
  intro i hi
  obtain ⟨_,he⟩ := mem_filter.mp hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  have hh : sep (base x) (o i) ≤ 2 * 2^J i := by
    have hm := (mem_product.mp hx).1
    simp only [Orientation.box,mem_product,mem_Icc] at hm
    simp only [sep_le,base,boxDist,abs_eq_max_neg]
    omega
  have h := G.apart_down (base x) (o i)
  rw [G.down_id (hf i)] at h
  have h' : sep (base (G.edge x)) (a i) ≤ 2 * 2^J i :=
    (G.around_eq _ _).le.trans (h.trans hh)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [sep_le,base,boxDist,abs_eq_max_neg] at h'
  simp only [Orientation.box,mem_product,mem_Icc]
  omega

include ho hf in
lemma weighted (c : Edge → ℝ) (hc : ∀ e, 0 ≤ c e) {H : ℝ} (hH : ∀ S : Finset Edge,
    ∑ e ∈ S, c e ≤ H) :
    ∑ i, decay (J i) * (∑ e ∈ G.vicinity (o i) (J i), c e) ≤ 100 * H := by
  let S := univ.biUnion (fun i => G.vicinity (o i) (J i))
  have he (i : α) : ∑ e ∈ G.vicinity (o i) (J i), c e =
      ∑ e ∈ S, if e ∈ G.vicinity (o i) (J i) then c e else 0 := by
    rw [← sum_filter,show S.filter (· ∈ G.vicinity (o i) (J i)) = G.vicinity (o i) (J i) by
      ext e
      exact mem_filter.trans (and_iff_right_of_imp fun h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩)]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hH S) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  exact mul_le_mul_of_nonneg_right (multiplicity ho hf J e) (hc e)

lemma wall {p : Face} (hp : p ∈ G.F) (h : ¬G.periodic) :
    ∃ f, G.down f ∉ G.F ∧ sep p f ≤ G.depth p := by
  obtain ⟨⟨x,y⟩,j⟩ := p
  simp [F,box] at hp
  let d := G.depth ((x,y),j)
  have hd : d = min (min (x+1).toNat (G.n-x : ℤ).toNat)
      (min (y+1).toNat (G.n-y : ℤ).toNat) := by simp [d,depth,h]
  change ∃ f, G.down f ∉ G.F ∧ sep ((x,y),j) f ≤ d
  by_cases h₁ : d = (x+1).toNat
  · exact ⟨((-1,y),j),by simp [down,dom,h,reduce,F,box],by simp only [sep_le,boxDist,abs_eq_max_neg]; omega⟩
  by_cases h₂ : d = (G.n-x : ℤ).toNat
  · exact ⟨((G.n,y),j),by simp [down,dom,h,reduce,F,box],by simp only [sep_le,boxDist,abs_eq_max_neg]; omega⟩
  by_cases h₃ : d = (y+1).toNat
  · exact ⟨((x,-1),j),by simp [down,dom,h,reduce,F,box],by simp only [sep_le,boxDist,abs_eq_max_neg]; omega⟩
  exact ⟨((x,G.n),j),by simp [down,dom,h,reduce,F,box],by simp only [sep_le,boxDist,abs_eq_max_neg]; omega⟩

private lemma absolute_phase {F : Finset Face} (r : Charges) (h : Face → V)
    (D : ℕ) (M : ℝ) (hm : 0 ≤ M)
    (hc : ∀ f ∈ F, r f ≠ 0 → Close (h f) 0 (6 * D * √M)) :
    ∃ δ : ℝ, (∃ n : ℤ, probe F h r = δ + n * (2*π)) ∧
      δ^2 ≤ 36 * (D:ℝ)^2 * weightSq F r ^ 2 * M := by
  have H (f : Face) : ∃ n : ℤ, f ∈ F →
      |-dot (h f) (lat (r f)) - n * (2*π)| ≤ (6 * D * √M) * sq (lat (r f)) := by
    by_cases hf : f ∈ F
    · by_cases hz : r f = 0
      · exact ⟨0,fun _ => by simp [hz,dot]⟩
      obtain ⟨R,hr,hh⟩ := hc f hf hz
      rw [sub_zero] at hh
      obtain ⟨n,he⟩ := reciprocal_integer hr
      refine ⟨-n (r f),fun _ => ?_⟩
      rw [Int.cast_neg,neg_mul,← he]
      rw [show -dot (h f) (lat (r f)) - -dot R (lat (r f)) =
          -dot (h f - R) (lat (r f)) by simp [dot]; ring,abs_neg]
      exact (dot_length _ _).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg' _))
    · exact ⟨0,fun h => (hf h).elim⟩
  choose n hn using H
  let u (f : Face) := -dot (h f) (lat (r f)) - n f * (2*π)
  refine ⟨∑ f ∈ F, u f,⟨∑ f ∈ F, n f,?_⟩,?_⟩
  · simp only [probe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,u,sum_sub_distrib,
      Int.cast_sum,← sum_mul,sub_add_cancel]
  · have hb : |∑ f ∈ F, u f| ≤ 6 * D * √M * weightSq F r := by
      apply (abs_sum_le_sum_abs _ _).trans
      rw [weightSq,mul_sum]
      exact sum_le_sum hn
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm] at hh
    linarith only [hh]

lemma phase_one {k : ℕ} {b : Block} {v H : ℝ} {p : Face} {h : Face → V}
    (hb : G.finalAt v k b) (hp : p ∈ b.S) (hh : G.Budget h H)
    (R : Edge → V) (hr : ∀ e, reciprocal (R e)) (M : ℝ) (hm : 0 ≤ M)
    (he : ∀ e : Edge, e.1 ∈ Orientation.box p.1 (2^G.order b) → sq (dual h e - R e) ≤ M) :
    ∃ δ : ℝ, (∃ n : ℤ, probe G.F h b.q = δ + n * (2*π)) ∧
      δ^2 ≤ 144 * ((2:ℝ)^G.order b)^2 * weightSq G.F b.q ^ 2 * M := by
  let D := 2^G.order b
  have hd : 1 ≤ D := one_le_pow₀ (by decide)
  have hc (f) (hf : f ∈ G.F) (hn : b.q f ≠ 0) : Close (h f) (h p) (6*D*√M) := by
    have hm' : f ∈ b.S := by_contra fun h' => hn (hb.1.2.2.1 f h')
    have hu := dual_path h R hr p (G.around p f) D hd
      (sep_le.mp (by rw [around_eq]; exact (G.spec b.S b.q).1 p hp f hm')) M he
    rwa [← hh.repeats (G.around p f),G.around_down p hf] at hu
  by_cases hn : neutral G.F b
  · obtain ⟨δ,hδ,hu⟩ := cluster_phase hn h p D M hm hc
    refine ⟨δ,hδ,hu.trans ?_⟩
    unfold D
    push_cast
    gcongr
    norm_num
  have hw := wall (hb.1.2.1 hp) (mt hb.2.2.2.1 hn)
  obtain ⟨f,hf,hsep⟩ := hw
  have ht : G.depth p ≤ D := ((G.spec b.S b.q).2.resolve_left
    (fun hz => hn (hb.1.sum.symm.trans hz))) _ hp
  have hx := dual_path h R hr p f D hd (sep_le.mp (hsep.trans ht)) M he
  rw [hh.exterior f hf] at hx
  obtain ⟨δ,hδ,hu⟩ := absolute_phase (F := G.F) b.q h (2*D) M hm (fun x h' hn' =>
    ((hc x h' hn').trans hx.symm).mono (by push_cast; linarith))
  refine ⟨δ,hδ,hu.trans_eq ?_⟩
  unfold D
  push_cast
  ring

end Orientation.Ext.Grid
