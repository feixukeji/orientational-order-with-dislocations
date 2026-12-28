import Orientation.Square.Gibbs.Kernel

/-! Exchange a subregion of a draw with a second draw. Additive shears
preserve the ambient product measure and the exchange preserves the cells. -/
noncomputable section
open MeasureTheory Filter
namespace Orientation.Ext.Square.Gibbs

def cut (Λ : Region) (s : Config) : FixedDraw Λ := (fun e => s.2 e,fun x => s.1 x)

lemma cont_cut (Λ : Region) : Continuous (cut Λ) := by unfold cut; fun_prop

lemma fill_self (Λ : Region) (s : Config) : fill Λ s (cut Λ s) = s := by
  ext <;> simp [fill,cut]

lemma cut_fill (Λ : Region) (s : Config) (p : FixedDraw Λ) : cut Λ (fill Λ s p) = p := by
  apply Prod.ext
  · funext e; simp [cut,fill]
  · funext x
    have hx : x.val ∈ Λ := x.property
    simp [cut,fill,hx]

variable {Λ Δ : Region}

lemma active_sub (h : Λ ⊆ Δ) : active Λ ⊆ active Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma cells_sub (h : Λ ⊆ Δ) : cells (.fixed Λ) ⊆ cells (.fixed Δ) :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma fill_sub (h : Λ ⊆ Δ) (s : Config) (p : FixedDraw Δ) (q : FixedDraw Λ) :
    fill Δ s (cut Δ (fill Λ (fill Δ s p) q)) = fill Λ (fill Δ s p) q := by
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ Δ
    · simp [cut,fill,hx]
    · simp [cut,fill,hx,mt (@h x) hx]
  · funext e
    by_cases he : e ∈ active Δ
    · simp [cut,fill,he]
    · simp [cut,fill,he,mt (@active_sub Λ Δ h e) he]

def exchange (z : FixedDraw Δ × FixedDraw Λ) : FixedDraw Δ × FixedDraw Λ :=
  (cut Δ (fill Λ (fill Δ 0 z.1) z.2),cut Λ (fill Δ 0 z.1))

lemma exchange_twice (h : Λ ⊆ Δ) (z : FixedDraw Δ × FixedDraw Λ) :
    exchange (exchange z) = z := by
  simp only [exchange,fill_sub h,fill_fill,fill_self,cut_fill]

lemma exchange_mem (h : Λ ⊆ Δ) (z : FixedDraw Δ × FixedDraw Λ)
    (hz : z ∈ domain .square Δ ×ˢ domain .square Λ) :
    exchange z ∈ domain .square Δ ×ˢ domain .square Λ := by
  refine ⟨⟨Set.mem_univ _,fun i => ?_⟩,⟨Set.mem_univ _,fun i => ?_⟩⟩
  · have hd : i.val ∈ Δ := i.property
    by_cases hi : i.val ∈ Λ
    · simp only [exchange,cut,fill,hi,↓reduceDIte]
      exact hz.2.2 ⟨i.val,hi⟩
    · simp only [exchange,cut,fill,hi,hd,↓reduceDIte]
      exact hz.1.2 i
  · have hi : i.val ∈ Δ := h i.property
    simp only [exchange,cut,fill,hi,↓reduceDIte]
    exact hz.1.2 ⟨i.val,hi⟩

private instance ambient_left (D : Region) : (ambient .square D).IsAddLeftInvariant := by
  unfold ambient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

private instance meas_neg (D : Region) : MeasurableNeg (FixedDraw D) :=
  ⟨continuous_neg.measurable⟩

lemma neg_ambient (Λ : Region) :
    MeasurePreserving Neg.neg (ambient .square Λ) (ambient .square Λ) := by
  have hs : MeasurePreserving Neg.neg (Measure.count : Measure (Slips .square (.fixed Λ)))
      Measure.count := ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  let _ : (volume : Measure V).IsNegInvariant := by
    have h : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      ⟨measurable_neg,Measure.map_neg_eq_self _⟩
    exact ⟨(h.prod h).map_eq⟩
  have hz : MeasurePreserving Neg.neg (volume : Measure (Disp (mobile (.fixed Λ)))) volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  exact hs.prod hz

lemma shear {f : FixedDraw Δ → FixedDraw Λ} (hf : Continuous f) :
    MeasurePreserving (fun z : FixedDraw Δ × FixedDraw Λ => (z.1,f z.1 + z.2))
      ((ambient .square Δ).prod (ambient .square Λ)) ((ambient .square Δ).prod (ambient .square Λ)) :=
  (MeasurePreserving.id (ambient .square Δ)).skew_product (g := fun x y => f x + y)
    ((hf.comp continuous_fst).add continuous_snd).measurable
    (.of_forall fun x => (measurePreserving_add_left (ambient .square Λ) (f x)).map_eq)

def part (Λ : Region) (p : FixedDraw Δ) := cut Λ (fill Δ 0 p)

lemma cont_part (D E : Region) : Continuous (part D (Δ := E)) :=
  (cont_cut D).comp ((cont_fill E).comp (continuous_const.prodMk continuous_id))

lemma replace_eq (p : FixedDraw Δ) (r : FixedDraw Λ) :
    part Δ (-(part Λ p) + r) + p = cut Δ (fill Λ (fill Δ 0 p) r) := by
  apply Prod.ext
  · funext e
    by_cases he : e.val ∈ active Λ <;> simp [part,fill,cut,he,add_right_comm]
  · funext x
    have hd : x.val ∈ Δ := x.property
    by_cases hx : x.val ∈ Λ <;> simp [part,fill,cut,hx,hd,add_right_comm]

lemma exchange_ambient (h : Λ ⊆ Δ) :
    MeasurePreserving exchange ((ambient .square Δ).prod (ambient .square Λ))
      ((ambient .square Δ).prod (ambient .square Λ)) := by
  have hs := shear (cont_part Λ Δ).neg
  have ht := Measure.measurePreserving_swap.comp ((shear (cont_part Δ Λ)).comp Measure.measurePreserving_swap)
  have hn := (MeasurePreserving.id (ambient .square Δ)).prod (neg_ambient Λ)
  have H := (shear (cont_part Λ Δ)).comp (hn.comp (ht.comp hs))
  have he (p : FixedDraw Δ) (r : FixedDraw Λ) :
      part Λ (cut Δ (fill Λ (fill Δ 0 p) r)) = r := by
    rw [part,fill_sub h,cut_fill]
  simp only [Function.comp_def,Prod.swap_prod_mk,Pi.neg_apply,Prod.map_apply,id_eq,
    replace_eq,he] at H
  convert H using 1
  funext z
  simp [exchange,part]

theorem exchange_ref (h : Λ ⊆ Δ) :
    MeasurePreserving exchange ((ref Δ).prod (ref Λ)) ((ref Δ).prod (ref Λ)) := by
  have hm := exchange_ambient h
  refine ⟨hm.measurable,?_⟩
  have he : exchange ⁻¹' (domain .square Δ ×ˢ domain .square Λ) =
      domain .square Δ ×ˢ domain .square Λ := by
    ext z
    exact ⟨fun hz => exchange_twice h z ▸ exchange_mem h (exchange z) hz,exchange_mem h z⟩
  have hd : MeasurableSet (domain .square Δ ×ˢ domain .square Λ) :=
    (MeasurableSet.univ.prod (cell_measurable Δ)).prod
      (MeasurableSet.univ.prod (cell_measurable Λ))
  rw [ref,ref,fixed_restrict,fixed_restrict,Measure.prod_restrict,← he,
    ← Measure.restrict_map hm.measurable hd,hm.map_eq,he]

end Orientation.Ext.Square.Gibbs
