import Orientation.General.Normalization

/-! Transfer a quadratic circulation penalty to the elastic form while
keeping exactly the same set of allowed configurations. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ENNReal
namespace Orientation.Ext.Range

def reduced (g : Geometry) (w : Core) (r t : ℝ) : Core := fun m =>
  if w m = ⊤ then ⊤ else ENNReal.ofReal (((w m).toReal - r/2 * sq (point g m))/t)

variable {g : Geometry} {w : Core} {w₀ r t : ℝ}

lemma reduced_top (g : Geometry) (w : Core) (r t : ℝ) (m : T) :
    reduced g w r t m = ⊤ ↔ w m = ⊤ := by simp [reduced]

lemma reduced_le (hw : coreOK g w₀ w) (hr : r ≤ w₀) (ht : 0 < t) (hl : t ≤ w₀/2)
    {m : T} (hm : w m ≠ ⊤) :
    sq (point g m) ≤ ((w m).toReal - r/2 * sq (point g m))/t := by
  rw [le_div_iff₀ ht]
  linarith only [(ENNReal.ofReal_le_iff_le_toReal hm).mp (hw.2.2.2 m),
    mul_le_mul_of_nonneg_right hr (sq_nonneg' (point g m)),
    mul_le_mul_of_nonneg_right hl (sq_nonneg' (point g m))]

theorem reduced_ok (hw : coreOK g w₀ w) (hr : r ≤ w₀) (ht : 0 < t) (hl : t ≤ w₀/2) :
    coreOK g 1 (reduced g w r t) := by
  refine ⟨zero_lt_one,by simp [reduced,hw.2.1],fun m => ?_,fun m => ?_⟩
  · have hn : point g (-m) = -point g m := by simpa using point_sub g 0 m
    simp [reduced,hn,hw.2.2.1,sq,dot]
  · unfold reduced
    split
    · exact le_top
    next hm => rw [one_mul]; exact ENNReal.ofReal_le_ofReal (reduced_le hw hr ht hl hm)

lemma reduced_cost_top (D : Domain) (s : Config) :
    coreCost g D (reduced g w r t) s = ⊤ ↔ coreCost g D w s = ⊤ := by
  apply not_iff_not.mp
  simp only [coreCost,← ne_eq,ENNReal.sum_ne_top]
  simp only [ne_eq,reduced_top]

theorem reduced_cost (hw : coreOK g w₀ w) (hr : r ≤ w₀) (ht : 0 < t) (hl : t ≤ w₀/2)
    {D : Domain} {s : Config} (hf : coreCost g D w s ≠ ⊤) :
    t * (coreCost g D (reduced g w r t) s).toReal = (coreCost g D w s).toReal -
      r/2 * ∑ x ∈ cells D, ∑ i ∈ triangles g, sq (point g (circuit s.2 x i)) := by
  have hf' : coreCost g D (reduced g w r t) s ≠ ⊤ :=
    mt (reduced_cost_top D s).mp hf
  have h₁ := ENNReal.sum_ne_top.mp hf
  have h₂ := ENNReal.sum_ne_top.mp hf'
  rw [coreCost,coreCost,ENNReal.toReal_sum h₁,ENNReal.toReal_sum h₂,
    mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have h₃ := ENNReal.sum_ne_top.mp (h₁ x hx)
  have h₄ := ENNReal.sum_ne_top.mp (h₂ x hx)
  rw [ENNReal.toReal_sum h₃,ENNReal.toReal_sum h₄,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hp := (sq_nonneg' _).trans (reduced_le hw hr ht hl (h₃ i hi))
  rw [reduced,ite_eq_right (h₃ i hi),ENNReal.toReal_ofReal hp,mul_div_cancel₀ _ ht.ne']

end Orientation.Ext.Range
