import Orientation.General.Coercivity

/-! Conditioning and all polynomial moments for a strictly positive local form. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Orientation.Ext

variable {g : Geometry} {Λ : Region} {L : Law} {w : Core} {w₀ β : ℝ}

lemma core_lower {D : Domain} {s : Config} (hw : coreOK g w₀ w)
    (hf : coreCost g D w s ≠ ⊤) :
    (∑ x ∈ cells D, ∑ i ∈ triangles g, w₀ * sq (circuit (raw g s) x i)) ≤
      (coreCost g D w s).toReal := by
  have hx := ENNReal.sum_ne_top.mp hf
  rw [coreCost,ENNReal.toReal_sum hx]
  refine Finset.sum_le_sum fun x h => ?_
  have hi := ENNReal.sum_ne_top.mp (hx x h)
  rw [ENNReal.toReal_sum hi]
  refine Finset.sum_le_sum fun i h' => ?_
  rw [circuit_raw,show ∀ v : V, sq (-v) = sq v from fun v => by simp [sq,dot]]
  exact (ENNReal.ofReal_le_iff_le_toReal (hi i h')).mp (hw.2.2.2 _)

lemma fixed_upper (h : StrictLocal g Λ L w₀) (hw : coreOK g w₀ w) (hb : 0 < β)
    (s : Config) (F : Strain) (t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Draw g (.fixed Λ), p.2 ∈ cell Λ →
      density g (.fixed Λ) L w β F t s p ≤ exp (K - c * ‖p.1‖^2) := by
  obtain ⟨c,K,hc,hmin⟩ := fixed_lower h s F t
  refine ⟨β*c,β*K,by positivity,fun p hp => ?_⟩
  simp only [density,boltzmann,fixed_distortion]
  split
  · exact exp_nonneg _
  next hf =>
    have he := hmin p hp
    unfold lowerEnergy at he
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left he hb.le,
      mul_le_mul_of_nonneg_left (core_lower hw hf) hb.le]

theorem fixed_moment (h : StrictLocal g Λ L w₀) (hw : coreOK g w₀ w) (hb : 0 < β)
    (s : Config) (F : Strain) (t : ℝ) (n : ℕ) :
    Integrable (fun p => density g (.fixed Λ) L w β F t s p * (1 + ‖p.1‖)^n)
      (measure g (.fixed Λ)) := by
  obtain ⟨c,K,hc,hu⟩ := fixed_upper h hw hb s F t
  rw [fixed_measure]
  let Γ := mobile (.fixed Λ)
  let μ : Measure (Draw g (.fixed Λ)) := Measure.count.prod (volume.restrict (cell Γ))
  have ha : ∀ᵐ p ∂μ, p.2 ∈ cell Γ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable Γ))
  refine ((slipTail ↥(bonds g (.fixed Λ)) c K 0 hc n).comp_fst
    (volume.restrict (cell Γ))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply measurable_from_prod_countable_right
    intro m
    exact ((density_cont g (.fixed Λ) L w β F t s m).mul
      (continuous_const (y := (1 + ‖m‖)^n))).measurable
  filter_upwards [ha] with p hp
  have hn := density_nn g (.fixed Λ) L w β F t s p
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_right (hu p hp) (by positivity)

theorem fixed_local (h : StrictLocal g Λ L w₀) (hw : coreOK g w₀ w) (hb : 0 < β)
    (s : Config) (hs : ∀ x, ∀ i ∈ triangles g, w (circuit s.2 x i) ≠ ⊤)
    (F : Strain) (t : ℝ) :
    0 < mass g (.fixed Λ) L w β F t s ∧
    Integrable (density g (.fixed Λ) L w β F t s) (measure g (.fixed Λ)) := by
  have hi : Integrable (density g (.fixed Λ) L w β F t s) (measure g (.fixed Λ)) := by
    simpa using fixed_moment h hw hb s F t 0
  refine ⟨?_,hi⟩
  apply (integral_pos_iff_support_of_nonneg (density_nn _ _ _ _ _ _ _ _) hi).mpr
  let m : Slips g (.fixed Λ) := fun e => s.2 e
  apply lt_of_lt_of_le (b := measure g (.fixed Λ) ({m} ×ˢ Set.univ))
  · rw [fixed_measure]
    simp [Measure.prod_prod,volume_cell]
  apply measure_mono
  rintro ⟨m',z⟩ ⟨hm,_⟩
  change m' = m at hm
  subst m'
  have hslip : (install g (.fixed Λ) s (m,z)).2 = s.2 := by
    funext e
    simp [install,m,show rep (.fixed Λ) e = e from rfl]
  have hk : coreCost g (.fixed Λ) w (install g (.fixed Λ) s (m,z)) ≠ ⊤ := by
    unfold coreCost
    rw [hslip]
    exact ENNReal.sum_ne_top.mpr fun x _ => ENNReal.sum_ne_top.mpr (hs x)
  simp only [Function.mem_support,density,boltzmann,hk,↓reduceIte]
  exact (exp_pos _).ne'

theorem fixed_normalized (h : StrictLocal g Λ L w₀) (hw : coreOK g w₀ w) (hb : 0 < β) :
    Normalized g (.fixed Λ) L w β := by
  intro F t
  have hv : ∀ x, ∀ i ∈ triangles g, w (circuit (0 : Bond → T) x i) ≠ ⊤ := by
    intro x i _
    simp [circuit,hw.2.1]
  have hm := (fixed_local h hw hb 0 hv F t).1
  refine ⟨mul_pos ?_ hm,fixed_moment h hw hb 0 F t⟩
  simp only [jacobian,mul_one]
  split <;> positivity

end Orientation.Ext
