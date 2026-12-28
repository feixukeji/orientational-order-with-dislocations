import Orientation.General.Symbol.Limit

/-! Uniform Fourier stability for finite-range quadratic interactions.
Compactness is applied only to the frequency and the normalized sliced
mode. The discarded rotation may be arbitrarily large. -/
noncomputable section
open Real Filter Topology Metric
namespace Orientation.Ext.Range

variable {g : Geometry} {K : Kernel} {X Y : Mode}

lemma InSlice.scale (h : InSlice g Y) (r : ℂ) : InSlice g (r • Y) := by
  refine ⟨by simp [h.1],fun i hi => ?_⟩
  rw [Pi.smul_apply,h.2 _ hi,smul_zero]

lemma InSlice.limit {Y : ℕ → Mode} {W : Mode}
    (h : ∀ n, InSlice g (Y n)) (hy : Tendsto Y atTop (𝓝 W)) : InSlice g W := by
  constructor
  · have hp := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy 0) 1
    exact tendsto_nhds_unique hp (tendsto_const_nhds.congr fun n => (h n).1.symm)
  · intro i hi
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp hy i)
      (tendsto_const_nhds.congr fun n => ((h n).2 i hi).symm)

theorem unit_coercive (hk : stable g K) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ bz, ∀ Y : Mode, InSlice g Y → ‖Y‖ = 1 →
      ∀ z : ℂ, c ≤ modeEnergy g K θ (Y + z • rotMode g) := by
  by_contra! bad
  have aux (n : ℕ) : ∃ (θ : V) (Y : Mode) (z : ℂ), θ ∈ bz ∧ InSlice g Y ∧ ‖Y‖ = 1 ∧
      modeEnergy g K θ (Y + z • rotMode g) < 1 / ((n:ℝ)+1) := by
    obtain ⟨θ,hθ,Y,hY,hn,z,hz⟩ := bad (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨θ,Y,z,hθ,hY,hn,hz⟩
  choose θ Y z hh using aux
  let D := Set.Icc (-π) π ×ˢ Set.Icc (-π) π
  have hD : IsCompact (D ×ˢ sphere (0 : Mode) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  have hseq (n : ℕ) : (θ n,Y n) ∈ D ×ˢ sphere (0 : Mode) 1 :=
    ⟨Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self (hh n).1,
      by simp [(hh n).2.2.1]⟩
  obtain ⟨⟨u,W⟩,huw,φ,hφ,ht⟩ := hD.tendsto_subseq (x := fun n => (θ n,Y n)) hseq
  have hy : Tendsto (Y ∘ φ) atTop (𝓝 W) := (continuous_snd.tendsto (u,W)).comp ht
  have hθ : Tendsto (θ ∘ φ) atTop (𝓝 u) := (continuous_fst.tendsto (u,W)).comp ht
  have hs : InSlice g W := InSlice.limit (fun n => (hh (φ n)).2.1) hy
  have he : Tendsto (fun n => modeEnergy g K (θ n) (Y n + z n • rotMode g)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => mode_nonneg hk _ _)
      (fun n => (hh n).2.2.2.le)
  have hw := slice_limit (z := z ∘ φ) hk hs hθ hy (he.comp hφ.tendsto_atTop)
  have hn : W ∈ sphere (0 : Mode) 1 := huw.2
  simp [hw] at hn

private lemma scale_unit (Y : Mode) (hy : Y ≠ 0) :
    ‖((‖Y‖ : ℂ)⁻¹) • Y‖ = 1 := by
  simp [norm_smul,norm_ne_zero_iff.mpr hy]

/-- The compatible skew mode is quotiented out before controlling all
components. This stronger estimate retains even the transverse components. -/
theorem slice_coercive (hk : stable g K) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ bz, ∀ Y : Mode, InSlice g Y →
      ∀ z : ℂ, c * ‖Y‖^2 ≤ modeEnergy g K θ (Y + z • rotMode g) := by
  obtain ⟨c,hc,hu⟩ := unit_coercive hk
  refine ⟨c,hc,?_⟩
  intro θ hθ Y hs z
  by_cases hy : Y = 0
  · simpa [hy] using mode_nonneg hk θ (z • rotMode g)
  let r : ℂ := (‖Y‖ : ℂ)⁻¹
  have hh := hu θ hθ _ (hs.scale r) (scale_unit Y hy) (r*z)
  rw [← smul_smul,← smul_add,modeEnergy_scale] at hh
  have hn : ‖r‖ = ‖Y‖⁻¹ := by simp [r]
  rw [hn,inv_pow,inv_mul_eq_div] at hh
  exact (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))).mp hh

lemma stretch_bound (g : Geometry) :
    ∃ M : ℝ, 0 < M ∧ ∀ Y : Mode, stretch g Y ≤ M * ‖Y‖^2 := by
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Mode) 1).exists_bound_of_continuousOn
    (stretch_cont g).continuousOn
  refine ⟨max 1 B,lt_max_of_lt_left zero_lt_one,fun Y => ?_⟩
  by_cases hy : Y = 0
  · simp [hy,stretch_zero]
  let r : ℂ := (‖Y‖ : ℂ)⁻¹
  have hu : r • Y ∈ sphere (0 : Mode) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact scale_unit Y hy
  have hh : stretch g (r • Y) ≤ max 1 B :=
    (le_abs_self _).trans ((hB _ hu).trans (le_max_right _ _))
  have hn : ‖r‖ = ‖Y‖⁻¹ := by simp [r]
  rw [stretch_scale,hn,inv_pow,inv_mul_eq_div] at hh
  exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))).mp hh

def slice (g : Geometry) (X : Mode) : Mode :=
  fun i => if i ∈ dirs g then (X - X 0 1 • rotMode g) i else 0

lemma slice_mem (g : Geometry) (X : Mode) : InSlice g (slice g X) := by
  refine ⟨?_,fun i hi => by simp [slice,hi]⟩
  simp [slice,Periodic.dir0,(rot_axis g).2]

lemma slice_recover (g : Geometry) (X : Mode) (i : Dir) (hi : i ∈ dirs g) :
    (slice g X + X 0 1 • rotMode g) i = X i := by
  simp [slice,hi]

theorem symbol_stability (g : Geometry) (K : Kernel) (hk : stable g K) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : V, θ ∈ bz → ∀ X : Dir → Pol,
      (∑ i ∈ dirs g, ‖∑ l, (coord (vector g i) l : ℂ) * X i l‖^2) ≤
      C * (symbolForm g K θ X +
        ∑ i ∈ triangles g, ∑ l,
          ‖circuit (fun e j => wave θ e.1 * X e.2 j) 0 i l‖^2) := by
  obtain ⟨c,hc,hu⟩ := slice_coercive hk
  obtain ⟨M,hM,hm⟩ := stretch_bound g
  refine ⟨M/c,by positivity,fun θ hθ X => ?_⟩
  change stretch g X ≤ M/c * modeEnergy g K θ X
  have hs := hu θ hθ _ (slice_mem g X) (X 0 1)
  rw [modeEnergy_congr (slice_recover g X)] at hs
  rw [← stretch_congr (slice_recover g X),stretch_rot]
  apply (hm _).trans
  exact le_trans (le_of_eq (by field_simp : M * ‖slice g X‖^2 =
      M/c * (c * ‖slice g X‖^2))) (mul_le_mul_of_nonneg_left hs (by positivity))

end Orientation.Ext.Range
