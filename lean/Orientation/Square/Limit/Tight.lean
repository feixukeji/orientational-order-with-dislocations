import Orientation.Square.Limit.Moments

/-! Tightness in the product of displacement coordinates and discrete slips. -/
noncomputable section
open MeasureTheory Filter Topology Real Metric
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Orientation.Ext.Square.Limit
local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)

variable {ν : Dir → ℝ} {w : Core} {β C c ε : ℝ} {K : Prefactor}

def unit : Set Config := {s | ∀ x, s.1 x ∈ unitCell}

lemma average_cell (H : FiniteResult ν w β C c ε K) (n : ℕ) :
    ∀ᵐ s ∂average ν w β n, s ∈ unit := by
  have hm : MeasurableSet unit := by
    simp only [unit,Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => ((measurable_pi_apply x).comp measurable_fst)
      (measurableSet_Ico.prod measurableSet_Ico)
  let g := unitᶜ.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm.compl
  have hR : ∀ s, |g s| ≤ 1 := by intro s; simp [g,Set.indicator]; split <;> simp
  have hz (Λ : Region) : law Λ ν w β g = 0 := by
    have ha : ∀ᵐ p ∂ref Λ, p.2 ∈ cell (mobile (.fixed Λ)) := by
      rw [ref,fixed_measure]
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable _))
    have he : ∀ᵐ p ∂ref Λ, ρ Λ ν w β p * g (state p) = 0 := by
      filter_upwards [ha] with p hp
      have h : state p ∈ unit := by
        intro x
        by_cases hx : x ∈ mobile (.fixed Λ)
        · simp only [state,install,reduce,hx,↓reduceDIte]
          exact hp ⟨_,hx⟩
        simp [state,install,reduce,hx,unitCell]
      simp [g,h]
    change (∫ p, ρ Λ ν w β p * g (state p) ∂ref Λ) / _ = 0
    rw [integral_eq_zero_of_ae he,zero_div]
  have := average_prob H n
  have h : (∫ s, g s ∂average ν w β n) = 0 := by
    rw [average_integral H n hg hR]
    simp only [hz,Orientation.Infinite.mean_const]
  have hn : 0 ≤ g := fun s => by simp [g,Set.indicator]; split <;> simp
  have hi : Integrable g (average ν w β n) := .of_bound hg.aestronglyMeasurable 1 (.of_forall hR)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h] with s hs
  simpa [g,Set.indicator] using hs

lemma slip_le {s : Config} (hs : s ∈ unit) (e : Bond) {L : ℝ} (h : sq (raw .square s e) < L) :
    ‖s.2 e‖ ≤ 2+√L := by
  have hu (x : T) : ‖s.1 x‖ ≤ 1 := by
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hs x
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₁,abs_of_nonneg h₃]
    exact max_le h₂.le h₄.le
  have hn : ‖raw .square s e‖ ≤ √L :=
    Real.le_sqrt_of_sq_le ((Orientation.Infinite.norm_sq_le _).trans h.le)
  have he : ‖s.2 e‖ = ‖point .square (s.2 e)‖ := by
    simp [point,phys,Prod.norm_def,Int.norm_eq_abs]
  rw [he,show point .square (s.2 e) =
    (s.1 (e.1 + step e.2) - s.1 e.1) - raw .square s e by simp [raw,inc,phys]]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (by linarith [hu (e.1 + step e.2),hu e.1])) hn)

lemma average_B (H : Input ν w β C c ε K) (e : Bond) (n : ℕ) :
    Integrable (fun s => sq (raw .square s e)) (average ν w β n) ∧
      (∫ s, sq (raw .square s e) ∂average ν w β n) ≤ 2*(C/β) := by
  have := average_prob H.fin n
  apply single_edge
  intro v
  have h := estimate_edge H {e} (fun _ => v)
  exact of_trunc h.cont (trunc_average H.fin h n)

lemma tight (H : Input ν w β C c ε K) : IsTightMeasureSet (Set.range (average ν w β)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro η hη
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable hη.ne' Bond
  let L := fun e => 2*(C/β)/(δ e : ℝ)
  let X := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let Y := fun e => closedBall (0:T) (2+√(L e))
  let A : Set Config := (Set.univ.pi fun _ => X) ×ˢ (Set.univ.pi Y)
  refine ⟨A,(isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)).prod
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)),?_⟩
  rintro _ ⟨n,rfl⟩
  have := average_prob H.fin n
  let E := fun e => {s | L e ≤ sq (raw .square s e)}
  have hsub : Aᶜ ≤ᵐ[average ν w β n] ⋃ e, E e := by
    filter_upwards [average_cell H.fin n] with s hcell
    intro h
    by_contra h'
    apply h
    refine ⟨fun x _ => ?_,fun e _ => ?_⟩
    · exact ⟨Set.Ico_subset_Icc_self (hcell x).1,Set.Ico_subset_Icc_self (hcell x).2⟩
    have hl : sq (raw .square s e) < L e := lt_of_not_ge fun he =>
      h' (Set.mem_iUnion.mpr ⟨e,he⟩)
    simpa [Y,mem_closedBall] using slip_le hcell e hl
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum ?_).trans hs.le))
  intro e
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top,ENNReal.coe_toReal]
  obtain ⟨hi,hl⟩ := average_B H e n
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun s => sq_nonneg' (raw .square s e))
    hi (L e)).trans hl
  have hd : 0 < (δ e:ℝ) := by exact_mod_cast hδ e
  have hb := H.hb
  have hc := H.hc
  change (average ν w β n).real (E e) ≤ (δ e:ℝ)
  apply le_of_mul_le_mul_left _ (show 0 < L e by unfold L; positivity)
  exact h.trans (div_mul_cancel₀ _ hd.ne').ge

theorem weak_exists (H : Input ν w β C c ε K) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ WeakLimit (average ν w β) μ l := by
  let p : ℕ → ProbabilityMeasure Config := fun n => ⟨average ν w β n,average_prob H.fin n⟩
  have ht : IsTightMeasureSet {(p n : Measure Config) | n} := tight H
  have hcpt : IsCompact (closure (Set.range p)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using ht)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨μ,_,hμ : Tendsto p U (𝓝 _)⟩ := hcpt.ultrafilter_le_nhds (U.map p)
    (.trans (by simp) (monotone_principal subset_closure))
  refine ⟨μ,μ.property,U,inferInstance,Ultrafilter.of_le _,?_⟩
  intro f hf R hR
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf R hR)

end Orientation.Ext.Square.Limit
