import Orientation.General.Limit.Average

/-! Tightness and support of the infinite-volume limit. For the triangular
crystal the unused bond coordinate is zero, also after taking a limit. -/
noncomputable section
open MeasureTheory Filter Topology Real Metric
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Orientation.Ext.Range.Limit
open Square.Limit (plane WeakLimit expect one_prob truncSq trunc_nn trunc_cont trunc_le of_trunc)
local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)
variable {g : Geometry} {K : Kernel} {w : Core} {β C c ε : ℝ} {P : Prefactor}

def supportedCells (g : Geometry) : Set Config :=
  {s | (∀ x, s.1 x ∈ unitCell) ∧ (∀ e, e.2 ∉ dirs g → s.2 e = 0)}

lemma support_meas (g : Geometry) : MeasurableSet (supportedCells g) := by
  rw [supportedCells,Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => ((measurable_pi_apply x).comp measurable_fst)
      (measurableSet_Ico.prod measurableSet_Ico)
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  apply MeasurableSet.iInter
  intro _
  exact ((measurable_pi_apply e).comp measurable_snd) (measurableSet_singleton _)

lemma installed_cells {Λ : Region} (p : FixedDraw g Λ) (hp : p.2 ∈ cell (mobile (.fixed Λ))) :
    installed g Λ p ∈ supportedCells g := by
  constructor
  · intro x
    by_cases hx : x ∈ mobile (.fixed Λ)
    · simp only [installed,install,reduce,hx,↓reduceDIte]
      exact hp ⟨_,hx⟩
    simp [installed,install,reduce,hx,unitCell]
  · intro e he
    have hn : e ∉ bonds g (.fixed Λ) := fun h => he (bond_dir h)
    simp [installed,install,show rep (.fixed Λ) e = e from rfl,hn]

lemma average_cell (H : Input g K w β C c ε P) (n : ℕ) :
    ∀ᵐ s ∂average g K w β n, s ∈ supportedCells g := by
  let f := (supportedCells g)ᶜ.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator (support_meas g).compl
  have hR : ∀ s, |f s| ≤ 1 := by intro s; simp [f,Set.indicator]; split <;> simp
  have hz (Λ : Region) : law g Λ K w β f = 0 := by
    have he : ∀ᵐ p ∂ref g Λ, Dens g Λ K w β p * f (installed g Λ p) = 0 := by
      filter_upwards [cell_ae g Λ] with p hp
      simp [f,installed_cells p hp]
    change (∫ p, Dens g Λ K w β p * f (installed g Λ p) ∂ref g Λ) / _ = 0
    rw [integral_eq_zero_of_ae he,zero_div]
  have := average_prob H n
  have h : (∫ s, f s ∂average g K w β n) = 0 := by
    rw [average_integral H n hf hR]
    simp only [hz,Orientation.Infinite.mean_const]
  have hn : 0 ≤ f := fun s => by simp [f,Set.indicator]; split <;> simp
  have hi : Integrable f (average g K w β n) := .of_bound hf.aestronglyMeasurable 1 (.of_forall hR)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h] with s hs
  simpa [f,Set.indicator] using hs

lemma slip_le {s : Config} (hs : s ∈ supportedCells g) (e : Bond) {L : ℝ}
    (h : sq (raw g s e) < L) : ‖s.2 e‖ ≤ 2*(4+√L) := by
  have hu (x : T) : ‖phys g (s.1 x)‖ ≤ 2 := by
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hs.1 x
    apply (norm_phys _ _).trans
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₁,abs_of_nonneg h₃]
    linarith [max_le h₂.le h₄.le]
  have hn : ‖raw g s e‖ ≤ √L :=
    Real.le_sqrt_of_sq_le ((Orientation.Infinite.norm_sq_le _).trans h.le)
  have hl : ‖point g (s.2 e)‖ ≤ 4+√L := by
    rw [show point g (s.2 e) =
      (phys g (s.1 (e.1+step e.2)) - phys g (s.1 e.1)) - raw g s e by simp [raw,inc]]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (by linarith [hu (e.1+step e.2),hu e.1])) hn)
  have h₁ : ‖s.2 e‖^2 ≤ 2 * sq (point g (s.2 e)) := by
    cases g
    · exact Orientation.Infinite.lattice_norm_le _
    · have he : ‖s.2 e‖ = ‖point .square (s.2 e)‖ := by
        simp [point,phys,Prod.norm_def,Int.norm_eq_abs]
      rw [he]
      linarith [Orientation.Infinite.norm_sq_le (point .square (s.2 e)),
        sq_nonneg' (point .square (s.2 e))]
  set v := point g (s.2 e) with hv
  rw [sq,dot] at h₁
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hl
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hl.1 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hl.2 2
  rw [sq_abs] at h₂ h₃
  nlinarith [sqrt_nonneg L,norm_nonneg (s.2 e)]

lemma single_edge {μ : Measure Config} {e : Bond} {M : ℝ}
    (h : ∀ v, Integrable (fun s => edgeWork g {e} (fun _ => v) s ^ 2) μ ∧
      (∫ s, edgeWork g {e} (fun _ => v) s ^ 2 ∂μ) ≤ M * ∑ _i ∈ ({e} : Finset Bond), sq v) :
    Integrable (fun s => sq (raw g s e)) μ ∧
      (∫ s, sq (raw g s e) ∂μ) ≤ 2*M := by
  have hx := h (1,0)
  have hy := h (0,1)
  simp [edgeWork,sq,dot] at hx hy
  simp only [sq,dot,← pow_two]
  refine ⟨hx.1.add hy.1,?_⟩
  rw [integral_add hx.1 hy.1]
  linarith [hx.2,hy.2]

lemma average_B (H : Input g K w β C c ε P) (e : Bond) (he : e.2 ∈ dirs g) (n : ℕ) :
    Integrable (fun s => sq (raw g s e)) (average g K w β n) ∧
      (∫ s, sq (raw g s e) ∂average g K w β n) ≤ 2*(C/β) := by
  have := average_prob H n
  apply single_edge
  intro v
  have h := estimate_edge H {e} (by simpa) (fun _ => v)
  exact of_trunc h.cont (trunc_average H h n)

lemma tight (H : Input g K w β C c ε P) :
    IsTightMeasureSet (Set.range (average g K w β)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro η hη
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable hη.ne' Bond
  let L := fun e => 2*(C/β)/(δ e : ℝ)
  let X := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let Y := fun e => closedBall (0:T) (2*(4+√(L e)))
  let A : Set Config := (Set.univ.pi fun _ => X) ×ˢ (Set.univ.pi Y)
  refine ⟨A,(isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)).prod
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)),?_⟩
  rintro _ ⟨n,rfl⟩
  have := average_prob H n
  let E := fun e : Bond => if e.2 ∈ dirs g then {s | L e ≤ sq (raw g s e)} else ∅
  have hsub : Aᶜ ≤ᵐ[average g K w β n] ⋃ e, E e := by
    filter_upwards [average_cell H n] with s hcell
    intro h
    by_contra h'
    apply h
    refine ⟨fun x _ => ?_,fun e _ => ?_⟩
    · exact ⟨Set.Ico_subset_Icc_self (hcell.1 x).1,Set.Ico_subset_Icc_self (hcell.1 x).2⟩
    by_cases he : e.2 ∈ dirs g
    · have hl : sq (raw g s e) < L e := lt_of_not_ge fun hu =>
        h' (Set.mem_iUnion.mpr ⟨e,by simpa [E,he] using hu⟩)
      simpa [Y,mem_closedBall] using slip_le hcell e hl
    · simp only [Y,mem_closedBall,hcell.2 e he,dist_self]
      positivity
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum ?_).trans hs.le))
  intro e
  by_cases he : e.2 ∈ dirs g
  · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top,ENNReal.coe_toReal]
    obtain ⟨hi,hl⟩ := average_B H e he n
    have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun s => sq_nonneg' (raw g s e))
      hi (L e)).trans hl
    have hd : 0 < (δ e:ℝ) := by exact_mod_cast hδ e
    have hb := H.hb
    have hc := H.hc
    change (average g K w β n).real (E e) ≤ (δ e:ℝ)
    apply le_of_mul_le_mul_left _ (show 0 < L e by unfold L; positivity)
    simp only [E,he,↓reduceIte]
    exact h.trans (div_mul_cancel₀ _ hd.ne').ge
  · simp [E,he]

theorem weak_exists (H : Input g K w β C c ε P) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ WeakLimit (average g K w β) μ l := by
  let p : ℕ → ProbabilityMeasure Config := fun n => ⟨average g K w β n,average_prob H n⟩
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

end Orientation.Ext.Range.Limit
