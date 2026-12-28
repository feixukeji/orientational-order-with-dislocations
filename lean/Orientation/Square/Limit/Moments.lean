import Orientation.Square.Limit.Average
import Orientation.Square.Limit.Slots
import Orientation.General.FaceMoment

/-! Truncation and passage to the limit for the linear observables. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
namespace Orientation.Ext.Square.Limit

local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)

variable {ν : Dir → ℝ} {w : Core} {β C c ε : ℝ} {K : Prefactor}
  {μ : Measure Config} {l : Filter ℕ}

structure Input (ν : Dir → ℝ) (w : Core) (β C c ε : ℝ) (K : Prefactor) : Prop where
  fin : FiniteResult ν w β C c ε K
  hb : 0 < β
  hc : 0 < C
  aux : ∃ A η : ℝ, 0 < A ∧ 0 ≤ η ∧ 2*η ≤ ε ∧ ∀ Λ, Characteristic Λ ν w β A η

structure Estimate (ν : Dir → ℝ) (w : Core) (β : ℝ) (f : Config → ℝ) (M : ℝ) : Prop where
  cont : Continuous f
  int : ∀ Λ : Region, Λ.Nonempty →
    Integrable (fun p => ρ Λ ν w β p * f (state p)^2) (ref Λ)
  bound : ∀ Λ : Region, Λ.Nonempty → law Λ ν w β (fun s => f s ^ 2) ≤ M

section
variable {f : Config → ℝ} {M : ℝ} [IsProbabilityMeasure μ]

def truncSq (f : Config → ℝ) (m : ℕ) (s : Config) := min (f s ^ 2) (m : ℝ)
lemma trunc_cont (hf : Continuous f) (m : ℕ) : Continuous (truncSq f m) :=
  (hf.pow 2).min continuous_const
lemma trunc_nn (f : Config → ℝ) (m : ℕ) (s : Config) : 0 ≤ truncSq f m s :=
  le_min (sq_nonneg _) (Nat.cast_nonneg _)
lemma trunc_le (f : Config → ℝ) (m : ℕ) (s : Config) : |truncSq f m s| ≤ m :=
  (abs_of_nonneg (trunc_nn _ _ _)).le.trans (min_le_right _ _)

lemma of_trunc (hf : Continuous f)
    (H : ∀ m, (∫ s, truncSq f m s ∂μ) ≤ M) :
    Integrable (fun s => f s ^ 2) μ ∧ (∫ s, f s ^ 2 ∂μ) ≤ M := by
  have hM := (integral_nonneg (μ := μ) (trunc_nn f 0)).trans (H 0)
  let F := fun n s => ENNReal.ofReal (truncSq f n s)
  have he : (fun s => ENNReal.ofReal (f s ^ 2)) = fun s => ⨆ n, F n s := by
    funext s
    apply le_antisymm
    · obtain ⟨m,hm⟩ := exists_nat_gt (f s ^ 2)
      exact le_iSup_of_le m (by simp only [F,truncSq,min_eq_left hm.le,le_refl])
    exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hm : Monotone F := fun i j hij s => ENNReal.ofReal_le_ofReal
    (min_le_min le_rfl (Nat.cast_le.mpr hij))
  have hb : (∫⁻ s, ENNReal.ofReal (f s ^ 2) ∂μ) ≤ ENNReal.ofReal M := by
    rw [he,lintegral_iSup (fun n => (trunc_cont hf n).measurable.ennreal_ofReal) hm]
    apply iSup_le
    intro n
    have hi : Integrable (truncSq f n) μ :=
      .of_bound (trunc_cont hf n).measurable.aestronglyMeasurable _ (.of_forall (trunc_le f n))
    exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall (trunc_nn _ _))).ge.trans
      (ENNReal.ofReal_le_ofReal (H n))
  have hn : 0 ≤ᵐ[μ] fun s => f s ^ 2 := .of_forall fun _ => sq_nonneg _
  have hs := (hf.pow 2).measurable.aestronglyMeasurable (μ := μ)
  refine ⟨⟨hs,(hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (ENNReal.toReal_ofReal hM).le

lemma trunc_average (H : FiniteResult ν w β C c ε K) (h : Estimate ν w β f M)
    (n m : ℕ) : (∫ s, truncSq f m s ∂average ν w β n) ≤ M := by
  apply average_upper H n (trunc_cont h.cont m).measurable (trunc_le f m)
  intro z _
  let Λ := Orientation.box z (2*n)
  have hΛ : Λ.Nonempty := ⟨z,Orientation.Infinite.center_mem _ _⟩
  have hn := (H Λ hΛ).1.1
  apply le_trans _ (h.bound Λ hΛ)
  apply div_le_div_of_nonneg_right _ (hn.mass_pos 0 0).le
  have hi : Integrable (fun p => ρ Λ ν w β p * truncSq f m (state p)) (ref Λ) := by
    apply (h.int Λ hΛ).mono'
    · exact ((density_measurable _ _ _ _ _ _ _ _).mul
        ((trunc_cont h.cont m).measurable.comp (state_measurable Λ))).aestronglyMeasurable
    filter_upwards with p
    have hρ : 0 ≤ ρ Λ ν w β p := density_nn _ _ _ _ _ _ _ _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hρ (trunc_nn _ _ _))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hρ
  exact integral_mono hi (h.int Λ hΛ) fun p =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (density_nn _ _ _ _ _ _ _ _ _)

lemma lim_sq [l.NeBot] (H : FiniteResult ν w β C c ε K)
    (hl : WeakLimit (average ν w β) μ l) (h : Estimate ν w β f M) :
    Integrable (fun s => f s ^ 2) μ ∧ (∫ s, f s ^ 2 ∂μ) ≤ M :=
  of_trunc h.cont fun m => le_of_tendsto (hl _ (trunc_cont h.cont m) _ (trunc_le f m))
    (.of_forall fun n => trunc_average H h n m)
end

def edgeTest (A : Finset Bond) (G : Field) (s : Config) :=
  ∑ e ∈ A, dot (G e) (raw .square s e)

lemma cont_raw (e : Bond) : Continuous (fun s => raw .square s e) :=
  (((phys_cont .square).comp ((continuous_apply _).comp continuous_fst)).sub
    ((phys_cont .square).comp ((continuous_apply _).comp continuous_fst))).sub
      ((continuous_of_discreteTopology (f := point .square)).comp
        ((continuous_apply e).comp continuous_snd))

lemma cont_charge (i : Slot) (x : T) : Continuous (fun s => charge .square s x i) := by
  apply (continuous_of_discreteTopology (f := point .square)).comp
    (f := fun s : Config => if h : i.val < 4 then circuit s.2 x ⟨i.val,h⟩ else boundary s.2 x)
  unfold circuit boundary
  split_ifs <;> fun_prop

lemma estimate_edge (H : Input ν w β C c ε K) (A : Finset Bond) (G : Field) :
    Estimate ν w β (edgeTest A G) (C / β * ∑ e ∈ A, sq (G e)) := by
  constructor
  · refine continuous_finsetSum _ fun e _ => ?_
    exact (continuous_const.mul (cont_raw e).fst).add (continuous_const.mul (cont_raw e).snd)
  · intro Λ hΛ
    obtain ⟨B,η,hB,hη,_,hj⟩ := H.aux
    obtain ⟨s,h,g,R,_,he,hb,_⟩ := edge_phase Λ A G
    simp_rw [fixed_distortion] at he
    unfold edgeTest
    simp_rw [he]
    exact ((hj Λ).moment (H.fin Λ hΛ).1.1 H.hb hB.le hη s h g R hb).1
  · intro Λ hΛ
    have hh := (H.fin Λ hΛ).1.2.1 A (by simp [observes,dirs]) G
    simp_rw [fixed_distortion] at hh
    exact hh

lemma estimate_slot (H : Input ν w β C c ε K) (i : Slot) (A : Region) (h : T → V) :
    Estimate ν w β (slotWork i A h) (100 * ε * ∑ x ∈ A, sq (h x)) := by
  obtain ⟨B,η,hB,hη,he,hj⟩ := H.aux
  have hh (Λ) (hΛ : Λ.Nonempty) := slot_moment (hj Λ) (H.fin Λ hΛ).1.1 H.hb hB.le hη i A h
  refine ⟨?_,fun Λ hΛ => (hh Λ hΛ).1,fun Λ hΛ => (hh Λ hΛ).2.trans ?_⟩
  · refine continuous_finsetSum _ fun x _ => ?_
    exact (continuous_const.mul (cont_charge i x).fst).add
      (continuous_const.mul (cont_charge i x).snd)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg' _)

lemma single_edge {μ : Measure Config} {e : Bond} {M : ℝ}
    (h : ∀ v, Integrable (fun s => edgeTest {e} (fun _ => v) s ^ 2) μ ∧
      (∫ s, edgeTest {e} (fun _ => v) s ^ 2 ∂μ) ≤ M * ∑ _i ∈ ({e} : Finset Bond), sq v) :
    Integrable (fun s => sq (raw .square s e)) μ ∧
      (∫ s, sq (raw .square s e) ∂μ) ≤ 2*M := by
  have hx := h (1,0)
  have hy := h (0,1)
  simp [edgeTest,sq,dot] at hx hy
  simp only [sq,dot,← pow_two]
  refine ⟨hx.1.add hy.1,?_⟩
  rw [integral_add hx.1 hy.1]
  linarith [hx.2,hy.2]

end Orientation.Ext.Square.Limit
