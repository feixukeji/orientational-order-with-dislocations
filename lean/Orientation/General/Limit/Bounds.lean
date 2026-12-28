import Orientation.General.Limit.Tight
import Orientation.General.TriSpectrum
import Orientation.Square.Fourier.Net

/-! Uniform estimates in the weak limit, including the two spectral
conventions. -/
noncomputable section
open MeasureTheory Filter Real Finset
namespace Orientation.Ext.Range.Limit
open Square.Limit (WeakLimit expect slotWork cont_charge)
abbrev plane := Domain.fixed ∅
local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)

variable {g : Geometry} {K : Kernel} {w : Core} {β C c ε : ℝ} {P : Prefactor}
  {μ : Measure Config} [IsProbabilityMeasure μ] {l : Filter ℕ} [l.NeBot]

lemma cont_rot (g : Geometry) (x : T) : Continuous (omega g plane x) := by
  unfold omega plane
  simp_rw [fixed_distortion]
  exact (continuous_edgeWork g (unitStar g plane x) (R g)).div_const _

lemma rot_int {Λ : Region} {L : Law} (hn : Normalized g (.fixed Λ) L w β) (x : T) :
    Integrable (fun p => source g (.fixed Λ) L w β p * omega g plane x (installed g Λ p)^2)
      (ref g Λ) := by
  let A := unitStar g plane x
  have hi := hn.edge A (R g)
  have he (s : Config) : omega g plane x s ^ 2 =
      edgeWork g A (R g) s ^ 2 / (A.card : ℝ)^2 := by
    rw [omega,div_pow,fixed_distortion]; rfl
  simp_rw [he,← mul_div_assoc]
  exact hi.div_const _

lemma estimate_rot (H : Input g K w β C c ε P) (x : T) :
    Estimate g K w β (omega g plane x) (C/β) :=
  ⟨cont_rot g x,fun Λ hΛ => rot_int (H.fin Λ hΛ).1 x,
    fun Λ hΛ => ((H.fin Λ hΛ).2.2.1 x x trivial trivial).1⟩

set_option maxHeartbeats 800000 in
lemma estimate_charge (H : Input g K w β C c ε P) (A : Region) (h : Face → V) :
    Estimate g K w β (faceWork g plane A h) (ε * Ext.cost g plane A h) := by
  refine ⟨?_,fun Λ hΛ => (H.fin Λ hΛ).1.face A h,fun Λ hΛ => (H.fin Λ hΛ).2.2.2.1 A h⟩
  have hc (x : T) (i : Dir) : Continuous fun s : Config => point g (circuit s.2 x i) := by
    apply (continuous_of_discreteTopology (f := point g)).comp (f := fun s : Config =>
      circuit s.2 x i)
    unfold circuit
    split_ifs <;> fun_prop
  have hb (x : T) : Continuous fun s : Config => point g (boundary s.2 x) := by
    apply (continuous_of_discreteTopology (f := point g)).comp (f := fun s : Config =>
      boundary s.2 x)
    unfold boundary; fun_prop
  unfold faceWork
  apply continuous_finsetSum
  intro x _
  split <;> unfold dot <;> fun_prop

lemma estimate_slot (H : Input .square K w β C c ε P) (i : Slot) (A : Region) (h : T → V) :
    Estimate .square K w β (slotWork i A h) (100 * ε * ∑ x ∈ A, sq (h x)) := by
  have hh (Λ : Region) : Integrable (fun p => Dens .square Λ K w β p *
      slotWork i A h (installed .square Λ p)^2) (ref .square Λ) ∧
      law .square Λ K w β (fun s => slotWork i A h s^2) ≤ 100*ε*∑ x ∈ A, sq (h x) := by
    have hm : SquareMoment Λ K w β ε := H.test Λ
    obtain ⟨hi,hu⟩ := hm _ (Square.Limit.secondSlot i (cut A h)) _
      (Square.scaled_ordinary (Square.Limit.first_budget i A h))
    change Integrable (fun p => Dens .square Λ K w β p * slotWork i A h (Square.state p)^2)
      (ref .square Λ) ∧ mean K w β (fun p : Square.FixedDraw Λ =>
        slotWork i A h (Square.state p)^2) ≤ _
    simp_rw [Square.Limit.slot_eq,neg_sq]
    refine ⟨hi,hu.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (Square.Limit.second_budget (Λ := Λ) i A h) H.he,
      mul_nonneg H.he (show 0 ≤ ∑ x ∈ A, sq (h x) from sum_nonneg fun _ _ => sq_nonneg' _)]
  refine ⟨?_,fun Λ _ => (hh Λ).1,fun Λ _ => (hh Λ).2⟩
  refine continuous_finsetSum _ fun x _ => ?_
  exact (continuous_const.mul (cont_charge i x).fst).add
    (continuous_const.mul (cont_charge i x).snd)

lemma estimate_project (H : Input .tri K w β C c ε P) (D : Finset Face) (h : Face → V) :
    Estimate .tri K w β (fun s => faceTest D h (project s)) (ε * dualSq D h) := by
  have hh (Λ : Region) : TriMoment Λ K w β ε := H.test Λ
  constructor
  · have hp : Continuous project := by unfold project Function.comp; fun_prop
    refine continuous_finsetSum _ fun f _ => ?_
    exact (continuous_of_discreteTopology (f := fun m => dot (h f) (lat m))).comp
      ((Orientation.Infinite.cont_q _).comp hp)
  · intro Λ _
    simp_rw [probe_project,neg_sq]
    exact (hh Λ _ _ (ordinary (dual_partial D h))).1
  · intro Λ _
    change mean K w β (fun p : TriDraw Λ =>
      faceTest D h (project (installed .tri Λ p))^2) ≤ _
    simp_rw [probe_project,neg_sq]
    exact (hh Λ _ _ (ordinary (dual_partial D h))).2

variable (H : Input g K w β C c ε P) (hl : WeakLimit (average g K w β) μ l)
include H hl

theorem edge : EdgeBound g plane (expect μ) C β := by
  intro A hA G
  simp_rw [fixed_distortion]
  exact (lim_sq H hl (estimate_edge H A hA G)).2

theorem edge_int (e : Bond) (he : e.2 ∈ dirs g) : Integrable (fun s => sq (raw g s e)) μ :=
  (single_edge (M := C/β) (e := e) fun v =>
    lim_sq H hl (estimate_edge H {e} (by simpa) (fun _ => v))).1

theorem charge_bound : ChargeBound g plane (expect μ) ε :=
  fun A h => (lim_sq H hl (estimate_charge H A h)).2

theorem orientation : OrientationBound g plane (expect μ) C β := by
  intro x y _ _
  have ho (Λ : Region) (hΛ : Λ.Nonempty) := (H.fin Λ hΛ).2.2.1 x y trivial trivial
  have h₁ : Continuous (orient g plane x) :=
    Real.continuous_cos.comp (continuous_const.mul (cont_rot g x))
  let f := fun s => cos (symmetry g * (omega g plane x s - omega g plane y s))
  have h₂ : Continuous f := Real.continuous_cos.comp
    (continuous_const.mul ((cont_rot g x).sub (cont_rot g y)))
  have hu : ∀ s, |orient g plane x s| ≤ 1 := fun _ => abs_cos_le_one _
  have hv : ∀ s, |f s| ≤ 1 := fun _ => abs_cos_le_one _
  refine ⟨(lim_sq H hl (estimate_rot H x)).2,
    ge_of_tendsto (hl _ h₁ _ hu) (.of_forall fun n => ?_),
    ge_of_tendsto (hl _ h₂ _ hv) (.of_forall fun n => ?_)⟩
  · exact average_lower H n h₁.measurable hu fun z _ =>
      (ho _ ⟨z,Orientation.Infinite.center_mem _ _⟩).2.1
  · exact average_lower H n h₂.measurable hv fun z _ =>
      (ho _ ⟨z,Orientation.Infinite.center_mem _ _⟩).2.2

omit [IsProbabilityMeasure μ] in
theorem positions (ht : l ≤ atTop) :
    PositionBound g plane (expect μ) C c β P (fun _ _ => True) := by
  intro v hv hn x y _ _ _ r hr
  have hp (n z) := (H.fin (Orientation.box z (2*n))
    ⟨z,Orientation.Infinite.center_mem _ _⟩).2.2.2.2.2 v hv hn x y trivial trivial trivial hr
  have hg : Continuous (position g plane v x y) := by
    have hh (x : T) : Continuous fun s : Config => phys g (s.1 x) :=
      (phys_cont _).comp ((continuous_apply _).comp continuous_fst)
    unfold position
    simp only [angle,zero_smul,sub_zero,dot]
    fun_prop
  have hR : ∀ s, |position g plane v x y s| ≤ 1 := fun _ => abs_cos_le_one _
  have hlim := hl _ hg _ hR
  refine ⟨ge_of_tendsto hlim (.of_forall fun n =>
    average_lower H n hg.measurable hR fun z _ => (hp n z).1),?_⟩
  intro δ hd _
  apply le_of_tendsto hlim
  filter_upwards [(Orientation.Infinite.bulk_clear x (2 * (δ * r))).filter_mono ht] with n hbulk
  refine average_upper H n hg.measurable hR fun z hz => (hp n z).2 δ hd (Or.inl ?_)
  intro u hu
  exact le_of_mul_le_mul_left ((hbulk z hz _ hu).trans (radius_physical g x u)) (by norm_num)

theorem spectrum (hC : 432 ≤ C) (hi : ∀ z, μ.map (Ext.shift z) = μ) :
    Ext.InfiniteSpectrum g μ C ε := by
  cases g
  · have hh (D : Finset Face) (h : Face → V) :
        Integrable (fun s => faceTest D h s ^ 2) (μ.map project) ∧
        (∫ s, faceTest D h s^2 ∂μ.map project) ≤ ε * dualSq D h := by
      have hs := lim_sq H hl (estimate_project H D h)
      have hg : Measurable (fun s => faceTest D h s ^ 2) := by
        have hc : Continuous (faceTest D h) := continuous_finsetSum _ fun f _ =>
          (continuous_of_discreteTopology (f := fun m => dot (h f) (lat m))).comp
            (Orientation.Infinite.cont_q _)
        exact (hc.pow 2).measurable
      rw [integral_map project_meas.aemeasurable hg.aestronglyMeasurable,
        integrable_map_measure hg.aestronglyMeasurable project_meas.aemeasurable]
      exact hs
    have hd : Orientation.Infinite.ChargeData (μ.map project) ε :=
      ⟨H.he,project_invariant hi,fun D h => (hh D h).2,fun D h => (hh D h).1⟩
    exact spectrum_project (Orientation.spectrum_mono (Orientation.Infinite.spectrum hd)
      (mul_le_mul_of_nonneg_right (by linarith) H.he))
  · have hm (x : T) (i : Component) : Integrable (fun s => channel .square x i s ^ 2) μ := by
      have hi' := (lim_sq H hl (estimate_slot H i.1 {x} (fun _ => axisVec i.2 1))).1
      simpa [slotWork,channel,axis_dot] using hi'
    exact Square.Fourier.spectrum_mono
      (Square.Fourier.spectrum hi hm (charge_bound H hl)
        (fun i A h => (lim_sq H hl (estimate_slot H i A h)).2))
      (mul_le_mul_of_nonneg_right hC H.he)

end Orientation.Ext.Range.Limit
