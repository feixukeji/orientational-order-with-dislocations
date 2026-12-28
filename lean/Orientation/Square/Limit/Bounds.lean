import Orientation.Square.Limit.Tight

/-! Distortion, all five charge channels, rotations and position characters
in a weak limit of the translated square boxes. -/
noncomputable section
open MeasureTheory Filter Real
namespace Orientation.Ext.Square.Limit

local instance : BorelSpace Config := Prod.borelSpace (α := T → V) (β := Bond → T)
abbrev plane := Domain.fixed ∅
abbrev expect (μ : Measure Config) : Average := fun f => ∫ s, f s ∂μ
variable {ν : Dir → ℝ} {w : Core} {β C c ε : ℝ} {K : Prefactor}
  {μ : Measure Config} [IsProbabilityMeasure μ] {l : Filter ℕ} [l.NeBot]

lemma cont_rot (x : T) : Continuous (omega .square plane x) := by
  unfold omega plane
  simp_rw [fixed_distortion]
  apply Continuous.div_const
  refine continuous_finsetSum _ fun e _ => ?_
  exact (continuous_const.mul (cont_raw e).fst).add (continuous_const.mul (cont_raw e).snd)

lemma estimate_rot (H : Input ν w β C c ε K) (x : T) :
    Estimate ν w β (omega .square plane x) (C/β) := by
  refine ⟨cont_rot x,fun Λ hΛ => ?_,fun Λ hΛ => ((H.fin Λ hΛ).1.2.2.1 x x trivial trivial).1⟩
  let A := unitStar .square plane x
  have hi := (estimate_edge H A (R .square)).int Λ hΛ
  have he (s : Config) : omega .square plane x s ^ 2 =
      edgeTest A (R .square) s ^ 2 / (A.card : ℝ)^2 := by
    rw [omega,div_pow,fixed_distortion]
    rfl
  simp_rw [he,← mul_div_assoc]
  exact hi.div_const _

lemma estimate_charge (H : Input ν w β C c ε K) (A : Region) (h : Face → V) :
    Estimate ν w β (faceWork .square plane A h) (ε * Ext.cost .square plane A h) := by
  refine ⟨?_,fun Λ hΛ => (H.fin Λ hΛ).1.1.face A h,
    fun Λ hΛ => (H.fin Λ hΛ).1.2.2.2.1 A h⟩
  change Continuous fun s => ∑ x ∈ A, dot (h (x,true)) (charge .square s x 4)
  refine continuous_finsetSum _ fun x _ => ?_
  exact (continuous_const.mul (cont_charge 4 x).fst).add
    (continuous_const.mul (cont_charge 4 x).snd)

variable (H : Input ν w β C c ε K) (hl : WeakLimit (average ν w β) μ l)
include H hl

theorem edge : EdgeBound .square plane (expect μ) C β := by
  intro A _ G
  simp_rw [fixed_distortion]
  exact (lim_sq H.fin hl (estimate_edge H A G)).2

theorem edge_int (e : Bond) : Integrable (fun s => sq (raw .square s e)) μ :=
  (single_edge (M := C/β) (e := e) fun v =>
    lim_sq H.fin hl (estimate_edge H {e} (fun _ => v))).1

theorem charge_bound : ChargeBound .square plane (expect μ) ε :=
  fun A h => (lim_sq H.fin hl (estimate_charge H A h)).2

theorem slot_bound (i : Slot) (A : Region) (h : T → V) :
    (∫ s, (∑ x ∈ A, dot (h x) (charge .square s x i))^2 ∂μ) ≤ 100*ε*∑ x ∈ A, sq (h x) :=
  (lim_sq H.fin hl (estimate_slot H i A h)).2

theorem channel_int (x : T) (i : Component) :
    Integrable (fun s => channel .square x i s ^ 2) μ := by
  have hi := (lim_sq H.fin hl (estimate_slot H i.1 {x} (fun _ => axisVec i.2 1))).1
  simpa [channel,slotWork,axis_dot] using hi

theorem orientation : OrientationBound .square plane (expect μ) C β := by
  intro x y _ _
  have ho (Λ : Region) (hΛ : Λ.Nonempty) := (H.fin Λ hΛ).1.2.2.1 x y trivial trivial
  have h₁ : Continuous (orient .square plane x) :=
    Real.continuous_cos.comp (continuous_const.mul (cont_rot x))
  let f := fun s => cos (symmetry .square * (omega .square plane x s - omega .square plane y s))
  have h₂ : Continuous f := Real.continuous_cos.comp
    (continuous_const.mul ((cont_rot x).sub (cont_rot y)))
  have hu : ∀ s, |orient .square plane x s| ≤ 1 := fun _ => abs_cos_le_one _
  have hv : ∀ s, |f s| ≤ 1 := fun _ => abs_cos_le_one _
  refine ⟨(lim_sq H.fin hl (estimate_rot H x)).2,
    ge_of_tendsto (hl _ h₁ _ hu) (.of_forall fun n => ?_),
    ge_of_tendsto (hl _ h₂ _ hv) (.of_forall fun n => ?_)⟩
  · exact average_lower H.fin n h₁.measurable hu fun z _ =>
      (ho _ ⟨z,Orientation.Infinite.center_mem _ _⟩).2.1
  · exact average_lower H.fin n h₂.measurable hv fun z _ =>
      (ho _ ⟨z,Orientation.Infinite.center_mem _ _⟩).2.2

omit [IsProbabilityMeasure μ] in
theorem positions (ht : l ≤ atTop) :
    PositionBound .square plane (expect μ) C c β K (fun _ _ => True) := by
  intro v hv hn x y _ _ _ r hr
  have hp (n z) := (H.fin (Orientation.box z (2*n))
    ⟨z,Orientation.Infinite.center_mem _ _⟩).1.2.2.2.2.2 v hv hn x y trivial trivial trivial hr
  have hg : Continuous (position .square plane v x y) := by
    unfold position
    simp [angle,phys,dot]
    fun_prop
  have hR : ∀ s, |position .square plane v x y s| ≤ 1 := fun _ => abs_cos_le_one _
  have hlim := hl _ hg _ hR
  refine ⟨ge_of_tendsto hlim (.of_forall fun n =>
    average_lower H.fin n hg.measurable hR fun z _ => (hp n z).1),?_⟩
  intro δ hd _
  apply le_of_tendsto hlim
  filter_upwards [(Orientation.Infinite.bulk_clear x (2 * (δ * r))).filter_mono ht] with n hbulk
  refine average_upper H.fin n hg.measurable hR fun z hz => (hp n z).2 δ hd (Or.inl ?_)
  intro u hu
  have hd' : radius x u ≤ 2 * distance .square x u := by
    rw [radius,distance,← lat_sub,← sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),← sqrt_mul (sq_nonneg _)]
    apply sqrt_le_sqrt
    rw [lattice_square]
    generalize x-u = w'
    norm_num [sq,dot,point,phys]
    nlinarith [sq_nonneg ((w'.1:ℝ)-w'.2)]
  exact le_of_mul_le_mul_left ((hbulk z hz _ hu).trans hd') (by norm_num)

end Orientation.Ext.Square.Limit
