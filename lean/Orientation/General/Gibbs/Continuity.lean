import Orientation.General.Gibbs.Kernel

/-! Uniform domination on compact sets of exterior configurations. At zero
normalizing mass the forbidden slip arrays are unchanged in a neighborhood. -/
noncomputable section
open MeasureTheory Real Filter Topology Finset
open scoped ENNReal
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry}

variable {K : Kernel} {w₀ β R : ℝ} {w : Core} {φ : Config → ℝ} (Λ : Region)

/- The localized quadratic energy itself need not be nonnegative in a
nonzero exterior. Homogenize the entire background field, including
the external bonds in the interaction range, as well as the updated
displacements. Only the pure slip form needs to be strictly positive. -/
private lemma compact_lower {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] [TopologicalSpace Y] {B : Set Y} (hB : IsCompact B)
    (P : (X × ℝ) × Y → ℝ) (hp : Continuous P)
    (hpos : ∀ x : X, x ≠ 0 → ∀ y, 0 < P ((x,0),y))
    (hscale : ∀ (u : X × ℝ) (y : Y) (r : ℝ), P (r • u,y) = r^2 * P (u,y)) :
    ∃ c L : ℝ, 0 < c ∧ ∀ x y, y ∈ B → c * ‖x‖^2 - L ≤ P ((x,1),y) := by
  let S := Metric.sphere (0 : X × ℝ) 1 ×ˢ B
  have hs : IsCompact S := (isCompact_sphere _ _).prod hB
  let r : (X × ℝ) × Y → ℝ := fun z => z.1.2
  have hr : Continuous r := continuous_fst.snd
  obtain ⟨d,hd,hm⟩ := (hs.inter_right (isClosed_eq hr continuous_const :
      IsClosed {z | r z = 0})).exists_forall_le' hp.continuousOn (a := 0) (by
    rintro ⟨⟨x,t⟩,y⟩ ⟨⟨hx,_⟩,ht⟩
    change t = 0 at ht
    subst t
    exact hpos x (by rintro rfl; simp at hx) y)
  have hbad := hs.inter_right (isClosed_le hp (continuous_const (y := d/2)))
  obtain ⟨a,ha,hmin⟩ := hbad.exists_forall_le' (hr.pow 2).continuousOn (a := 0) (by
    intro z hz
    apply sq_pos_of_ne_zero
    intro he
    exact (half_lt_self hd).not_ge ((hm z ⟨hz.1,he⟩).trans hz.2))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hp.continuousOn
  let L := (d/2 + |M|) / a
  have hl : 0 ≤ L := by unfold L; positivity
  have hunit (z) (hz : z ∈ S) : d/2 ≤ P z + L * (r z)^2 := by
    by_cases h : P z ≤ d/2
    · have hm' := mul_le_mul_of_nonneg_left (hmin z ⟨hz,h⟩) hl
      rw [show L*a = d/2 + |M| from div_mul_cancel₀ _ ha.ne'] at hm'
      change d/2 + |M| ≤ L * (r z)^2 at hm'
      have hM' := hM z hz
      rw [Real.norm_eq_abs] at hM'
      linarith [neg_le_abs (P z),le_abs_self M]
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (mul_nonneg hl (sq_nonneg _)))
  refine ⟨d/2,L,by positivity,fun x y hy => ?_⟩
  let u : X × ℝ := (x,1)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr (by simp [u])
  have hu : ‖x‖ ≤ ‖u‖ := le_max_left _ _
  have hh := hunit (‖u‖⁻¹ • u,y) ⟨by simp [norm_smul,hn.ne'],hy⟩
  rw [hscale] at hh
  change d / 2 ≤ ‖u‖⁻¹ ^ 2 * P (u,y) + L * (‖u‖⁻¹ * 1)^2 at hh
  rw [mul_one,mul_comm L,← mul_add,inv_pow,inv_mul_eq_div] at hh
  exact sub_le_iff_le_add.mpr ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg x) hu 2) (by positivity)).trans
    ((le_div_iff₀ (by positivity)).mp hh))

lemma compact_upper (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    {S : Set Config} (hS : IsCompact S) :
    ∃ c B : ℝ, 0 < c ∧ ∀ s ∈ S, ∀ p : FixedDraw g Λ, p.2 ∈ cell Λ →
      dens g Λ K w β s p ≤ exp (B-c*‖p.1‖^2) := by
  let W := fun z : Config × Disp Λ => raw g (fill g Λ z.1 (0,z.2))
  let X (v : (ArrayAt g Λ × ℝ) × Config × Disp Λ) := v.1.2 • W v.2 - embed v.1.1
  let P := fun v => lowerEnergy g (.fixed Λ) (.quadratic K) w₀ 0 (X v) 0
  have hp : Continuous P := by
    refine lower_cont _ _ _ _ _ (X := X) (t := fun _ => 0) ?_ continuous_const
    intro e
    have hh : Continuous fun z => W z e :=
      (cont_raw g e).comp ((cont_fill g Λ).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    exact (continuous_fst.snd.smul (hh.comp continuous_snd)).sub
      ((embed_cont g Λ e).comp continuous_fst.fst)
  have hpos (x : ArrayAt g Λ) (hx : x ≠ 0) (y : Config × Disp Λ) :
      0 < P ((x,0),y) := by
    have he := strictLocal Λ hk hw.1 ((-1 : ℝ) • x) (by simpa)
    rw [embed_smul] at he
    simpa [P,X] using he
  have hscale (u : ArrayAt g Λ × ℝ) y (r : ℝ) : P (r • u,y) = r^2 * P (u,y) := by
    have he : X (r • u,y) = r • X (u,y) := by simp [X,smul_sub,embed_smul,mul_smul]
    unfold P
    rw [he]
    simpa only [mul_zero] using lower_smul g (.fixed Λ) (.quadratic K) w₀ 0 (X (u,y)) 0 r
  obtain ⟨c,B,hc,hmin⟩ := compact_lower
    (hS.prod (isCompact_closedBall (0 : Disp Λ) 1)) P hp hpos hscale
  refine ⟨β*c,β*B,by positivity,fun s hs p hz => ?_⟩
  have hl := hmin (liftSlip p.1) (s,p.2) ⟨hs,by
    rw [Metric.mem_closedBall,dist_zero_right]; exact norm_cell hz⟩
  simp only [P,X,W,fill_eq,liftSlip_norm,embed_slip s p,one_smul,sub_sub_cancel] at hl
  simp only [dens,density,boltzmann,fixed_distortion]
  split
  · exact exp_nonneg _
  next hf =>
    rw [exp_le_exp]
    unfold lowerEnergy at hl
    linarith only [mul_le_mul_of_nonneg_left hl hb.le,
      mul_le_mul_of_nonneg_left (core_lower hw hf) hb.le]

set_option maxHeartbeats 600000 in
lemma cont_num (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (hg : Continuous φ) (hR : ∀ s, |φ s| ≤ R) :
    Continuous fun s => ∫ p, dens g Λ K w β s p * φ (fill g Λ s p) ∂ref g Λ := by
  apply continuous_iff_seqContinuous.mpr
  intro a s ha
  obtain ⟨c,B,hc,H⟩ := compact_upper Λ hk hw hb ha.isCompact_insert_range
  have hi : Integrable (fun p : FixedDraw g Λ => exp (B-c*‖p.1‖^2)) (ref g Λ) := by
    rw [ref,fixed_measure]
    simpa using (slipTail ↥(active g Λ) c B 0 hc 0).comp_fst
      (volume.restrict (cell (mobile (.fixed Λ))))
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (int_num Λ hk hw hb hg.measurable hR (a n)).aestronglyMeasurable)
    (hi.mul_const R) ?_ ?_
  · intro n
    filter_upwards [ae_cell g Λ] with p hp
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (dens_nn g Λ K w β (a n) p)]
    exact mul_le_mul (H _ (Or.inr ⟨n,rfl⟩) p hp) (hR _) (abs_nonneg _) (exp_nonneg _)
  · filter_upwards with p
    have ht : Tendsto (fun n => (a n,p)) atTop (𝓝 (s,p)) := ha.prodMk_nhds tendsto_const_nhds
    exact ((cont_dens g Λ K w β).continuousAt.tendsto.comp ht).mul
      (hg.continuousAt.tendsto.comp ((cont_fill g Λ).continuousAt.tendsto.comp ht))

theorem cont_kernel (hk : stable g K) (hw : coreOK g w₀ w) (hb : 0 < β)
    (hg : Continuous φ) (hR : ∀ s, |φ s| ≤ R) :
    Continuous fun s => sample g (.fixed Λ) (.quadratic K) w β s φ := by
  have hm : Continuous (massAt g Λ K w β) := by
    change Continuous fun s => ∫ p, dens g Λ K w β s p ∂ref g Λ
    simpa only [mul_one] using cont_num Λ hk hw hb (φ := fun _ => 1) continuous_const
      (R := 1) (by simp)
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : massAt g Λ K w β s = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (dens_nn g Λ K w β s)
      (int_dens Λ hk hw hb s)).mp hs
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [near_cores g Λ w s] with y hy
    have h : massAt g Λ K w β y = 0 := by
      apply (integral_eq_zero_iff_of_nonneg (dens_nn g Λ K w β y)
        (int_dens Λ hk hw hb y)).mpr
      filter_upwards [hz] with p hp
      simp [dens_eq,weightAt,boltzmann,hy] at hp ⊢
      exact hp
    change 0 = kernel g Λ K w β y φ
    rw [kernel_eq,h,div_zero]
  · exact (cont_num Λ hk hw hb hg hR).continuousAt.div hm.continuousAt hs

end Orientation.Ext.Range.Gibbs
