import Orientation.Square.Gibbs.Kernel

/-! Uniform domination on compact sets of exterior configurations. At zero
normalizing mass the forbidden slip arrays are unchanged in a neighborhood. -/
noncomputable section
open MeasureTheory Real Filter Topology Finset
open scoped ENNReal
namespace Orientation.Ext.Square.Gibbs

variable {ν : Dir → ℝ} {w₀ β R : ℝ} {w : Core} {g : Config → ℝ} (Λ : Region)

private abbrev penalty (Λ : Region) (ν : Dir → ℝ) (w₀ : ℝ) (X : Field) :=
  lowerEnergy .square (.fixed Λ) (.springs ν) w₀ 0 X 0

private lemma penalty_sub (ν : Dir → ℝ) (hw : 0 < w₀) (X Y : Field) :
    penalty Λ ν w₀ (X-Y) ≤ 2 * penalty Λ ν w₀ X + 2 * penalty Λ ν w₀ Y := by
  have he (e : Bond) :
      projection .square ν e.2 ((X-Y) e)^2 ≤ 2 * projection .square ν e.2 (X e)^2 +
        2 * projection .square ν e.2 (Y e)^2 := by
    have hh : projection .square ν e.2 ((X-Y) e) =
        projection .square ν e.2 (X e) - projection .square ν e.2 (Y e) := by
      simp [projection,dot]
      ring
    rw [hh]
    linarith only [sq_nonneg (projection .square ν e.2 (X e) + projection .square ν e.2 (Y e))]
  have hc (x : T) (i : Dir) : w₀ * sq (circuit (X-Y) x i) ≤
      2 * (w₀ * sq (circuit X x i)) + 2 * (w₀ * sq (circuit Y x i)) := by
    rw [circuit_sub]
    have h := sq_nonneg' (circuit X x i + circuit Y x i)
    simp only [sq,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at h ⊢
    linarith only [mul_nonneg hw.le h]
  have ha := sum_le_sum (s := active Λ) fun e _ => he e
  have hb := sum_le_sum (s := cells (.fixed Λ)) fun x _ =>
    sum_le_sum (s := triangles .square) fun i _ => hc x i
  simp only [active,sum_add_distrib,← mul_sum] at ha hb
  simp only [penalty,lowerEnergy,localElastic,zero_mul,show (0:ℝ)^2 = 0 by norm_num,
    zero_div,add_zero,← mul_sum]
  linarith only [ha,hb]

lemma compact_upper (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    {S : Set Config} (hS : IsCompact S) :
    ∃ c K : ℝ, 0 < c ∧ ∀ s ∈ S, ∀ p : FixedDraw Λ, p.2 ∈ cell Λ →
      dens Λ ν w β s p ≤ exp (K-c*‖p.1‖^2) := by
  obtain ⟨c,k,hc,hmin⟩ := fixed_lower (strictLocal Λ hν hw.1) 0 0 0
  let W := fun z : Config × Disp Λ => raw .square (fill Λ z.1 (0,z.2))
  have hp : Continuous fun z => penalty Λ ν w₀ (W z) := by
    apply lower_cont _ _ _ _ _ (X := W) (t := fun _ => 0) _ continuous_const
    intro e
    exact (cont_raw e).comp ((cont_fill Λ).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  obtain ⟨K,hK⟩ := (hS.prod (isCompact_closedBall (0 : Disp Λ) 1)).exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨β*c/2,β*(K+k/2),by positivity,fun s hs p hp => ?_⟩
  let X := raw .square (fill Λ s p)
  have h₀ : (0 : Disp Λ) ∈ cell Λ := fun _ => by norm_num [unitCell]
  have hm : c * ‖p.1‖^2 - k ≤ penalty Λ ν w₀ (X - W (s,p.2)) := by
    have h := hmin (p.1,0) h₀
    have he : raw .square (fill Λ 0 (p.1,0)) = X - W (s,p.2) := by
      have hz : raw .square (install .square (.fixed Λ) 0 0) = 0 := by
        funext e
        simp [raw,inc,install,phys,point]
      have h' := embed_slip (g := .square) (Λ := Λ) 0 (p.1,0)
      change embed (liftSlip p.1) = raw .square (install .square (.fixed Λ) 0 0) -
        raw .square (fill Λ 0 (p.1,0)) at h'
      rw [hz,zero_sub] at h'
      have h'' : W (s,p.2) - X = embed (liftSlip p.1) := (embed_slip s p).symm
      rw [← neg_sub,h'',h',neg_neg]
    rw [← he]
    exact h
  have hh := hm.trans (penalty_sub Λ ν hw.1 _ _)
  have hu : penalty Λ ν w₀ (W (s,p.2)) ≤ K :=
    (le_abs_self _).trans (hK (s,p.2) ⟨hs,by
      rw [Metric.mem_closedBall,dist_zero_right]; exact norm_cell hp⟩)
  have hl : c/2 * ‖p.1‖^2 - (K+k/2) ≤ penalty Λ ν w₀ X := by linarith only [hh,hu]
  rw [dens_eq]
  simp only [weightAt,boltzmann,fixed_distortion]
  split
  · exact exp_nonneg _
  next hf =>
    rw [exp_le_exp]
    unfold penalty lowerEnergy X at hl
    linarith only [mul_le_mul_of_nonneg_left hl hb.le,
      mul_le_mul_of_nonneg_left (core_lower hw hf) hb.le]

set_option maxHeartbeats 600000 in
lemma cont_num (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (hg : Continuous g) (hR : ∀ s, |g s| ≤ R) :
    Continuous fun s => ∫ p, dens Λ ν w β s p * g (fill Λ s p) ∂ref Λ := by
  apply continuous_iff_seqContinuous.mpr
  intro a s ha
  obtain ⟨c,K,hc,H⟩ := compact_upper Λ hν hw hb ha.isCompact_insert_range
  have hi : Integrable (fun p : FixedDraw Λ => exp (K-c*‖p.1‖^2)) (ref Λ) := by
    rw [ref,fixed_measure]
    simpa using (slipTail ↥(active Λ) c K 0 hc 0).comp_fst
      (volume.restrict (cell (mobile (.fixed Λ))))
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (int_num Λ hν hw hb hg.measurable hR (a n)).aestronglyMeasurable)
    (hi.mul_const R) ?_ ?_
  · intro n
    filter_upwards [ae_cell Λ] with p hp
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (dens_nn Λ ν w β (a n) p)]
    exact mul_le_mul (H _ (Or.inr ⟨n,rfl⟩) p hp) (hR _) (abs_nonneg _) (exp_nonneg _)
  · filter_upwards with p
    have ht : Tendsto (fun n => (a n,p)) atTop (𝓝 (s,p)) := ha.prodMk_nhds tendsto_const_nhds
    exact ((cont_dens Λ ν w β).continuousAt.tendsto.comp ht).mul
      (hg.continuousAt.tendsto.comp ((cont_fill Λ).continuousAt.tendsto.comp ht))

theorem cont_kernel (hν : ∀ i, 0 < ν i) (hw : coreOK .square w₀ w) (hb : 0 < β)
    (hg : Continuous g) (hR : ∀ s, |g s| ≤ R) :
    Continuous fun s => sample .square (.fixed Λ) (.springs ν) w β s g := by
  have hm : Continuous (massAt Λ ν w β) := by
    change Continuous fun s => ∫ p, dens Λ ν w β s p ∂ref Λ
    simpa only [mul_one] using cont_num Λ hν hw hb (g := fun _ => 1) continuous_const
      (R := 1) (by simp)
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : massAt Λ ν w β s = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (dens_nn Λ ν w β s)
      (int_dens Λ hν hw hb s)).mp hs
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [near_cores Λ w s] with y hy
    have h : massAt Λ ν w β y = 0 := by
      apply (integral_eq_zero_iff_of_nonneg (dens_nn Λ ν w β y)
        (int_dens Λ hν hw hb y)).mpr
      filter_upwards [hz] with p hp
      simp [dens_eq,weightAt,boltzmann,hy] at hp ⊢
      exact hp
    change 0 = kernel Λ ν w β y g
    rw [kernel_eq,h,div_zero]
  · exact (cont_num Λ hν hw hb hg hR).continuousAt.div hm.continuousAt hs

end Orientation.Ext.Square.Gibbs
