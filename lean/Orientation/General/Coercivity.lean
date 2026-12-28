import Orientation.General.Fixed

/-! Coercivity in a finite box. In homogeneous coordinates the exterior,
the displacement cell and the imposed strain carry one common scalar. Only
the quadratic form on the hyperplane where that scalar vanishes needs a sign. -/
noncomputable section
open Real Metric
namespace Orientation.Ext

lemma uniform_lower {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
    (P : (X × ℝ) × Y → ℝ) (hp : Continuous P)
    (hpos : ∀ x : X, x ≠ 0 → ∀ y, 0 < P ((x,0),y))
    (hscale : ∀ (u : X × ℝ) (y : Y) (r : ℝ), P (r • u,y) = r^2 * P (u,y)) :
    ∃ c K : ℝ, 0 < c ∧ ∀ x y, ‖y‖ ≤ 1 → c * ‖x‖^2 - K ≤ P ((x,1),y) := by
  let S := sphere (0 : X × ℝ) 1 ×ˢ closedBall (0 : Y) 1
  have hs : IsCompact S := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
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
    have hf := hm z ⟨hz.1,he⟩
    exact (half_lt_self hd).not_ge (hf.trans hz.2))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hp.continuousOn
  let K := (d/2 + |M|) / a
  have hk : 0 ≤ K := by unfold K; positivity
  have hunit (z) (hz : z ∈ S) : d/2 ≤ P z + K * (r z)^2 := by
    by_cases h : P z ≤ d/2
    · have hm' := mul_le_mul_of_nonneg_left (hmin z ⟨hz,h⟩) hk
      rw [show K*a = d/2 + |M| from div_mul_cancel₀ _ ha.ne'] at hm'
      change d/2 + |M| ≤ K * (r z)^2 at hm'
      have hM' := hM z hz
      rw [Real.norm_eq_abs] at hM'
      linarith [neg_le_abs (P z),le_abs_self M]
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _)))
  refine ⟨d/2,K,by positivity,fun x y hy => ?_⟩
  let u : X × ℝ := (x,1)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr (by simp [u])
  have hu : ‖x‖ ≤ ‖u‖ := le_max_left _ _
  have hh := hunit (‖u‖⁻¹ • u,y) ⟨by simp [norm_smul,hn.ne'],by simpa⟩
  rw [hscale] at hh
  change d / 2 ≤ ‖u‖⁻¹ ^ 2 * P (u,y) + K * (‖u‖⁻¹ * 1)^2 at hh
  rw [mul_one,mul_comm K,← mul_add] at hh
  have h' : d/2 * ‖u‖^2 ≤ P (u,y) + K := by
    rw [inv_pow,inv_mul_eq_div] at hh
    exact (le_div_iff₀ (by positivity)).mp hh
  exact sub_le_iff_le_add.mpr ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg x) hu 2) (by positivity)).trans h')

def lowerEnergy (g : Geometry) (D : Domain) (L : Law) (w₀ : ℝ) (F : Strain)
    (X : Field) (t : ℝ) :=
  localElastic g D L X + t * work g D L F X + t^2 * bareTotal g D L F / 2 +
    ∑ x ∈ cells D, ∑ i ∈ triangles g, w₀ * sq (circuit X x i)

lemma lower_cont {α : Type} [TopologicalSpace α] (g : Geometry) (D : Domain)
    (L : Law) (w₀ : ℝ) (F : Strain) {X : α → Field} {t : α → ℝ}
    (hX : ∀ e, Continuous fun z => X z e) (ht : Continuous t) :
    Continuous fun z => lowerEnergy g D L w₀ F (X z) (t z) := by
  have hc (x : T) (i : Dir) : Continuous fun z => circuit (X z) x i := by
    unfold circuit
    split_ifs <;> fun_prop
  refine (((elastic_cont g D L hX).add (ht.mul (work_cont g D L F hX))).add
    (((ht.pow 2).mul continuous_const).div_const _)).add ?_
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.mul (((hc x i).fst.mul (hc x i).fst).add
    ((hc x i).snd.mul (hc x i).snd))

lemma dot_smul (v w : V) (r : ℝ) : dot v (r • w) = r * dot v w := by
  simp [dot]; ring

lemma projection_smul (g : Geometry) (ν : Dir → ℝ) (i : Dir) (v : V) (r : ℝ) :
    projection g ν i (r • v) = r * projection g ν i v := by
  rw [projection,dot_smul,projection]; ring

lemma elastic_smul (g : Geometry) (D : Domain) (L : Law) (X : Field) (r : ℝ) :
    localElastic g D L (r • X) = r^2 * localElastic g D L X := by
  cases L with
  | springs ν =>
    simp only [localElastic,Pi.smul_apply,projection_smul,mul_pow,← Finset.mul_sum]
    ring
  | quadratic K =>
    let Y : Field := fun e => if e ∈ bonds g D then (1/2 : ℝ) • X e else X e
    have hy : (fun e => if e ∈ bonds g D then (1/2 : ℝ) • (r • X) e else (r • X) e) =
        r • Y := by
      funext e
      simp only [Y,Pi.smul_apply]
      split
      · exact smul_comm _ _ _
      · rfl
    have hc (e : Bond) : convolve g K (r • Y) e = r • convolve g K Y e := by
      simp only [convolve,Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
      ext <;> simp [action] <;> ring
    simp only [localElastic,hy,hc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change dot (r • X e) (r • convolve g K Y e) = r ^ 2 * dot (X e) (convolve g K Y e)
    simp [dot]; ring

lemma lower_smul (g : Geometry) (D : Domain) (L : Law) (w₀ : ℝ) (F : Strain)
    (X : Field) (t r : ℝ) :
    lowerEnergy g D L w₀ F (r • X) (r*t) = r^2 * lowerEnergy g D L w₀ F X t := by
  have hw : work g D L F (r • X) = r * work g D L F X := by
    cases L <;> simp only [work,Finset.mul_sum,Pi.smul_apply,projection_smul,dot_smul]
    apply Finset.sum_congr rfl
    intros
    ring
  have hs (v : V) : sq (r • v) = r^2 * sq v := by simp [sq,dot]; ring
  rw [lowerEnergy,elastic_smul,hw,lowerEnergy,mul_add (r^2)]
  congr 1
  · ring
  · simp only [Finset.mul_sum,circuit_smul,hs,mul_left_comm w₀ (r^2)]

def StrictLocal (g : Geometry) (Λ : Region) (L : Law) (w₀ : ℝ) : Prop :=
  ∀ X : ArrayAt g Λ, X ≠ 0 → 0 < lowerEnergy g (.fixed Λ) L w₀ 0 (embed X) 0

theorem fixed_lower {g : Geometry} {Λ : Region} {L : Law} {w₀ : ℝ}
    (h : StrictLocal g Λ L w₀) (s : Config) (F : Strain) (t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Draw g (.fixed Λ), p.2 ∈ cell Λ →
      c * ‖p.1‖^2 - K ≤ lowerEnergy g (.fixed Λ) L w₀ F (raw g (install g (.fixed Λ) s p)) t := by
  let W (z : Disp Λ) := raw g (install g (.fixed Λ) s (0,z))
  let X (v : (ArrayAt g Λ × ℝ) × Disp Λ) := v.1.2 • W v.2 - embed v.1.1
  let P (v : (ArrayAt g Λ × ℝ) × Disp Λ) :=
    lowerEnergy g (.fixed Λ) L w₀ F (X v) (v.1.2*t)
  have hp : Continuous P := by
    refine lower_cont _ _ _ _ _ (X := X) (t := fun v => v.1.2*t) ?_ (by fun_prop)
    intro e
    exact (continuous_fst.snd.smul ((raw_cont g (.fixed Λ) s 0 e).comp continuous_snd)).sub
      ((embed_cont g Λ e).comp continuous_fst.fst)
  have hpos (x : ArrayAt g Λ) (hx : x ≠ 0) (z : Disp Λ) : 0 < P ((x,0),z) := by
    have he := h ((-1 : ℝ) • x) (by simpa)
    rw [embed_smul] at he
    simpa [P,X,lowerEnergy] using he
  have hscale (u : ArrayAt g Λ × ℝ) (z : Disp Λ) (r : ℝ) : P (r • u,z) = r^2 * P (u,z) := by
    have he : X (r • u,z) = r • X (u,z) := by
      simp [X,smul_sub,embed_smul,mul_smul]
    simp only [P,he,show (r • u).2 = r * u.2 from rfl,mul_assoc,lower_smul]
  obtain ⟨c,K,hc,hm⟩ := uniform_lower P hp hpos hscale
  refine ⟨c,K,hc,fun p hz => ?_⟩
  have hh := hm (liftSlip p.1) p.2 (norm_cell hz)
  simpa only [liftSlip_norm,P,X,W,embed_slip s p,one_smul,sub_sub_cancel,one_mul] using hh

end Orientation.Ext
