import Orientation.General.Quadratic

/-! The zero-frequency block acts on all bond vectors. Its action on a
skew affine field vanishes, including the components normal to affine fields. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Range

abbrev Block := Dir → V
def zeroAct (g : Geometry) (K : Kernel) (U : Block) (i : Dir) :=
  ∑ z ∈ K.support, ∑ j ∈ dirs g, action (K.block z i j) (U j)
def pair (g : Geometry) (K : Kernel) (U W : Block) :=
  ∑ i ∈ dirs g, dot (U i) (zeroAct g K W i)

variable {g : Geometry} {K : Kernel}

lemma dot_sum {ι : Type} (A : Finset ι) (v : V) (f : ι → V) :
    dot v (∑ i ∈ A, f i) = ∑ i ∈ A, dot v (f i) := by
  simp [dot,Prod.fst_sum,Prod.snd_sum,sum_add_distrib,mul_sum]

lemma pair_nn (hk : stable g K) (U : Block) : 0 ≤ pair g K U U := by
  have h := hk.2.1 0 (fun i l => (coord (U i) l : ℂ))
  simp only [symbolForm,show wave 0 = fun _ => 1 by funext; simp [wave,dot,phase],
    mul_one,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.ofReal_re] at h
  simp only [pair,zeroAct,dot_sum]
  rw [sum_comm]
  simpa only [dot_action] using h

lemma expand_pair (g : Geometry) (K : Kernel) (U W : Block) :
    pair g K U W = ∑ᶠ z : T, ∑ i ∈ dirs g, ∑ j ∈ dirs g,
      dot (U i) (action (coeff K z i j) (W j)) := by
  simp only [pair,zeroAct,dot_sum]
  rw [sum_comm,finsum_eq_sum_of_support_subset _ (s := K.support)]
  · exact sum_congr rfl fun z hz => by simp [coeff,hz]
  · intro z hz
    by_contra hn
    exact hz (by simp [coeff,show z ∉ K.support from hn,dot,action])

lemma pair_symm (hk : stable g K) (U W : Block) : pair g K U W = pair g K W U := by
  rw [expand_pair,expand_pair,← finsum_comp_equiv (Equiv.neg T)
    (f := fun z => ∑ i ∈ dirs g, ∑ j ∈ dirs g, dot (W i) (action (coeff K z i j) (U j)))]
  congr 1
  funext z
  rw [sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [← dot_action,← dot_action,sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  rw [hk.1 z i hi j hj]
  change _ = _ * coeff K (-z) j i l m * _
  ring

lemma pair_add (g : Geometry) (K : Kernel) (U V W : Block) (t : ℝ) :
    pair g K (U + t • V) W = pair g K U W + t * pair g K V W := by
  rw [pair,pair,pair,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [dot]; ring

lemma pair_zero (hk : stable g K) (U : Block) (hu : pair g K U U = 0) (W : Block) :
    pair g K W U = 0 := by
  by_contra h
  let t := -(1 + pair g K W W) / (2 * pair g K W U)
  have hh := pair_nn hk (W + t • U)
  rw [pair_add,pair_symm hk W (W+t • U),pair_add,pair_symm hk U (W+t • U),
    pair_add,hu,pair_symm hk U W] at hh
  have he : t * (2 * pair g K W U) = -(1+pair g K W W) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
  linarith

lemma stress_skew (hk : stable g K) (F : Strain) (hf : ∀ i j, F i j = -F j i)
    (i : Dir) (hi : i ∈ dirs g) : stress g K F i = 0 := by
  have hn : pair g K (affine g F) (affine g F) = 0 := (hk.2.2.1 F).mpr hf
  let W := fun j => if j = i then stress g K F i else 0
  have hh := pair_zero hk _ hn W
  unfold pair at hh
  rw [sum_eq_single_of_mem i hi (fun j _ h => by simp [W,h,dot])] at hh
  simp only [W,↓reduceIte] at hh
  exact sq_eq_zero.mp hh

lemma stress_sub (g : Geometry) (K : Kernel) (F G : Strain) (i : Dir) :
    stress g K (F-G) i = stress g K F i - stress g K G i := by
  unfold stress convolve
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun j _ => ?_
  ext <;> simp [action,affine] <;> ring

lemma stress_mul (g : Geometry) (K : Kernel) (F : Strain) (i : Dir) (r : ℝ) :
    stress g K (r • F) i = r • stress g K F i := by
  unfold stress convolve
  simp only [smul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun j _ => ?_
  ext <;> simp [action,affine] <;> ring

theorem stress_bound (hk : stable g K) :
    ∃ M : ℝ, 0 < M ∧ ∀ F, ∀ i ∈ dirs g, sq (stress g K F i) ≤ M * symSq F := by
  let q (x : Axis → Axis → ℝ) := ∑ i ∈ dirs g, sq (stress g K (Matrix.of x) i)
  have hq : Continuous q := by
    have hs (i : Dir) : Continuous (fun x => stress g K (Matrix.of x) i) := by
      unfold stress convolve
      refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun j _ => ?_
      simp only [affine,action,Matrix.of_apply]
      fun_prop
    unfold q sq dot
    fun_prop
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Axis → Axis → ℝ) 1).exists_bound_of_continuousOn
    hq.continuousOn
  refine ⟨1+|M|,by positivity,fun F i hi => ?_⟩
  let f := fun i j => (F i j + F j i) / 2
  let G : Strain := Matrix.of f
  have he : stress g K F i = stress g K G i := by
    rw [← sub_eq_zero,← stress_sub]
    exact stress_skew hk _ (fun x y => by simp [G,f]; ring) i hi
  rw [he]
  have hn : ‖f‖^2 ≤ symSq F := by
    have hn : 0 ≤ symSq F :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [← sq_sqrt hn]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun u =>
      (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun v => ?_
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact (single_le_sum (f := fun j => f u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)).trans
      (single_le_sum (f := fun i => ∑ j, f i j ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ u))
  by_cases h : f = 0
  · have hz : stress g K G i = 0 := by
      simp [G,h,stress,convolve,affine,action]
    rw [hz,sq_zero]
    exact mul_nonneg (by positivity) ((sq_nonneg _).trans hn)
  have hp := norm_pos_iff.mpr h
  have hu := hM (‖f‖⁻¹ • f) (by simp [norm_smul,h])
  have hs : sq (stress g K (‖f‖⁻¹ • G) i) ≤ q (‖f‖⁻¹ • f) :=
    single_le_sum (f := fun j => sq (stress g K (‖f‖⁻¹ • G) j)) (fun _ _ => sq_nonneg' _) hi
  have hv := hs.trans ((le_abs_self _).trans hu)
  rw [stress_mul,show ∀ (r : ℝ) (v : V), sq (r • v) = r^2 * sq v by
      intros; simp [sq,dot]; ring,inv_pow,inv_mul_le_iff₀ (by positivity)] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left (show M ≤ 1 + |M| by linarith [le_abs_self M])
    (sq_nonneg _)).trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hn (by positivity))))

end Orientation.Ext.Range
