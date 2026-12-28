import Orientation.Square.Mapping

/-! Exact factorization of the square density on the original draw space.
The first factor uses only the descending triangulation; every bond still
has a strictly positive residual spring. -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Orientation.Ext.Square

variable {Λ : Region} {ν : Dir → ℝ} {w : Core} {w₀ d : ℝ}

private lemma atom_prod {α : Type} (D : Finset α) (m : α → T) (w : Core) (β : ℝ) :
    (if (∑ i ∈ D, w (m i)) = ⊤ then 0 else exp (-β * (∑ i ∈ D, w (m i)).toReal)) =
      ∏ i ∈ D, atom w β (m i) := by
  split
  next ht =>
    have hh : ¬ ∀ i ∈ D, w (m i) ≠ ⊤ := fun h => ENNReal.sum_ne_top.mpr h ht
    push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    exact (prod_eq_zero hi (by simp [atom,he])).symm
  next ht =>
    have hh := ENNReal.sum_ne_top.mp ht
    rw [ENNReal.toReal_sum hh,mul_sum,exp_sum]
    exact prod_congr rfl fun i hi => by simp [atom,hh i hi]

lemma first_outside (p : FixedDraw Λ) (f : Face) (hf : f ∉ faces Λ) : first p f = 0 := by
  apply matrix_inj
  rw [← charge_eq,show matrixZ 0 = 0 by rfl]
  exact inactive_curl (fill Λ 0 (triSample p)).2 (fun e he => by simp [fill,he]) f hf

lemma faces_subset_panel (Λ : Region) : faces Λ ⊆ panel Λ := by
  rintro ⟨x,c⟩ h
  refine mem_product.mpr ⟨(cell_mem x).mpr ?_,mem_univ _⟩
  cases c
  · rw [face_down] at h
    tauto
  · rw [face_up] at h
    tauto

private lemma core_factor (hw : coreOK .square w₀ w) (β : ℝ) (p : FixedDraw Λ) :
    (if coreCost .square (.fixed Λ) w (state p) = ⊤ then 0 else
      exp (-β * (coreCost .square (.fixed Λ) w (state p)).toReal)) =
      (∏ f ∈ faces Λ, atom w β (first p f)) * ∏ f ∈ panel Λ, atom w β (second p f) := by
  let D := cells (.fixed Λ) ×ˢ (univ : Finset Dir)
  let m := fun i : Bond => circuit (state p).2 i.1 i.2
  have hD : coreCost .square (.fixed Λ) w (state p) = ∑ i ∈ D, w (m i) := by
    rw [show D = _ ×ˢ _ from rfl,sum_product]
    rfl
  have hf : ∏ f ∈ faces Λ, atom w β (first p f) = ∏ f ∈ panel Λ, atom w β (first p f) :=
    prod_subset (faces_subset_panel Λ) fun f _ h => by simp [first_outside p f h,atom,hw.2.1]
  rw [hD,atom_prod,hf]
  unfold D panel
  rw [prod_product,prod_product,prod_product,← prod_mul_distrib]
  apply prod_congr rfl
  intro x _
  rw [Fin.prod_univ_four,Fintype.prod_bool,Fintype.prod_bool]
  simp [m,first,second,mul_assoc]

def spring (ν : Dir → ℝ) (i : Dir) := ν i / sq (vector .square i)

def Buffer (ν : Dir → ℝ) (d : ℝ) : Prop :=
  1 ≤ d ∧ ∀ i, 10 / d ≤ spring ν i

lemma buffer_exists (hν : ∀ i, 0 < ν i) : ∃ d, Buffer ν d := by
  have hp (i : Dir) : 0 < spring ν i := by
    apply div_pos (hν i)
    fin_cases i <;> norm_num [sq,dot]
  obtain ⟨i,_,hi⟩ := exists_min_image univ (spring ν) univ_nonempty
  let d := max 1 (10 / spring ν i)
  have hd : 1 ≤ d := le_max_left _ _
  refine ⟨d,hd,fun j => le_trans ?_ (hi j (mem_univ _))⟩
  rw [div_le_iff₀ (by linarith : 0 < d),mul_comm]
  exact (div_le_iff₀ (hp i)).mp (le_max_right _ _)

def residual (Λ : Region) (ν : Dir → ℝ) (d : ℝ) (e : Bond) :=
  √(spring ν e.2 - if e ∈ (edges Λ).image bond then 9/d else 0)

lemma residual_sq (hd : Buffer ν d) (e : Bond) :
    residual Λ ν d e ^ 2 = spring ν e.2 - (if e ∈ (edges Λ).image bond then 9/d else 0) ∧
    1/d ≤ residual Λ ν d e ^ 2 := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hh : 1/d ≤ spring ν e.2 - (if e ∈ (edges Λ).image bond then 9/d else 0) := by
    split
    · linarith only [hd.2 e.2,show 10/d = 9/d + 1/d by ring]
    · rw [sub_zero]
      exact (div_le_div_of_nonneg_right (by norm_num) hp.le).trans (hd.2 _)
  unfold residual
  rw [Real.sq_sqrt (le_trans (by positivity) hh)]
  exact ⟨rfl,hh⟩

def rest (ν : Dir → ℝ) (d : ℝ) (p : FixedDraw Λ) (e : Bond) :=
  residual Λ ν d e * extn p e

lemma rest_sub (ν : Dir → ℝ) (d : ℝ) (p q : FixedDraw Λ) (e : Bond) :
    rest ν d (p-q) e = rest ν d p e - rest ν d q e := by
  rw [rest,extn_sub,mul_sub]
  rfl

lemma spring_sq (hν : ∀ i, 0 < ν i) (p : FixedDraw Λ) (e : Bond) :
    projection .square ν e.2 (raw .square (state p) e) ^ 2 =
      spring ν e.2 * extn p e ^ 2 := by
  rw [projection,div_pow,mul_pow,Real.sq_sqrt (hν e.2).le,Real.sq_sqrt (sq_nonneg' _),
    spring,extn,P]
  ring

lemma elastic_split (hν : ∀ i, 0 < ν i) (hd : Buffer ν d) (p : FixedDraw Λ) :
    localElastic .square (.fixed Λ) (.springs ν) (raw .square (state p)) =
      (1/d) * elastic Λ 0 0 (fill Λ 0 (triSample p)) +
      (∑ e ∈ active Λ, rest ν d p e ^ 2) / 2 := by
  let E := (edges Λ).image bond
  have hs : E ⊆ active Λ := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (active_iff _ _).mpr hi
  have he : (1/d) * elastic Λ 0 0 (fill Λ 0 (triSample p)) =
      (∑ e ∈ active Λ, (if e ∈ E then 9/d else 0) * extn p e ^ 2) / 2 := by
    have hsum : ∑ e ∈ active Λ, (if e ∈ E then 9/d else 0) * extn p e ^ 2 =
        ∑ e ∈ E, (9/d) * extn p e ^ 2 := by
      simp_rw [ite_mul,zero_mul]
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    rw [hsum,sum_image bond_injective.injOn]
    have ht (e : Edge) : Orientation.P (B (fill Λ 0 (triSample p))) e =
        3 * extn p (bond e) := elong_eq _ _
    simp only [elastic,zero_mul,add_zero,ht,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [he,← add_div,← sum_add_distrib,localElastic]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [spring_sq hν,rest,mul_pow,(residual_sq hd e).1]
  unfold E
  ring

theorem density_split (hν : ∀ i, 0 < ν i) (hd : Buffer ν d)
    (hw : coreOK .square w₀ w) (β : ℝ) (p : FixedDraw Λ) :
    density .square (.fixed Λ) (.springs ν) w β 0 0 0 p =
      ((Joint.elasticFactor (β/d) (triSample p) *
        ∏ f ∈ faces Λ, atom (pushCore d w) (β/d) (Joint.charge (triSample p) f)) *
        ∏ f ∈ panel Λ, atom w β (second p f)) *
        exp (-β * (∑ e ∈ active Λ, rest ν d p e ^ 2) / 2) := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hc := core_factor hw β p
  simp_rw [charge_eq,pushCore_atom hp]
  rw [mul_assoc (Joint.elasticFactor _ _),← hc]
  change boltzmann _ _ _ _ _ _ _ (state p) = _
  simp only [boltzmann,fixed_distortion,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div,elastic_split hν hd]
  split
  · ring
  · rw [Joint.elasticFactor,← exp_add,← exp_add]
    congr 1
    ring

end Orientation.Ext.Square
