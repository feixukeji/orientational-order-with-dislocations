import Orientation.Periodic.Response.Coordinates

/-! The Gram form of integral windings modulo rotations identifies
the affine stress functional with a point in three real coordinates.
The three dual probes are independent of the torus size. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {ν : Dir → ℝ} {n : ℕ}

def gram (g : Geometry) (ν : Dir → ℝ) : Modes →ₗ[ℝ] Module.Dual ℝ Modes where
  toFun x :=
    { toFun := fun y => ∑ i ∈ dirs g, component g ν i x * component g ν i y
      map_add' := by intros; simp only [map_add,mul_add,sum_add_distrib]
      map_smul' := by
        intros
        simp only [map_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  map_add' := by
    intros; apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,map_add,add_mul,sum_add_distrib]
  map_smul' := by
    intros; apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,map_smul,
      RingHom.id_apply,smul_eq_mul,mul_sum,mul_assoc]

lemma gram_apply (g : Geometry) (ν : Dir → ℝ) (x y : Modes) :
    gram g ν x y = ∑ i ∈ dirs g, component g ν i x * component g ν i y := rfl

lemma gram_symm (g : Geometry) (ν : Dir → ℝ) (x y : Modes) :
    gram g ν x y = gram g ν y x := sum_congr rfl fun _ _ => mul_comm _ _

lemma gram_sq (g : Geometry) (ν : Dir → ℝ) (x : Modes) :
    gram g ν x x = ∑ i ∈ dirs g, (component g ν i x)^2 := by simp only [gram_apply,pow_two]

lemma gram_pos (hν : springOK g ν) {x : Modes} (hx : x ≠ 0) : 0 < gram g ν x x := by
  rw [gram_sq]
  refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro he
  exact hx (components_injective hν fun i hi => sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he.symm i hi))

def gramIso (hν : springOK g ν) : Modes ≃ₗ[ℝ] Module.Dual ℝ Modes :=
  LinearEquiv.ofInjectiveOfFinrankEq (gram g ν) (by
    intro x y h
    by_contra hne
    have hpos := gram_pos hν (sub_ne_zero.mpr hne)
    rw [map_sub (gram g ν),h,sub_self,LinearMap.zero_apply] at hpos
    exact lt_irrefl _ hpos) Subspace.dual_finrank_eq.symm

lemma gram_solve (hν : springOK g ν) (L : Module.Dual ℝ Modes) (x : Modes) :
    gram g ν ((gramIso hν).symm L) x = L x :=
  DFunLike.congr_fun ((gramIso hν).apply_symm_apply L) x

def probe (g : Geometry) (ν : Dir → ℝ) (x : Modes) (i : Dir) : V :=
  (component g ν i x * (√(weights g ν i) / √(sq (vector g i)))) • vector g i

lemma probe_dot (g : Geometry) (ν : Dir → ℝ) (x : Modes) (i : Dir) (u : V) :
    dot (probe g ν x i) u =
      component g ν i x * projection g (weights g ν) i u := by
  simp [probe,dot,projection]; ring

def constantTest (g : Geometry) (n : ℕ) (G : Dir → V) (X : Field) :=
  (n:ℝ)⁻¹ * ∑ e ∈ bonds g (.periodic n), dot (G e.2) (X e)

def stressFunctional (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (X : Field) : Module.Dual ℝ Modes where
  toFun x := constantTest g n (probe g ν x) X
  map_add' x y := by simp only [constantTest,probe_dot,map_add,add_mul,sum_add_distrib,mul_add]
  map_smul' r x := by
    simp only [constantTest,probe_dot,map_smul,smul_eq_mul,RingHom.id_apply,mul_assoc,← mul_sum]
    ring

def responsePoint (hν : springOK g ν) (p : Sample g n) : Modes :=
  (gramIso hν).symm (stressFunctional g n ν (proj g n p))

lemma point_pair (hν : springOK g ν) (p : Sample g n) (x : Modes) :
    gram g ν (responsePoint hν p) x = constantTest g n (probe g ν x) (proj g n p) :=
  gram_solve hν _ _

def dualMode (hν : springOK g ν) (j : Fin 3) : Modes :=
  (gramIso hν).symm ((2*π) • (LinearMap.proj j : Module.Dual ℝ Modes))

def dualStress (hν : springOK g ν) (j : Fin 3) := probe g ν (dualMode hν j)

lemma dual_pair (hν : springOK g ν) (j : Fin 3) (x : Modes) :
    gram g ν (dualMode hν j) x = 2*π*x j := gram_solve hν _ _

lemma dual_test (hν : springOK g ν) (j : Fin 3) (p : Sample g n) :
    constantTest g n (dualStress hν j) (proj g n p) = 2*π * responsePoint hν p j := by
  rw [dualStress,← point_pair hν,gram_symm,dual_pair]

/-- The admissibility conditions for constant-stress phase estimates. -/
def DualStress (g : Geometry) (ν : Dir → ℝ) (G : Dir → V) : Prop :=
  (∃ F : Strain, ∀ i u, dot (G i) u =
    projection g (weights g ν) i (affine g F i) * projection g (weights g ν) i u) ∧
  (∑ i ∈ dirs g, dot (G i) (J (vector g i))) = 0 ∧
  ∀ n : ℕ, 0 < n → ∀ Y : Bond → T, Repeats n Y → Closed g Y →
    ∃ k : ℤ, constantTest g n G (fun e => point g (Y e)) = 2*π*k

lemma test_winding (hn : 0 < n) (ν : Dir → ℝ) {Y : Bond → T}
    (hr : Repeats n Y) (hc : Closed g Y) :
    ∃ m : Indices, ∀ x : Modes,
      constantTest g n (probe g ν x) (fun e => point g (Y e)) = gram g ν x (asReal m) := by
  obtain ⟨t,ht⟩ := winding_exists hc hr
  obtain ⟨u,hu,_,he⟩ := slip_split hn ht
  obtain ⟨m,r,hm⟩ := all_integer_modes g t
  refine ⟨m,fun x => ?_⟩
  have hi (i) (hi : i ∈ dirs g) :
      (n:ℝ)⁻¹ * ∑ y ∈ box n, dot (probe g ν x i) (point g (Y (y,i))) =
        component g ν i x * component g ν i (asReal m) := by
    have hh (y) : dot (probe g ν x i) (point g (Y (y,i))) =
        dot (probe g ν x i) (inc u (y,i)) + (n:ℝ)⁻¹ *
          (component g ν i x * component g ν i (asReal m)) := by
      rw [he y i hi,hm]
      have ha (v w z : V) : dot v (w+(n:ℝ)⁻¹ • z) = dot v w + (n:ℝ)⁻¹ * dot v z := by
        simp [dot]; ring
      rw [ha,probe_dot g ν x i (_ + _)]
      change _ + _ * (_ * projection g _ i (_ + r • J (vector g i))) = _
      rw [project_turn]
      rfl
    simp_rw [hh]
    rw [sum_add_distrib,sum_dot_inc hn hu,zero_add,sum_const,nsmul_eq_mul,card_box,Nat.cast_pow]
    field_simp
  rw [constantTest,bonds,sum_product,sum_comm,mul_sum,gram_apply]
  exact sum_congr rfl hi

theorem dualStress_ok (hν : springOK g ν) (j : Fin 3) :
    DualStress g ν (dualStress hν j) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨F,hF⟩ := cell_affine g (dualMode hν j)
    refine ⟨F,fun i u => ?_⟩
    rw [dualStress,probe_dot]
    change projection g _ _ (cellMap g _ (step i)) * _ = _
    rw [hF]; rfl
  · exact sum_eq_zero fun i _ => by simp [dualStress,probe,J,dot]; ring
  · intro n hn Y hr hc
    obtain ⟨m,hm⟩ := test_winding hn ν hr hc
    exact ⟨m j,(hm _).trans (dual_pair hν j _)⟩

def bareBound (g : Geometry) (ν : Dir → ℝ) :=
  1 + ∑ i ∈ dirs g, weights g ν i * sq (vector g i)

lemma bareBound_pos (hν : springOK g ν) : 0 < bareBound g ν :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ =>
    mul_nonneg (weight_pos hν i).le (sq_nonneg' _))

lemma component_bound (hν : springOK g ν) (F : Strain) (x : Modes)
    (hx : ∀ i, projection g (weights g ν) i (affine g F i) = component g ν i x) :
    gram g ν x x ≤ bareBound g ν * symSq F := by
  rw [gram_sq,bareBound,add_mul,sum_mul]
  refine le_add_of_nonneg_of_le (mul_nonneg zero_le_one (sym_nonneg F)) (sum_le_sum ?_)
  intro i _
  have hp := vector_sq_pos g i
  have hw := weight_pos hν i
  rw [← hx,projection,div_pow,mul_pow,sq_sqrt hw.le,sq_sqrt hp.le,div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (Square.action_sq F (vector g i)) hw.le).trans_eq (by ring)

lemma response_work (hν : springOK g ν) (hn : 0 < n) (F : Strain) (p : Sample g n) :
    drawWork g n ν F p ^ 2 ≤
      (n:ℝ)^2 * (gram g ν (responsePoint hν p) (responsePoint hν p) * (bareBound g ν * symSq F)) := by
  obtain ⟨x,r,hr⟩ := all_real_modes g F
  have hx (i) : projection g (weights g ν) i (affine g F i) = component g ν i x := by
    rw [hr,project_turn]; rfl
  let y := responsePoint hν p
  have hw : drawWork g n ν F p = (n:ℝ) * gram g ν y x := by
    rw [point_pair,constantTest,← mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul]
    change (∑ e ∈ bonds g (.periodic n), projection g (weights g ν) e.2 (affine g F e.2) *
      projection g (weights g ν) e.2 (proj g n p e)) = _
    simp only [hx,probe_dot]
  rw [hw,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hcs : gram g ν y x ^ 2 ≤ gram g ν y y * gram g ν x x := by
    rw [gram_apply,gram_sq,gram_sq]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  exact hcs.trans (mul_le_mul_of_nonneg_left (component_bound hν F x hx)
    (by rw [gram_sq]; exact sum_nonneg fun _ _ => sq_nonneg _))

end Orientation.Ext.Periodic
