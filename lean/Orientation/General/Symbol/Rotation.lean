import Orientation.General.Symbol.Origin

/-! Control of a possibly unbounded rigid rotation. The real part of
each real-coefficient interaction loses exactly half the squared phase
difference. Only products of this difference with the rotation are needed. -/
noncomputable section
open Real Finset Filter Topology
namespace Orientation.Ext.Range

lemma symbol_parallelogram (g : Geometry) (K : Kernel) (θ : V) (X Y : Mode) :
    symbolForm g K θ (X-Y) + symbolForm g K θ (X+Y) =
      2 * symbolForm g K θ X + 2 * symbolForm g K θ Y := by
  simp only [symbolForm,Complex.re_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  simp only [Pi.sub_apply,Pi.add_apply,star_sub,star_add,sub_mul,add_mul,mul_sub,mul_add,
    Complex.add_re,Complex.sub_re]
  ring

lemma symbol_sub_le {g : Geometry} {K : Kernel} (hk : stable g K) (θ : V) (X Y : Mode) :
    symbolForm g K θ (X-Y) ≤ 2 * symbolForm g K θ X + 2 * symbolForm g K θ Y := by
  rw [← symbol_parallelogram]
  exact le_add_of_nonneg_right (hk.2.1 θ _)

def defect (θ : V) (z : ℂ) (x : T) := (wave θ x - 1) * z

lemma defect_add (θ : V) (z : ℂ) (x y : T) :
    defect θ z (x+y) = defect θ z x + wave θ x * defect θ z y := by
  simp only [defect,wave_add]
  ring

lemma rot_expansion (g : Geometry) (K : Kernel) (θ : V) (z : ℂ) :
    symbolForm g K θ (z • rotMode g) - ‖z‖^2 * symbolForm g K 0 (rotMode g) =
      ∑ x ∈ K.support, ∑ i ∈ dirs g, ∑ j ∈ dirs g, ∑ l, ∑ m,
        -(‖defect θ z x‖^2 / 2) *
          (coord (J (vector g i)) l * K.block x i j l m * coord (J (vector g j)) m) := by
  rw [symbol_scale,← mul_sub]
  simp only [symbolForm,Complex.re_sum,wave_zero,mul_one,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  rw [defect,norm_mul,mul_pow,Complex.norm_sub_one_sq_eq_of_norm_eq_one (wave_norm _ _)]
  simp [rotMode,realMode,Complex.mul_re,Complex.mul_im]
  ring

lemma rot_diag (g : Geometry) (l : Axis) :
    rotMode g 2 l = rotMode g 1 l - rotMode g 0 l ∧
    rotMode g 3 l = rotMode g 0 l + rotMode g 1 l := by
  fin_cases l <;> simp [rotMode,realMode,J,coord,vector2,vector3]
  constructor <;> ring

lemma rot_curl (g : Geometry) (θ : V) (z : ℂ) (i : Dir) (l : Axis) :
    curlMode θ (z • rotMode g) i l =
      if i = 0 then defect θ z a * rotMode g 2 l
      else if i = 1 then (defect θ z a - defect θ z b) * rotMode g 0 l
      else if i = 2 then defect θ z a * rotMode g 1 l
      else -defect θ z b * rotMode g 0 l := by
  rw [curl_scale]
  fin_cases i <;> simp [curl0,curl1,curl2,curl3,defect,(rot_diag g l).1,(rot_diag g l).2] <;> ring

section
variable {θ : ℕ → V} {z : ℕ → ℂ} {u : V}

/-- Propagate control from the two generators to the entire lattice. -/
lemma defect_tendsto (ht : Tendsto θ atTop (𝓝 u))
    (ha : Tendsto (fun n => defect (θ n) (z n) a) atTop (𝓝 0))
    (hb : Tendsto (fun n => defect (θ n) (z n) b) atTop (𝓝 0)) (x : T) :
    Tendsto (fun n => defect (θ n) (z n) x) atTop (𝓝 0) := by
  let P := fun x => Tendsto (fun n => defect (θ n) (z n) x) atTop (𝓝 0)
  have step (y : T) (hy : P y) (x : T) : P (x+y) = P x := by
    have hh := ((wave_cont x).continuousAt.tendsto.comp ht).mul hy
    simp only [Function.comp_apply,mul_zero] at hh
    apply propext
    constructor
    · intro h
      simpa only [defect_add,add_sub_cancel_right,sub_zero] using h.sub hh
    · intro h
      simpa only [P,defect_add,add_zero] using h.add hh
  change P x
  rw [Periodic.axis_constant P (step a ha) (step b hb)]
  simp [P,defect,wave_origin]

lemma rot_symbol_tendsto {g : Geometry} {K : Kernel} (hk : stable g K)
    (ht : Tendsto θ atTop (𝓝 u))
    (ha : Tendsto (fun n => defect (θ n) (z n) a) atTop (𝓝 0))
    (hb : Tendsto (fun n => defect (θ n) (z n) b) atTop (𝓝 0)) :
    Tendsto (fun n => symbolForm g K (θ n) (z n • rotMode g)) atTop (𝓝 0) := by
  have he (n : ℕ) := rot_expansion g K (θ n) (z n)
  simp only [rot_symbol_zero hk,mul_zero,sub_zero] at he
  simp_rw [he]
  have hs {α : Type} (S : Finset α) (f : ℕ → α → ℝ)
      (h : ∀ i ∈ S, Tendsto (fun n => f n i) atTop (𝓝 0)) :
      Tendsto (fun n => ∑ i ∈ S, f n i) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum S h
  apply hs
  intro x _
  apply hs
  intro i _
  apply hs
  intro j _
  apply hs
  intro l _
  apply hs
  intro m _
  have hd := defect_tendsto ht ha hb x
  simpa using (((hd.norm.pow 2).div_const 2).neg.mul_const
    (coord (J (vector g i)) l * K.block x i j l m * coord (J (vector g j)) m))

lemma rot_curl_tendsto (g : Geometry)
    (ha : Tendsto (fun n => defect (θ n) (z n) a) atTop (𝓝 0))
    (hb : Tendsto (fun n => defect (θ n) (z n) b) atTop (𝓝 0))
    (i : Dir) (l : Axis) :
    Tendsto (fun n => curlMode (θ n) (z n • rotMode g) i l) atTop (𝓝 0) := by
  simp_rw [rot_curl]
  split_ifs
  · simpa using ha.mul_const (rotMode g 2 l)
  · simpa using (ha.sub hb).mul_const (rotMode g 0 l)
  · simpa using ha.mul_const (rotMode g 1 l)
  · simpa using hb.neg.mul_const (rotMode g 0 l)

end
end Orientation.Ext.Range
