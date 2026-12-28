import Orientation.Square.Direction
import Orientation.Free.Waves
import Orientation.General.Spectrum

/-! For a complete diagonal pair, transfer the coefficient of its second
triangle to the boundary. Only the difference of the two coefficients
then acts on the first triangle of the second subdivision. -/
noncomputable section
open Finset
namespace Orientation.Ext.Square

def waveTest (k : V) (ξ : Pol) (p : ℂ → ℝ) (x : T) (i : Slot) : V :=
  Free.polar ξ p (Orientation.phase (dot k (point .square x + offset .square i)))

def slotSum (Λ : Region) (I : Finset Slot) (u : T → Slot → V) (s : Config) :=
  ∑ x ∈ cells (.fixed Λ), ∑ i ∈ I, dot (u x i) (charge .square s x i)

lemma amplitude_re (Λ : Region) (I : Finset Slot) (k : V) (ξ : Pol) (s : Config) :
    (amplitude .square (.fixed Λ) I k ξ s).re = slotSum Λ I (waveTest k ξ Complex.re) s := by
  simp only [amplitude,Fin.sum_univ_two,qHat,mul_sum,← sum_add_distrib,
    slotSum,Complex.re_sum,← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp [waveTest,Free.polar,coord,dot]

lemma amplitude_im (Λ : Region) (I : Finset Slot) (k : V) (ξ : Pol) (s : Config) :
    (amplitude .square (.fixed Λ) I k ξ s).im = slotSum Λ I (waveTest k ξ Complex.im) s := by
  simp only [amplitude,Fin.sum_univ_two,qHat,mul_sum,← sum_add_distrib,
    slotSum,Complex.im_sum,← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp [waveTest,Free.polar,coord,dot]

def primaryTest (I : Finset Slot) (u : T → Slot → V) (f : Face) :=
  (if 0 ∈ I then u f.1 (if f.2 then 0 else 1) else 0) +
  (if 2 ∈ I then u f.1 3 else 0) + (if 4 ∈ I then u f.1 4 else 0)

def secondaryTest (I : Finset Slot) (u : T → Slot → V) (f : Face) :=
  if 2 ∈ I ∧ f.2 then u f.1 2 - u f.1 3 else 0

private lemma charge_pair (s : Config) (x : T) :
    charge .square s x 4 = charge .square s x 0 + charge .square s x 1 ∧
    charge .square s x 4 = charge .square s x 2 + charge .square s x 3 := by
  constructor
  · change point .square (boundary s.2 x) =
      point .square (circuit s.2 x 0) + point .square (circuit s.2 x 1)
    rw [← point_add,(circuit_pair _ _).1]
  · change point .square (boundary s.2 x) =
      point .square (circuit s.2 x 2) + point .square (circuit s.2 x 3)
    rw [← point_add,(circuit_pair _ _).2]

private lemma slot_local {I : Finset Slot} (hI : I ∈ spectra .square)
    (u : T → Slot → V) (s : Config) (x : T) :
    ∑ i ∈ I, dot (u x i) (charge .square s x i) =
      (dot (primaryTest I u (x,true)) (charge .square s x 0) +
       dot (primaryTest I u (x,false)) (charge .square s x 1)) +
      (dot (secondaryTest I u (x,true)) (charge .square s x 2) +
       dot (secondaryTest I u (x,false)) (charge .square s x 3)) := by
  have hc := charge_pair s x
  have he : charge .square s x 3 =
      charge .square s x 0 + charge .square s x 1 - charge .square s x 2 := by
    rw [← hc.1,hc.2]
    abel
  simp [spectra] at hI
  rcases hI with rfl|rfl|rfl|rfl <;>
    norm_num [primaryTest,secondaryTest,sum_insert,hc.1,he,dot] <;> ring

lemma slot_phase {Λ : Region} {I : Finset Slot} (hI : I ∈ spectra .square)
    (u : T → Slot → V) (p : FixedDraw Λ) :
    slotSum Λ I u (state p) = -phase 0 (primaryTest I u) (secondaryTest I u) p := by
  rw [phase,panel_first]
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_sub,neg_sub,sub_neg_eq_add,
    panel,sum_product,slotSum]
  rw [add_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool,Fintype.sum_bool]
  exact slot_local hI u (state p) x

private lemma cart_lower (v : V) : sq v ≤ 2 * sq (cart v) := by
  have h : 2 * sq (cart v) - sq v = (v.1+v.2)^2 := by
    simp only [cart,sq,dot]
    linear_combination (v.2^2/2) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linarith [sq_nonneg (v.1+v.2)]

private lemma first_position (f g : Face) :
    sq (point .square f.1 + offset .square (if f.2 then 0 else 1) -
        (point .square g.1 + offset .square (if g.2 then 0 else 1))) ≤
      2 * sq (center f - center g) := by
  apply (cart_lower _).trans_eq
  congr 2
  obtain ⟨x,i⟩ := f
  obtain ⟨y,j⟩ := g
  cases i <;> cases j <;> ext <;>
    norm_num [center,offset,phys,point,a,b,lat,cart] <;> ring

private lemma same_position (f g : Face) (i : Slot) :
    sq (point .square f.1 + offset .square i - (point .square g.1 + offset .square i)) ≤
      18 * sq (center f - center g) := by
  rw [add_sub_add_right_eq_sub,← point_sub]
  have h := center_coefficients f g
  apply le_trans _ h
  simp [point,phys,sq,dot]
  linarith only [sq_nonneg ((height f:ℝ) - height g -
    (f.1.1 - (g.1.1:ℝ)) - (f.1.2 - (g.1.2:ℝ)))]

def waveSize (k : V) (ξ : Pol) := sq k * ∑ i, ‖ξ i‖^2

lemma waveSize_nn (k : V) (ξ : Pol) : 0 ≤ waveSize k ξ :=
  mul_nonneg (sq_nonneg' _) (sum_nonneg fun _ _ => sq_nonneg _)

private lemma wave_diff (k : V) (ξ : Pol) {p : ℂ → ℝ}
    (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) (x y : T) (i j : Slot) {R : ℝ}
    (hr : sq (point .square x + offset .square i - (point .square y + offset .square j)) ≤ R) :
    sq (waveTest k ξ p x i - waveTest k ξ p y j) ≤ waveSize k ξ * R := by
  apply (Free.polar_phase ξ p hp k _ _).trans
  rw [waveSize,mul_right_comm (sq k)]
  exact mul_le_mul_of_nonneg_left hr (waveSize_nn k ξ)

private lemma optional_sq (P : Prop) [Decidable P] (v u : V) :
    sq ((if P then v else 0) - (if P then u else 0)) ≤ sq (v-u) := by
  by_cases h : P
  · simp [h]
  · simpa [h] using sq_nonneg' (v-u)

lemma primary_lip (I : Finset Slot) (k : V) (ξ : Pol) {p : ℂ → ℝ}
    (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) (f g : Face) :
    sq (primaryTest I (waveTest k ξ p) f - primaryTest I (waveTest k ξ p) g) ≤
      116 * waveSize k ξ * sq (center f - center g) := by
  let A := fun f : Face => if (0 : Slot) ∈ I then
    waveTest k ξ p f.1 (if f.2 then 0 else 1) else 0
  let B := fun f : Face => if (2 : Slot) ∈ I then waveTest k ξ p f.1 3 else 0
  let C := fun f : Face => if (4 : Slot) ∈ I then waveTest k ξ p f.1 4 else 0
  have ha : sq (A f - A g) ≤ waveSize k ξ * (2 * sq (center f - center g)) :=
    (optional_sq _ _ _).trans (wave_diff k ξ hp _ _ _ _ (first_position f g))
  have hb : sq (B f - B g) ≤ waveSize k ξ * (18 * sq (center f - center g)) :=
    (optional_sq _ _ _).trans (wave_diff k ξ hp _ _ _ _ (same_position f g 3))
  have hc : sq (C f - C g) ≤ waveSize k ξ * (18 * sq (center f - center g)) :=
    (optional_sq _ _ _).trans (wave_diff k ξ hp _ _ _ _ (same_position f g 4))
  change sq (A f + B f + C f - (A g + B g + C g)) ≤ _
  rw [show A f + B f + C f - (A g + B g + C g) =
    (A f-A g + (B f-B g)) + (C f-C g) by abel]
  apply (sq_add_le _ _).trans
  linarith only [sq_add_le (A f-A g) (B f-B g),ha,hb,hc]

lemma secondary_cost (Λ : Region) (I : Finset Slot) (k : V) (ξ : Pol) {p : ℂ → ℝ}
    (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    siteCost Λ (secondaryTest I (waveTest k ξ p)) ≤ 4 * Λ.card * waveSize k ξ := by
  have hc : ((cells (.fixed Λ)).card : ℝ) ≤ 4 * Λ.card := by exact_mod_cast card_cells_le Λ
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (waveSize_nn k ξ))
  rw [siteCost,panel,sum_product,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [Fintype.sum_bool]
  by_cases h : (2 : Slot) ∈ I
  · simp [secondaryTest,h]
    have hr : sq (point .square x + offset .square 2 - (point .square x + offset .square 3)) ≤ 1 := by
      rw [add_sub_add_left_eq_sub]
      norm_num [offset,phys,sq,dot]
    exact (wave_diff k ξ hp _ _ _ _ hr).trans_eq (mul_one _)
  · simpa [secondaryTest,h] using waveSize_nn k ξ

theorem wave_budget (Λ : Region) (I : Finset Slot) (k : V) (ξ : Pol) {p : ℂ → ℝ}
    (hp : ∀ z u, |p z - p u| ≤ ‖z-u‖) :
    ∃ H : ℝ,
      (∀ t : ℝ, phaseBudget Λ (faceMap ∘ (t • primaryTest I (waveTest k ξ p))) (t^2*H)) ∧
      H + siteCost Λ (secondaryTest I (waveTest k ξ p)) ≤ 700 * Λ.card * waveSize k ξ := by
  have hn := waveSize_nn k ξ
  have hf : ((faces Λ).card : ℝ) ≤ 6 * Λ.card := by exact_mod_cast card_faces_le Λ
  refine ⟨(faces Λ).card * (116 * waveSize k ξ),
    scaled_lip (by positivity : 0 ≤ 116 * waveSize k ξ)
      (fun f _ g _ => primary_lip I k ξ hp f g) le_rfl,?_⟩
  linarith only [secondary_cost Λ I k ξ hp,mul_le_mul_of_nonneg_right hf hn]

end Orientation.Ext.Square
