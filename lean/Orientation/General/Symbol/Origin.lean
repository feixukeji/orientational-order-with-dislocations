import Orientation.General.Symbol.Basic

/-! At trivial phases, closed modes are affine. On the rotation slice the
skew kernel of the affine energy is removed by one scalar coordinate. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Range
open Periodic (dir0 dir1 dir2)

variable {g : Geometry} {K : Kernel} {θ : V} {X : Mode}

lemma trivial_wave (ha : wave θ a = 1) (hb : wave θ b = 1) (x : T) : wave θ x = 1 := by
  rw [Periodic.axis_constant (wave θ) (fun y => by rw [wave_add,ha,mul_one])
    (fun y => by rw [wave_add,hb,mul_one]) x,wave_origin]

lemma symbol_trivial (g : Geometry) (K : Kernel) (ha : wave θ a = 1) (hb : wave θ b = 1)
    (X : Mode) : symbolForm g K θ X = symbolForm g K 0 X := by
  simp only [symbolForm,trivial_wave ha hb,wave_zero]

lemma symbol_affine (g : Geometry) (K : Kernel) (F : Strain) :
    symbolForm g K 0 (realMode (affine g F)) = modulus g K F := by
  let U : Field := fun e => affine g F e.2
  have he := energy_expand g K {0} U
  simp only [sum_singleton,energySum,U] at he
  unfold modulus stress
  rw [← he]
  simp only [symbolForm,realMode,wave_zero,mul_one,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re]

def skewMatrix : Strain :=
  Matrix.of fun i j => if i = j then 0 else if i = 0 then -1 else 1

lemma rot_symbol_zero (hk : stable g K) : symbolForm g K 0 (rotMode g) = 0 := by
  have he : (fun i => J (vector g i)) = affine g skewMatrix := by
    funext i
    ext <;> simp [affine,action,skewMatrix,J]
  rw [rotMode,he,symbol_affine]
  apply (hk.2.2.1 _).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [skewMatrix]

def partMode (p : ℂ → ℝ) (X : Mode) (i : Dir) : V := (p (X i 0),p (X i 1))

lemma part_coord (p : ℂ → ℝ) (X : Mode) (i : Dir) (l : Axis) :
    coord (partMode p X i) l = p (X i l) := by fin_cases l <;> rfl

lemma symbol_parts (g : Geometry) (K : Kernel) (X : Mode) :
    symbolForm g K 0 X = symbolForm g K 0 (realMode (partMode Complex.re X)) +
      symbolForm g K 0 (realMode (partMode Complex.im X)) := by
  simp only [symbolForm,wave_zero,mul_one,Complex.re_sum,realMode,part_coord,← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  simp [Complex.mul_re,Complex.mul_im]

private lemma extend_axes (g : Geometry) (u v : V) :
    ∃ F : Strain, affine g F 0 = u ∧ affine g F 1 = v := by
  let b' := vector g 1
  let F : Strain := Matrix.of fun l j => if j = 0 then coord u l else
    (coord v l - b'.1 * coord u l) / b'.2
  have hb : b'.2 ≠ 0 := (vector1_pos g).ne'
  refine ⟨F,?_,?_⟩
  · ext <;> simp [affine,vector0,action,F,coord]
  · change action F b' = v
    ext <;> simp [action,F,coord,div_mul_cancel₀ _ hb] <;> ring

lemma tri2_of_dir3 (hi : 3 ∈ dirs g) : 2 ∈ triangles g := by
  cases g <;> simp_all [dirs,triangles]

private lemma closed_part (ha : wave θ a = 1)
    (hc : ∀ i ∈ triangles g, ∀ l, curlMode θ X i l = 0)
    (p : ℂ → ℝ) (hp : ∀ x y, p (x+y) = p x + p y) :
    ∃ F : Strain, ∀ i ∈ dirs g, partMode p X i = affine g F i := by
  obtain ⟨F,h₀,h₁⟩ := extend_axes g (partMode p X 0) (partMode p X 1)
  refine ⟨F,?_⟩
  intro i hi
  fin_cases i
  · exact h₀.symm
  · exact h₁.symm
  · have hx (l : Axis) : X 1 l = X 0 l + X 2 l := by
      have h := hc 0 (tri0 _) l
      rw [curl0,ha,one_mul,sub_eq_zero] at h
      exact h.symm
    have h : partMode p X 2 = partMode p X 1 - partMode p X 0 := by
      ext <;> simp [partMode,hx,hp]
    change partMode p X 2 = affine g F 2
    rw [h,← h₁,← h₀]
    change action F (vector g 1) - action F (vector g 0) = action F (vector g 2)
    rw [vector2]
    ext <;> simp [action] <;> ring
  · have hx (l : Axis) : X 3 l = X 0 l + X 1 l := by
      have h := hc 2 (tri2_of_dir3 hi) l
      rw [curl2,ha,one_mul,sub_eq_zero] at h
      exact h.symm
    have h : partMode p X 3 = partMode p X 0 + partMode p X 1 := by
      ext <;> simp [partMode,hx,hp]
    change partMode p X 3 = affine g F 3
    rw [h,← h₀,← h₁]
    change action F (vector g 0) + action F (vector g 1) = action F (vector g 3)
    rw [vector3]
    ext <;> simp [action] <;> ring

private lemma part_vanish (hk : stable g K) (hs : InSlice g X) (ha : wave θ a = 1)
    (hc : ∀ i ∈ triangles g, ∀ l, curlMode θ X i l = 0)
    (p : ℂ → ℝ) (hp : ∀ x y, p (x+y) = p x + p y) (hz : p 0 = 0)
    (he : symbolForm g K 0 (realMode (partMode p X)) = 0) :
    ∀ i l, p (X i l) = 0 := by
  obtain ⟨F,hF⟩ := closed_part ha hc p hp
  have hsym : ∀ i j, F i j = -F j i := by
    apply (hk.2.2.1 F).mp
    rw [← symbol_affine,← he]
    exact symbol_congr _ _ _ fun i hi => by funext l; simp only [realMode,hF i hi]
  have h₁ : F 1 0 = 0 := by
    have h := congrArg Prod.snd (hF 0 (dir0 _))
    simpa [partMode,hs.1,hz,affine,action,vector0] using h.symm
  have hf : F = 0 := by
    ext i j
    change F i j = 0
    fin_cases i <;> fin_cases j <;> norm_num <;> linarith [hsym 0 0,hsym 0 1,hsym 1 1]
  intro i l
  by_cases hi : i ∈ dirs g
  · rw [← part_coord p X i l,hF i hi,hf]
    simp [coord,affine,action]
  · simp [hs.2 i hi,hz]

theorem trivial_vanish (hk : stable g K) (hs : InSlice g X)
    (ha : wave θ a = 1) (hb : wave θ b = 1)
    (hc : ∀ i ∈ triangles g, ∀ l, curlMode θ X i l = 0)
    (he : symbolForm g K θ X = 0) : X = 0 := by
  rw [symbol_trivial g K ha hb,symbol_parts] at he
  obtain ⟨hr,hi⟩ := (add_eq_zero_iff_of_nonneg (hk.2.1 _ _) (hk.2.1 _ _)).mp he
  funext i l
  exact Complex.ext (part_vanish hk hs ha hc Complex.re (fun _ _ => rfl) rfl hr i l)
    (part_vanish hk hs ha hc Complex.im (fun _ _ => rfl) rfl hi i l)

end Orientation.Ext.Range
