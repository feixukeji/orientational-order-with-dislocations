import Orientation.General.Quadratic

/-! Fourier modes, the elementary circulations, and the rotation slice. -/
noncomputable section
open Real Finset Filter Topology
namespace Orientation.Ext.Range
open Periodic (dir0 dir1 dir2)

abbrev Mode := Dir → Pol

def stretch (g : Geometry) (X : Mode) :=
  ∑ i ∈ dirs g, ‖∑ l, (coord (vector g i) l : ℂ) * X i l‖^2

def curlMode (θ : V) (X : Mode) (i : Dir) : Pol :=
  circuit (fun e j => wave θ e.1 * X e.2 j) 0 i

def modeEnergy (g : Geometry) (K : Kernel) (θ : V) (X : Mode) :=
  symbolForm g K θ X + ∑ i ∈ triangles g, ∑ l, ‖curlMode θ X i l‖^2

def realMode (U : Dir → V) : Mode := fun i l => (coord (U i) l : ℂ)

def rotMode (g : Geometry) := realMode (fun i => J (vector g i))

def InSlice (g : Geometry) (Y : Mode) : Prop :=
  Y 0 1 = 0 ∧ ∀ i, i ∉ dirs g → Y i = 0

variable {g : Geometry} {K : Kernel} {θ : V} {X Y : Mode}

lemma tri0 (g : Geometry) : 0 ∈ triangles g := by cases g <;> simp [triangles]
lemma tri1 (g : Geometry) : 1 ∈ triangles g := by cases g <;> simp [triangles]

lemma vector0 (g : Geometry) : vector g 0 = (1,0) := by
  cases g <;> simp [vector,point,phys,a,cart]

lemma vector1_pos (g : Geometry) : 0 < (vector g 1).2 := by
  cases g <;> simp [vector,point,phys,b,cart]

lemma vector2 (g : Geometry) : vector g 2 = vector g 1 - vector g 0 := by
  simp only [vector,Periodic.step0,Periodic.step1,Periodic.step2,point_sub]

lemma vector3 (g : Geometry) : vector g 3 = vector g 0 + vector g 1 := by
  simp only [vector,Periodic.step0,Periodic.step1,Periodic.step3,point_add]

lemma rot_axis (g : Geometry) : rotMode g 0 0 = 0 ∧ rotMode g 0 1 = 1 := by
  simp [rotMode,realMode,J,coord,vector0]

lemma wave_origin (θ : V) : wave θ 0 = 1 := by simp [wave,dot,phase]
lemma wave_zero (z : T) : wave 0 z = 1 := by simp [wave,dot,phase]
lemma wave_norm (θ : V) (z : T) : ‖wave θ z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
lemma wave_ne_zero (θ : V) (z : T) : wave θ z ≠ 0 :=
  Complex.exp_ne_zero _

lemma curl0 (θ : V) (X : Mode) (l : Axis) :
    curlMode θ X 0 l = X 0 l + wave θ a * X 2 l - X 1 l := by
  simp [curlMode,circuit,wave_origin]
lemma curl1 (θ : V) (X : Mode) (l : Axis) :
    curlMode θ X 1 l = wave θ a * X 1 l - wave θ b * X 0 l - wave θ a * X 2 l := by
  simp [curlMode,circuit]
lemma curl2 (θ : V) (X : Mode) (l : Axis) :
    curlMode θ X 2 l = X 0 l + wave θ a * X 1 l - X 3 l := by
  simp [curlMode,circuit,wave_origin]
lemma curl3 (θ : V) (X : Mode) (l : Axis) :
    curlMode θ X 3 l = X 3 l - wave θ b * X 0 l - X 1 l := by
  simp [curlMode,circuit,wave_origin]

lemma curl_pair (θ : V) (X : Mode) (l : Axis) :
    curlMode θ X 0 l + curlMode θ X 1 l =
      (wave θ a - 1) * X 1 l - (wave θ b - 1) * X 0 l := by
  rw [curl0,curl1]
  ring

lemma curl_add (θ : V) (X Y : Mode) (i : Dir) (l : Axis) :
    curlMode θ (X+Y) i l = curlMode θ X i l + curlMode θ Y i l := by
  fin_cases i <;> simp [curl0,curl1,curl2,curl3] <;> ring

lemma curl_scale (θ : V) (X : Mode) (r : ℂ) (i : Dir) (l : Axis) :
    curlMode θ (r • X) i l = r * curlMode θ X i l := by
  fin_cases i <;> simp [curl0,curl1,curl2,curl3] <;> ring

lemma curl_congr (h : ∀ i ∈ dirs g, X i = Y i) (θ : V) (i : Dir) (hi : i ∈ triangles g) :
    curlMode θ X i = curlMode θ Y i := by
  funext l
  cases g
  · have hh : i = 0 ∨ i = 1 := by simpa [triangles] using hi
    rcases hh with rfl|rfl <;> simp only [curl0,curl1,h _ (dir0 _),h _ (dir1 _),h _ (dir2 _)]
  · rw [show X = Y by funext j; exact h j (by simp [dirs])]

lemma modeEnergy_congr (h : ∀ i ∈ dirs g, X i = Y i) (K : Kernel) (θ : V) :
    modeEnergy g K θ X = modeEnergy g K θ Y := by
  rw [modeEnergy,modeEnergy,symbol_congr g K θ h]
  congr 1
  exact sum_congr rfl fun i hi => by rw [curl_congr h θ i hi]

lemma stretch_congr (h : ∀ i ∈ dirs g, X i = Y i) : stretch g X = stretch g Y :=
  sum_congr rfl fun i hi => by rw [h i hi]

lemma stretch_zero (g : Geometry) : stretch g 0 = 0 := by simp [stretch]

lemma stretch_rot (g : Geometry) (X : Mode) (z : ℂ) :
    stretch g (X + z • rotMode g) = stretch g X := by
  apply sum_congr rfl
  intro i _
  have he : ∑ l, (coord (vector g i) l : ℂ) * (X + z • rotMode g) i l =
      ∑ l, (coord (vector g i) l : ℂ) * X i l := by
    simp [rotMode,realMode,coord,J,Fin.sum_univ_two]
    ring
  rw [he]

lemma stretch_scale (g : Geometry) (X : Mode) (r : ℂ) :
    stretch g (r • X) = ‖r‖^2 * stretch g X := by
  rw [stretch,stretch,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ l, (coord (vector g i) l : ℂ) * (r • X) i l =
      r * ∑ l, (coord (vector g i) l : ℂ) * X i l := by
    simp only [mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm r]
  rw [he,norm_mul,mul_pow]

lemma symbol_scale (g : Geometry) (K : Kernel) (θ : V) (X : Mode) (r : ℂ) :
    symbolForm g K θ (r • X) = ‖r‖^2 * symbolForm g K θ X := by
  have he (u v : ℂ) (d : ℝ) (z : T) :
      star (r*u) * d * wave θ z * (r*v) =
      ((‖r‖^2:ℝ):ℂ) * (star u * d * wave θ z * v) := by
    rw [star_mul,Complex.sq_norm,← Complex.mul_conj,← Complex.star_def]
    ring
  simp only [symbolForm,Pi.smul_apply,smul_eq_mul,he,← mul_sum]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma modeEnergy_scale (g : Geometry) (K : Kernel) (θ : V) (X : Mode) (r : ℂ) :
    modeEnergy g K θ (r • X) = ‖r‖^2 * modeEnergy g K θ X := by
  simp only [modeEnergy,symbol_scale,curl_scale,norm_mul,mul_pow,← mul_sum,mul_add]

lemma symbol_le_mode (g : Geometry) (K : Kernel) (θ : V) (X : Mode) :
    symbolForm g K θ X ≤ modeEnergy g K θ X :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma mode_nonneg (hk : stable g K) (θ : V) (X : Mode) :
    0 ≤ modeEnergy g K θ X := (hk.2.1 θ X).trans (symbol_le_mode _ _ _ _)

lemma curl_le_mode (hk : stable g K) (θ : V) (X : Mode) (i : Dir) (hi : i ∈ triangles g)
    (l : Axis) : ‖curlMode θ X i l‖^2 ≤ modeEnergy g K θ X := by
  apply le_trans _ (le_add_of_nonneg_left (hk.2.1 θ X))
  apply le_trans _ (single_le_sum (f := fun j => ∑ k, ‖curlMode θ X j k‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hi)
  exact single_le_sum (f := fun k => ‖curlMode θ X i k‖^2) (fun _ _ => sq_nonneg _) (mem_univ l)

lemma stretch_cont (g : Geometry) : Continuous (stretch g) := by
  unfold stretch
  fun_prop

lemma symbol_cont (g : Geometry) (K : Kernel) :
    Continuous (fun p : V × Mode => symbolForm g K p.1 p.2) := by
  apply Complex.continuous_re.comp
  refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
      continuous_finsetSum _ fun m _ => ?_
  have hw : Continuous (fun p : V × Mode => wave p.1 z) := (wave_cont z).comp continuous_fst
  fun_prop

lemma curl_cont (i : Dir) (l : Axis) :
    Continuous (fun p : V × Mode => curlMode p.1 p.2 i l) := by
  have ha : Continuous (fun p : V × Mode => wave p.1 a) := (wave_cont a).comp continuous_fst
  have hb : Continuous (fun p : V × Mode => wave p.1 b) := (wave_cont b).comp continuous_fst
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,curl0,curl1,curl2,curl3]
    <;> fun_prop

end Orientation.Ext.Range
