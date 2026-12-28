import Orientation.Periodic.Fan
import Orientation.Periodic.Korn
import Orientation.Periodic.Position
import Orientation.Strain

/-! Logarithmic Green estimates on both tori. For the closed-field
estimate, the integral can use any path with the specified lifted endpoints.
The constant part costs O(r²/n²) and the periodic gradient O(log(2+r)). -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Periodic

variable {n : ℕ} {g : Geometry} {x y z : T} {p : Path} {X : Field}

private lemma signed_axis (g : Geometry) (hn : 0 < n) {u : T → ℝ} (hu : Torus n u)
    (x y : T) (h : Bool) (r : ℝ) (hr : 0 ≤ r)
    (hm : |((if h then x.1 else x.2) : ℝ) - (if h then y.1 else y.2)| ≤ 2*r)
    (hs : (if h then x.2 else x.1) = (if h then y.2 else y.1)) :
    (u x - u y)^2 ≤ 32 * log (2+r) * dirichlet g n u := by
  let i := if h then x.1 else x.2
  let j := if h then y.1 else y.2
  have hh : |(i:ℝ) - j| ≤ 2*r := by simpa [i,j,apply_ite] using hm
  rcases le_total j i with hji | hij
  · have he : ((i-j).toNat : ℤ) = i-j := Int.toNat_of_nonneg (by omega)
    have hxy : move y h (i-j).toNat = x := by
      cases h <;> ext <;> simp [move,i,j] at * <;> omega
    rw [← hxy]
    apply axis_reduced g hn hu y h hr
    rw [← Int.cast_natCast (R := ℝ),he,Int.cast_sub]
    exact (le_abs_self _).trans hh
  · have he : ((j-i).toNat : ℤ) = j-i := Int.toNat_of_nonneg (by omega)
    have hxy : move x h (j-i).toNat = y := by
      cases h <;> ext <;> simp [move,i,j] at * <;> omega
    rw [← hxy,sub_sq_comm]
    apply axis_reduced g hn hu x h hr
    rw [← Int.cast_natCast (R := ℝ),he,Int.cast_sub]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans hh)

lemma coords_sq (g : Geometry) (z : T) :
    (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ 2 * sq (point g z) := by
  cases g
  · change _ ≤ 2 * sq (lat z)
    rw [lattice_square]
    linarith [sq_nonneg ((z.1:ℝ) + z.2)]
  · simp [point,phys,sq,dot]
    nlinarith [sq_nonneg (z.1:ℝ),sq_nonneg (z.2:ℝ)]

lemma shortest_sq (hn : 0 < n) (hz : Shortest g n x y z) :
    sq (point g z) ≤ 3 * (n:ℝ)^2 := by
  let w := red n (x-y)
  have hw : w ∈ box n := red_mem hn _
  apply (hz.2 w (red_id hw)).trans
  simp [box] at hw
  have h₁ : 0 ≤ (w.1:ℝ) := by exact_mod_cast hw.1.1
  have h₂ : 0 ≤ (w.2:ℝ) := by exact_mod_cast hw.2.1
  have h₃ : (w.1:ℝ) ≤ n := by exact_mod_cast hw.1.2.le
  have h₄ : (w.2:ℝ) ≤ n := by exact_mod_cast hw.2.2.le
  have hb := pow_le_pow_left₀ h₁ h₃ 2
  have hc := pow_le_pow_left₀ h₂ h₄ 2
  cases g
  · change sq (lat w) ≤ _
    rw [lattice_square]
    linarith [mul_le_mul h₃ h₄ h₂ (Nat.cast_nonneg n)]
  · simp [point,phys,sq,dot]
    nlinarith [sq_nonneg (n:ℝ)]

theorem green (g : Geometry) (hn : 0 < n) {u : T → ℝ} (hu : Torus n u) (y z : T) :
    (u (y+z) - u y)^2 ≤ 128 * log (2+√(sq (point g z))) * dirichlet g n u := by
  let r := √(sq (point g z))
  have hr : 0 ≤ r := sqrt_nonneg _
  have hq : r^2 = sq (point g z) := sq_sqrt (sq_nonneg' _)
  have h₁ : |(z.1:ℝ)| ≤ 2*r := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith [coords_sq g z,sq_nonneg (z.2:ℝ)]
  have h₂ : |(z.2:ℝ)| ≤ 2*r := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith [coords_sq g z,sq_nonneg (z.1:ℝ)]
  let w : T := (y.1,(y+z).2)
  have ha := signed_axis g hn hu (y+z) w true r hr (by simpa [w] using h₁) rfl
  have hb := signed_axis g hn hu w y false r hr (by simpa [w] using h₂) rfl
  change _ ≤ 128 * log (2+r) * _
  linarith only [ha,hb,sq_nonneg (u (y+z) + u y - 2*u w)]

theorem shortest_green (hn : 0 < n) {u : T → ℝ} (hu : Torus n u)
    (hz : Shortest g n x y z) :
    (u x - u y)^2 ≤ 128 * log (2+√(sq (point g z))) * dirichlet g n u := by
  have he : red n (y+z) = red n x := by
    rw [add_comm,← red_add,hz.1,red_add,sub_add_cancel]
  simpa only [← hu.red_eq (y+z),he,hu.red_eq x] using green g hn hu y z

lemma gradient_green (g : Geometry) (hn : 0 < n) {u : T → V} (hu : Torus n u)
    (v : V) (y z : T) :
    (dot v (u (y+z)) - dot v (u y))^2 ≤
      128 * sq v * log (2+√(sq (point g z))) * normSq g n (inc u) := by
  let f := fun x => dot v (u x)
  have hf : Torus n f := fun x t => congrArg (dot v) (hu x t)
  have hb : dirichlet g n f ≤ sq v * normSq g n (inc u) := by
    rw [dirichlet,normSq,mul_sum]
    apply sum_le_sum
    intro e _
    rw [show inc f e = dot v (inc u e) by simp [f,inc,dot]; ring]
    exact sq_dot_le _ _
  have hl := log_lower (sqrt_nonneg (sq (point g z)))
  apply (green g hn hf y z).trans
  exact (mul_le_mul_of_nonneg_left hb (by linarith :
    0 ≤ 128 * log (2+√(sq (point g z))))).trans_eq (by ring)

lemma affine_sq (g : Geometry) (F : T →+ V) (z : T) :
    sq (F z) ≤ 2 * sq (point g z) * ∑ i ∈ dirs g, sq (F (step i)) := by
  have he : F z = (z.1:ℝ) • F a + (z.2:ℝ) • F b := by
    rw [Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,← map_zsmul,← map_zsmul,← map_add]
    congr 1
    ext <;> simp [a,b]
  have ha : sq (F a) + sq (F b) ≤ ∑ i ∈ dirs g, sq (F (step i)) := by
    have hh := sum_le_sum_of_subset_of_nonneg (s := ({0,1} : Finset Dir)) (t := dirs g)
      (f := fun i => sq (F (step i))) (by cases g <;> simp [dirs]) (fun _ _ _ => sq_nonneg' _)
    simpa using hh
  refine le_trans ?_ (mul_le_mul (coords_sq g z) ha
    (add_nonneg (sq_nonneg' _) (sq_nonneg' _)) (mul_nonneg (by norm_num) (sq_nonneg' _)))
  rw [he]
  simp [sq,dot]
  linarith only [sq_nonneg ((z.1:ℝ)*(F b).1 - z.2*(F a).1),
    sq_nonneg ((z.1:ℝ)*(F b).2 - z.2*(F a).2)]

lemma constant_green (hn : 0 < n) (hz : Shortest g n x y z) (F : T →+ V) (v : V) :
    dot v (F z) ^ 2 ≤ 128 * sq v * log (2+√(sq (point g z))) *
      ((n:ℝ)^2 * ∑ i ∈ dirs g, sq (F (step i))) := by
  have hb : 2 * sq (point g z) ≤ 128 * log (2+√(sq (point g z))) * (n:ℝ)^2 := by
    have hl := mul_le_mul_of_nonneg_right (log_lower (sqrt_nonneg (sq (point g z))))
      (sq_nonneg (n:ℝ))
    linarith only [shortest_sq hn hz,hl,sq_nonneg (n:ℝ)]
  apply (sq_dot_le _ _).trans
  have ha := (affine_sq g F z).trans
    (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg' _))
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg' v)).trans_eq (by ring)

lemma Split.integral {u : T → V} {F : T →+ V} (h : Split g X u F)
    (hp : Routes g (y+z) y p) (v : V) :
    Periodic.integral p (fun e => dot v (X e)) =
      (dot v (u (y+z)) - dot v (u y)) + dot v (F z) := by
  let f := fun x => dot v (u x + F x)
  have he : Periodic.integral p (fun e => dot v (X e)) = Periodic.integral p (inc f) := by
    unfold Periodic.integral
    congr 1
    apply List.map_congr_left
    rintro ⟨⟨x,i⟩,k⟩ hk
    have hi : i ∈ dirs g := (hp.1 _ hk).1
    simp only [h x i hi,inc,f,map_add]
    apply congrArg ((k:ℝ) * ·)
    simp [dot]; ring
  rw [he,hp.2]
  simp [f,dot]; ring

def pathLoss (g : Geometry) (z : T) (v : V) := 256 * sq v * log (2+√(sq (point g z)))

lemma pathLoss_nonneg (g : Geometry) (z : T) (v : V) : 0 ≤ pathLoss g z v :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg' _))
    (le_trans (by norm_num) (log_lower (sqrt_nonneg _)))

theorem closed_green (hn : 0 < n) (hz : Shortest g n x y z) (hp : Routes g (y+z) y p)
    (hc : Closed g X) (hr : Repeats n X) (v : V) :
    integral p (fun e => dot v (X e)) ^ 2 ≤ pathLoss g z v * normSq g n X := by
  obtain ⟨u,F,hu,_,h⟩ := split_closed hn hc hr
  rw [h.integral hp,h.norm hn hu,pathLoss]
  linarith only [gradient_green g hn hu v y z,constant_green hn hz F v,
    sq_nonneg ((dot v (u (y+z)) - dot v (u y)) - dot v (F z))]

theorem spring_green {ν : Dir → ℝ} (hν : springOK g ν) (hn : 0 < n)
    (hz : Shortest g n x y z) (hp : Routes g (y+z) y p) (hc : Closed g X)
    (hr : Repeats n X) (hs : spin g (.periodic n) X = 0) (v : V) :
    integral p (fun e => dot v (X e)) ^ 2 ≤ pathLoss g z v *
      (36 * stiffnessCost g ν * localElastic g (.periodic n) (springs g ν) X) :=
  (closed_green hn hz hp hc hr v).trans
    (mul_le_mul_of_nonneg_left (spring_korn hν hn hc hr hs) (pathLoss_nonneg _ _ _))

end Orientation.Ext.Periodic
