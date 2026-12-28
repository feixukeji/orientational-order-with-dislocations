import Orientation.Free.Uniform.Means

/-! Local estimates for a one-axis extension. The normal component uses
coefficients -3 and 4, the tangential component 3 and -2. The term with
double step crosses two cells, so its shear uses both cells. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Free.Grid

def reflect (p q : V) : V := (-3*p.1 + 4*q.1,3*p.2 - 2*q.2)
def combine (P Q : Col) : Col := (reflect P.1 Q.1,reflect P.2 Q.2)
def aug (n : ℕ) (P Q : Col) := (n:ℝ)^2 * strain P Q + size P + size Q

lemma reflect_self (p : V) : reflect p p = p := by ext <;> simp [reflect] <;> ring
lemma aug_nn (n : ℕ) (P Q : Col) : 0 ≤ aug n P Q :=
  add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (strain_nn P Q)) (size_nn P)) (size_nn Q)

private lemma triple (x y z : ℝ) : (3*x - 4*(y+z))^2 ≤ 64*(x^2+y^2+z^2) := by
  linarith only [two_sub (3*x) (4*(y+z)),two_sq y z,sq_nonneg x]

private lemma triple' (x y z : ℝ) : (-3*x + 2*y + 2*z)^2 ≤ 32*(x^2+y^2+z^2) := by
  linarith only [two_sub (3*x) (2*(y+z)),two_sq y z,sq_nonneg x,sq_nonneg y,sq_nonneg z]

lemma combine_size (A B : Col) : size (combine A B) ≤ 32*(size A + size B) := by
  have hh (p q : V) : sq (reflect p q) ≤ 32*(sq p + sq q) := by
    simp [sq,dot,reflect]
    linarith only [two_sq (-3*p.1) (4*q.1),two_sub (3*p.2) (2*q.2),
      sq_nonneg p.1,sq_nonneg p.2,sq_nonneg q.2]
  change sq (reflect A.1 B.1) + sq (reflect A.2 B.2) ≤ _
  unfold size
  linarith only [hh A.1 B.1,hh A.2 B.2]

private def far (A B C : Col) := C.2.1 - C.1.1 + (B.1.2-A.1.2)

private lemma far_step (A B C D : Col) :
    far A B D ^ 2 ≤ 2 * far A B C ^ 2 + 4 * (top C D ^ 2 + bot C D ^ 2) := by
  have he : far A B D = far A B C + (top C D - bot C D) := by unfold far top bot; ring
  rw [he]
  linarith only [two_sq (far A B C) (top C D - bot C D),two_sub (top C D) (bot C D)]

private lemma far_one (A B : Col) : far A B B ^ 2 ≤ 4 * strain A B := by
  have h := far_step A B A B
  change _ ≤ 2 * shear A B ^ 2 + _ at h
  unfold strain
  linarith only [h,sq_nonneg (side A),sq_nonneg (side B),sq_nonneg (shear A B)]

private lemma far_two (A B C : Col) :
    far A B C ^ 2 ≤ 8 * strain A B + 4 * strain B C := by
  have h : top B C ^ 2 + bot B C ^ 2 ≤ strain B C := by
    unfold strain
    linarith only [sq_nonneg (side B),sq_nonneg (side C),sq_nonneg (shear B C)]
  linarith only [far_step A B B C,far_one A B,h]

lemma combine_strain (A B C D F : Col) :
    strain (combine B F) (combine A C) ≤ 512 * (strain A B + strain C D + strain D F) := by
  have h₁ : bot (combine B F) (combine A C) =
      3*bot A B - 4*(bot C D + bot D F) := by simp [bot,combine,reflect]; ring
  have h₂ : top (combine B F) (combine A C) =
      3*top A B - 4*(top C D + top D F) := by simp [top,combine,reflect]; ring
  have h₃ (P Q : Col) : side (combine P Q) = 3*side P - 2*side Q := by
    simp [side,combine,reflect]; ring
  have h₄ : shear (combine B F) (combine A C) =
      -3 * far A B B + 2 * far C D F + 2 * far D F F := by
    simp [far,shear,combine,reflect]
    ring
  have h₅ : shear (combine B F) (combine A C)^2 ≤
      256 * (strain A B + strain C D + strain D F) := by
    rw [h₄]
    linarith only [triple' (far A B B) (far C D F) (far D F F),far_one A B,far_two C D F,
      far_one D F,strain_nn A B]
  have h₆ (P Q : Col) : bot P Q ^ 2 + top P Q ^ 2 + side P ^ 2 + side Q ^ 2 ≤
      strain P Q := le_add_of_nonneg_right (sq_nonneg _)
  have h₇ (P Q : Col) : side (combine P Q)^2 ≤ 64 * (side P^2 + side Q^2) := by
    rw [h₃]
    linarith only [two_sub (3*side P) (2*side Q),sq_nonneg (side P),sq_nonneg (side Q)]
  rw [strain,h₁,h₂]
  linarith only [triple (bot A B) (bot C D) (bot D F),triple (top A B) (top C D) (top D F),
    h₅,h₆ A B,h₆ C D,h₆ D F,h₇ A C,h₇ B F,sq_nonneg (side D),
    strain_nn A B,strain_nn C D,strain_nn D F]

lemma combine_aug (n : ℕ) (A B C D F : Col) :
    aug n (combine B F) (combine A C) ≤ 512 * (aug n A B + aug n C D + aug n D F) := by
  unfold aug
  linarith only [mul_le_mul_of_nonneg_left (combine_strain A B C D F) (sq_nonneg (n:ℝ)),
    combine_size B F,combine_size A C,size_nn A,size_nn B,size_nn C,size_nn D,size_nn F]

lemma strain_scale (r : ℝ) (P Q : Col) :
    strain (r • P) (r • Q) = r^2 * strain P Q := by
  simp [strain,bot,top,side,shear]
  ring

lemma size_scale (r : ℝ) (P : Col) : size (r • P) = r^2 * size P := by
  simp [size,sq,dot]
  ring

lemma strain_add (P Q A B : Col) :
    strain (P+A) (Q+B) ≤ 2 * strain P Q + 2 * strain A B := by
  have h₀ := two_sq (bot P Q) (bot A B)
  have h₁ := two_sq (top P Q) (top A B)
  have h₂ := two_sq (side P) (side A)
  have h₃ := two_sq (side Q) (side B)
  have h₄ := two_sq (shear P Q) (shear A B)
  simp only [strain,bot,top,side,shear,Prod.fst_add,Prod.snd_add] at *
  linarith only [h₀,h₁,h₂,h₃,h₄]

lemma strain_side (Q : Col) : strain 0 Q ≤ 6 * size Q := by
  simp [strain,bot,top,side,shear,size,sq,dot]
  linarith only [two_sub Q.2.2 Q.1.2,sq_nonneg Q.1.1,sq_nonneg Q.1.2,
    sq_nonneg Q.2.1,sq_nonneg Q.2.2]

lemma taper (n : ℕ) (P Q : Col) {r s : ℝ} (hr : r^2 ≤ 1) (hs : s^2 ≤ 1)
    (hd : (n:ℝ)^2 * (s-r)^2 ≤ 9) : aug n (r • P) (s • Q) ≤ 109 * aug n P Q := by
  have ht := strain_add (r • P) (r • Q) 0 ((s-r) • Q)
  rw [add_zero,sub_smul,add_sub_cancel, strain_scale] at ht
  have hq := strain_side ((s-r) • Q)
  rw [size_scale] at hq
  rw [sub_smul] at hq
  have hb : strain (r • P) (s • Q) ≤ 2 * strain P Q + 12 * (s-r)^2 * size Q := by
    linarith only [ht,hq,mul_le_mul_of_nonneg_right hr (strain_nn P Q)]
  rw [aug,aug,size_scale,size_scale]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right hd (size_nn Q),mul_le_mul_of_nonneg_right hr (size_nn P),
    mul_le_mul_of_nonneg_right hs (size_nn Q),size_nn P,size_nn Q,
    mul_nonneg (sq_nonneg (n:ℝ)) (strain_nn P Q)]

end Orientation.Ext.Free.Grid
