import Orientation.Square.Boundary
import Orientation.Strain

/-! Direction-constant bond loads. Subtracting the second-triangulation
component leaves three constant loads, with a dual given by `plane`. -/
noncomputable section
open Finset
namespace Orientation.Ext.Square

def directionTest (G : Dir → V) : Test :=
  ⟨fun x => plane (G 0 + G 3) (G 1 + G 3) (G 2) (x,false),
    fun _ => G 2, fun _ => -G 3⟩

lemma direction_tri (G : Dir → V) :
    (directionTest G).tri = plane (G 0 + G 3) (G 1 + G 3) (G 2) := by
  funext f
  obtain ⟨x,i⟩ := f
  cases i
  · rfl
  · ext <;> simp [Test.tri,directionTest,plane,height] <;> ring

lemma plane_dual (A B C : V) (x : T) :
    Orientation.dual (plane A B C) (x,0) = A ∧
    Orientation.dual (plane A B C) (x,1) = B ∧
    Orientation.dual (plane A B C) (x,2) = C := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp [Orientation.dual,plane,height,a,b] <;> ring

lemma direction_dual (G : Dir → V) (e : Bond) : dual (directionTest G) e = G e.2 := by
  have ht (i : Edge) : dual (directionTest G) (bond i) = G (bond i).2 := by
    rw [dual_bond,direction_tri]
    obtain ⟨x,j⟩ := i
    obtain ⟨h₀,h₁,h₂⟩ := plane_dual (G 0 + G 3) (G 1 + G 3) (G 2) x
    fin_cases j <;> simp [h₀,h₁,h₂,route,directionTest]
  obtain ⟨x,j⟩ := e
  fin_cases j
  · exact ht (x,0)
  · exact ht (x,1)
  · simpa using ht (x-a,2)
  · simp [directionTest]

private lemma third_step (m z : ℤ) (hz : -1 ≤ z ∧ z ≤ 1) :
    (m:ℝ)^2 ≤ ((3*m-z:ℤ):ℝ)^2 := by
  have h : |m| ≤ |3*m-z| := by simp only [abs_eq_max_neg]; omega
  exact sq_le_sq.mpr (by exact_mod_cast h)

/-- The three coefficients of a plane difference have the same residue
modulo thirds. After recentering they sum to zero, and their squared sum
is twice the triangular lattice quadratic form. -/
lemma center_coefficients (f g : Face) :
    let m := f.1.1 - g.1.1
    let n := f.1.2 - g.1.2
    let z := height f - height g
    (n:ℝ)^2 + (m:ℝ)^2 + ((z:ℝ)-m-n)^2 ≤ 18 * sq (center f - center g) := by
  intro m n z
  let t : T := (3*m-z,3*n-z)
  have hz : -1 ≤ z ∧ z ≤ 1 := by unfold z height; split_ifs <;> norm_num
  have ht : lat t = (3:ℝ) • (center f - center g) := by
    dsimp [t,m,n,z]
    obtain ⟨x,i⟩ := f
    obtain ⟨y,j⟩ := g
    cases i <;> cases j <;> ext <;> simp [center,height,a,b,lat,cart] <;> ring
  have he : (3:ℝ)^2 * sq (center f - center g) =
      (t.1:ℝ)^2 + t.1 * (t.2:ℝ) + (t.2:ℝ)^2 := by
    rw [← sq_scale,← ht,lattice_square]
  have hm := third_step m z hz
  have hn := third_step n z hz
  have hr := third_step (z-m-n) z hz
  rw [show 3*(z-m-n)-z = -((3*m-z)+(3*n-z)) by ring,
    Int.cast_neg,neg_sq,Int.cast_add,Int.cast_sub (z-m),Int.cast_sub z] at hr
  unfold t at he
  dsimp only at he
  linarith only [he,hm,hn,hr]

private lemma three_squares (r s t : ℝ) :
    (r-s+t)^2 ≤ 3 * (r^2+s^2+t^2) := by
  linarith only [sq_nonneg (r+s),sq_nonneg (r-t),sq_nonneg (s+t)]

lemma plane_lipschitz {A B C : V} {K : ℝ} (ha : sq A ≤ K) (hb : sq B ≤ K) (hc : sq C ≤ K)
    (f g : Face) :
    sq (plane A B C f - plane A B C g) ≤ 54 * K * sq (center f - center g) := by
  let m := f.1.1 - g.1.1
  let n := f.1.2 - g.1.2
  let z := height f - height g
  have ht := center_coefficients f g
  change (n:ℝ)^2 + (m:ℝ)^2 + ((z:ℝ)-m-n)^2 ≤ _ at ht
  have he : plane A B C f - plane A B C g =
      (n:ℝ) • A - (m:ℝ) • B + ((z:ℝ)-m-n) • C := by
    ext <;> simp [plane,m,n,z] <;> ring
  have hs (u v w : V) : sq (u-v+w) ≤ 3 * (sq u + sq v + sq w) := by
    simp [sq,dot]
    linarith only [three_squares u.1 v.1 w.1,three_squares u.2 v.2 w.2]
  rw [he]
  apply (hs _ _ _).trans
  rw [sq_scale,sq_scale,sq_scale]
  linarith only [mul_le_mul_of_nonneg_right ht ((sq_nonneg' A).trans ha),
    mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hb (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hc (sq_nonneg ((z:ℝ)-m-n))]

lemma direction_lipschitz {G : Dir → V} {K : ℝ} (hk : ∀ i, sq (G i) ≤ K) (f g : Face) :
    sq ((directionTest G).tri f - (directionTest G).tri g) ≤
      216 * K * sq (center f - center g) := by
  have hh (i : Dir) : sq (G i + G 3) ≤ 4*K :=
    (sq_add_le _ _).trans (by linarith only [hk i,hk 3])
  have h₂ : sq (G 2) ≤ 4*K := by linarith only [hk 2,sq_nonneg' (G 2)]
  rw [direction_tri,show 216*K = 54*(4*K) by ring]
  exact plane_lipschitz (hh 0) (hh 1) h₂ _ _

lemma card_cells_le (Λ : Region) : (cells (.fixed Λ)).card ≤ 4 * Λ.card := by
  have hs (x : T) : ({x,x-a,x-b,x-a-b} : Region).card ≤ 4 := by
    repeat' apply le_trans (card_insert_le _ _) (Nat.add_le_add_right _ 1)
    simp
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun (x : T) (_ : x ∈ Λ) => hs x)).trans
  simp [mul_comm]

lemma direction_site (Λ : Region) (G : Dir → V) :
    siteCost Λ (directionTest G).other = (cells (.fixed Λ)).card * sq (G 3) := by
  rw [siteCost_other]
  simp [directionTest,sq_minus]

theorem direction_phase (Λ : Region) (G : Dir → V) {K : ℝ} (hk : ∀ i, sq (G i) ≤ K) :
    ∃ (h g : Face → V) (H : ℝ), 0 ≤ H ∧
      (∀ p : FixedDraw Λ, ∑ e ∈ active Λ, dot (G e.2) (raw .square (state p) e) =
        phase 0 h g p) ∧
      (∀ t : ℝ, phaseBudget Λ (faceMap ∘ (t • h)) (t^2*H)) ∧
      H + siteCost Λ g ≤ 1300 * Λ.card * K := by
  have hK := (sq_nonneg' _).trans (hk 3)
  refine ⟨(directionTest G).tri,(directionTest G).other,
    (faces Λ).card * (216*K),by positivity,?_,?_,?_⟩
  · intro p
    rw [phase_eq_dual]
    simp_rw [direction_dual]
  · exact scaled_lip (by positivity : 0 ≤ 216*K)
      (fun f _ g _ => direction_lipschitz hk f g) le_rfl
  · have hf : ((faces Λ).card:ℝ) ≤ 6 * Λ.card := by exact_mod_cast card_faces_le Λ
    have hc : ((cells (.fixed Λ)).card:ℝ) ≤ 4 * Λ.card := by exact_mod_cast card_cells_le Λ
    rw [direction_site]
    linarith only [mul_le_mul_of_nonneg_right hf hK,
      mul_le_mul hc (hk 3) (sq_nonneg' _) (by positivity)]

end Orientation.Ext.Square
