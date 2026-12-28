import Orientation.Free.Uniform.Green

/-! Cartesian coordinates on the grid. The two normal strains on each
pair of opposite edges and one shear determine a cell modulo rotation. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Free
namespace Grid

abbrev Map := ℤ → ℤ → V
abbrev Col := V × V
abbrev I (n : ℕ) := Finset.Ico (0:ℤ) n
abbrev L (n : ℕ) := I (n+1)
def col (u : Map) (i j : ℤ) : Col := (u i j,u i (j+1))
def flip (u : Map) : Map := fun i j => (u j i).swap

def dx (u : Map) (i j : ℤ) := (u (i+1) j).1 - (u i j).1
def mixed (u : Map) (i j : ℤ) :=
  (u i (j+1)).1 - (u i j).1 + ((u (i+1) j).2 - (u i j).2)

def bot (P Q : Col) := Q.1.1 - P.1.1
def top (P Q : Col) := Q.2.1 - P.2.1
def side (P : Col) := P.2.2 - P.1.2
def shear (P Q : Col) := P.2.1 - P.1.1 + (Q.1.2 - P.1.2)
def strain (P Q : Col) :=
  bot P Q ^ 2 + top P Q ^ 2 + side P ^ 2 + side Q ^ 2 + shear P Q ^ 2
def size (P : Col) := sq P.1 + sq P.2
def full (P Q : Col) :=
  sq (Q.1-P.1) + sq (Q.2-P.2) + sq (P.2-P.1) + sq (Q.2-Q.1)
def tile (u : Map) (i j : ℤ) := strain (col u i j) (col u (i+1) j)
def energy (n : ℕ) (u : Map) := ∑ i ∈ I n, ∑ j ∈ I n, tile u i j
def mass (n : ℕ) (u : Map) := ∑ i ∈ L n, ∑ j ∈ L n, sq (u i j)
def grad (n : ℕ) (u : Map) :=
  ∑ i ∈ I n, ∑ j ∈ I n, full (col u i j) (col u (i+1) j)

variable {n : ℕ}

lemma strain_nn (P Q : Col) : 0 ≤ strain P Q := by unfold strain; positivity
lemma size_nn (P : Col) : 0 ≤ size P := add_nonneg (sq_nonneg' _) (sq_nonneg' _)
lemma full_nn (P Q : Col) : 0 ≤ full P Q :=
  add_nonneg (add_nonneg (add_nonneg (sq_nonneg' _) (sq_nonneg' _))
    (sq_nonneg' _)) (sq_nonneg' _)
lemma energy_nn (n : ℕ) (u : Map) : 0 ≤ energy n u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => strain_nn _ _
lemma mass_nn (n : ℕ) (u : Map) : 0 ≤ mass n u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg' _

lemma tile_eq (u : Map) (i j : ℤ) :
    tile u i j = dx u i j^2 + dx u i (j+1)^2 +
      dx (flip u) j i^2 + dx (flip u) j (i+1)^2 + mixed u i j^2 := rfl

@[simp] lemma flip_twice (u : Map) : flip (flip u) = u := rfl
lemma tile_flip (u : Map) (i j : ℤ) : tile (flip u) j i = tile u i j := by
  simp [tile_eq,mixed,flip,dx]
  ring
lemma energy_flip (n : ℕ) (u : Map) : energy n (flip u) = energy n u := by
  rw [energy,sum_comm,energy]
  simp_rw [tile_flip]

lemma mixed_bound (n : ℕ) (u : Map) :
    ∑ i ∈ I n, ∑ j ∈ I n, mixed u i j ^ 2 ≤ energy n u := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [tile_eq]
  exact le_add_of_nonneg_left (by positivity)

lemma sum_inj {α β : Type} [DecidableEq β] {A : Finset α} {B : Finset β}
    (f : α → β) (hf : Function.Injective f) (hm : ∀ x ∈ A, f x ∈ B)
    (w : β → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ i ∈ A, w (f i) ≤ ∑ i ∈ B, w i := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun i _ _ => hw i)

lemma cover_sum {α : Type} [DecidableEq α] {A B C : Finset α}
    (h : A ⊆ B ∪ C) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ A, f i ≤ ∑ i ∈ B, f i + ∑ i ∈ C, f i := by
  apply (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hf i)).trans
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)

lemma sum_L (hn : 0 < n) (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ L n, f i ≤ ∑ i ∈ I n, (f i + f (i+1)) := by
  rw [sum_add_distrib,← sum_image (show Function.Injective (fun i : ℤ => i+1) from
    fun _ _ h => add_right_cancel h).injOn]
  apply cover_sum _ _ hf
  intro i hi
  by_cases h : i ∈ I n
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_image.mpr ⟨i-1,by simp [I,L] at hi h ⊢; omega,sub_add_cancel _ _⟩)

lemma dx_bound (hn : 0 < n) (u : Map) :
    ∑ j ∈ L n, ∑ i ∈ I n, dx u i j ^ 2 ≤ energy n u := by
  rw [sum_comm]
  refine sum_le_sum fun i _ => (sum_L hn _ (fun _ => sq_nonneg _)).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [tile_eq]
  linarith only [sq_nonneg (dx (flip u) j i),sq_nonneg (dx (flip u) j (i+1)),
    sq_nonneg (mixed u i j)]

lemma cardI (n : ℕ) : (I n).card = n := by simp [I]

lemma telescope (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (f (i+1)-f i) = f b - f a := by
  let k := (b-a).toNat
  have hk : a + k = b := by unfold k; omega
  have he : Ico a b = (range k).image (fun i : ℕ => a+i) := by
    ext i
    simp
    constructor
    · intro h
      exact ⟨(i-a).toNat,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩; omega
  rw [he,sum_image (by intro i _ j _ h; simpa using h)]
  have hh := sum_range_sub (fun i : ℕ => f (a+i)) k
  simpa [← add_assoc,hk] using hh

lemma sum_square {α : Type} (A : Finset α) (f : α → ℝ) :
    (∑ i ∈ A, f i)^2 ≤ A.card * ∑ i ∈ A, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f

lemma segment (f : ℤ → ℝ) {j : ℤ} (hj : j ∈ L n) :
    (f j-f 0)^2 ≤ (n:ℝ) * ∑ k ∈ I n, (f (k+1)-f k)^2 := by
  simp [I,L] at hj
  rw [← telescope f hj.1]
  apply (sum_square _ _).trans
  have hs : Ico (0:ℤ) j ⊆ I n := by intro i hi; simp [I] at hi ⊢; omega
  apply mul_le_mul _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  exact_mod_cast (card_le_card hs).trans (cardI _).le

end Grid
end Orientation.Ext.Free
