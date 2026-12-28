import Orientation.Free.Uniform.Cartesian

/-! Pull a physical displacement back by the transpose of the lattice
matrix. The unit-square strains are controlled by the two axis extensions
and the descending diagonal; the second diagonal remains independent. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Free

def extSq (g : Geometry) (n : ℕ) (X : Field) :=
  ∑ e ∈ active g n, dot (vector g e.2) (X e) ^ 2

namespace Grid

def pull (g : Geometry) (v : V) : V := (dot (vector g 0) v,dot (vector g 1) v)
def grid (g : Geometry) (u : T → V) : Map := fun i j => pull g (u (i,j))

lemma pull_sub (g : Geometry) (u v : V) : pull g (u-v) = pull g u - pull g v := by
  ext <;> simp [pull,dot] <;> ring

lemma pull_sq (g : Geometry) (v : V) : sq v ≤ 2 * sq (pull g v) := by
  cases g
  · have he : 2 * sq (pull .tri v) - sq v = (√3 * v.1 + v.2)^2 / 2 := by
      norm_num [pull,vector,point,phys,cart,sq,dot,a,b]
      linear_combination (v.2^2 / 2 - v.1^2 / 2) *
        Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    linarith only [he,sq_nonneg (√3 * v.1 + v.2)]
  · have he : pull .square v = v := by ext <;> simp [pull,dot]
    rw [he]; linarith [sq_nonneg' v]

def detA (g : Geometry) := (vector g 1).2

lemma detA_pos (g : Geometry) : 0 < detA g := by
  cases g <;> simp [detA,vector,point,phys,cart,b]

lemma pull_turn (g : Geometry) (x : T) :
    pull g (Periodic.turn g x) = (-x.2 * detA g,x.1 * detA g) := by
  change pull g (J (point g x)) = _
  cases g <;> ext <;> simp [pull,detA,vector,a,b,point,phys,J,dot,cart] <;> ring

def shifted (g : Geometry) (u : T → V) (t : ℝ) (x : T) :=
  u x - (t / detA g) • Periodic.turn g x

lemma pull_shift (g : Geometry) (u : T → V) (c : V) (t : ℝ) (x : T) :
    pull g (shifted g u t x) = adjust (grid g u) c t x.1 x.2 + c := by
  have hs (r : ℝ) (v : V) : pull g (r • v) = r • pull g v := by
    ext <;> simp [pull,dot] <;> ring
  rw [shifted,pull_sub,hs,pull_turn]
  have hp := detA_pos g
  ext <;> simp [adjust,grid] <;> field_simp <;> ring

lemma inc_shift (g : Geometry) (u : T → V) (t : ℝ) (e : Bond) :
    inc (shifted g u t) e = inc u e - (t / detA g) • R g e := by
  rw [← turn_inc]
  simp only [inc,shifted,smul_sub]
  abel

lemma ext_cell (g : Geometry) (u : T → V) (x : T) :
    let f := fun e : Bond => dot (vector g e.2) (inc u e)
    tile (grid g u) x.1 x.2 ≤
      4 * (f (x,0)^2 + f (x+b,0)^2 + f (x,1)^2 + f (x+a,1)^2 + f (x+a,2)^2) := by
  intro f
  have he : vector g 2 = vector g 1 - vector g 0 := by
    simp only [vector,Periodic.step0,Periodic.step1,Periodic.step2,point_sub]
  have ha (z : T) : z+a = (z.1+1,z.2) := by ext <;> simp [a]
  have hb (z : T) : z+b = (z.1,z.2+1) := by ext <;> simp [b]
  have h₀ (z : T) : dx (grid g u) z.1 z.2 = f (z,0) := by
    simp [dx,grid,pull,f,inc,ha,dot]
    ring
  have h₁ (z : T) : dx (flip (grid g u)) z.2 z.1 = f (z,1) := by
    simp [dx,grid,pull,f,inc,hb,dot,flip]
    ring
  have hm : mixed (grid g u) x.1 x.2 = f (x,0) + f (x,1) - f (x+a,2) := by
    simp [f,inc,show x+a+(b-a) = x+b by abel,he,mixed,grid,pull,dot]
    simp [ha,hb]
    ring
  have h₂ : dx (grid g u) x.1 (x.2+1) = f (x+b,0) := by simpa [b] using h₀ (x+b)
  have h₃ : dx (flip (grid g u)) x.2 (x.1+1) = f (x+a,1) := by simpa [a] using h₁ (x+a)
  rw [tile_eq,h₀ x,h₁ x,h₂,h₃,hm]
  linarith only [sq_nonneg (f (x,0) - f (x,1)),sq_nonneg (f (x,0) + f (x+a,2)),
    sq_nonneg (f (x,1) + f (x+a,2)),sq_nonneg (f (x+b,0)),sq_nonneg (f (x+a,1)),
    sq_nonneg (f (x+a,2))]

lemma energy_bound (g : Geometry) (n : ℕ) (u : T → V) :
    energy n (grid g u) ≤ 20 * extSq g n (inc u) := by
  let f := fun e : Bond => dot (vector g e.2) (inc u e) ^ 2
  have h (i : Dir) (z : T) (hm : ∀ x ∈ box n, (x+z,i) ∈ active g n) :
      ∑ x ∈ box n, f (x+z,i) ≤ extSq g n (inc u) :=
    sum_inj (fun x => (x+z,i)) (by intro x y hh; simpa using hh) hm f (fun _ => sq_nonneg _)
  have h₀ := h 0 0 (fun x hx => by simpa using (cell_edges g hx).1)
  have h₁ := h 1 0 (fun x hx => by simpa using (cell_edges g hx).2.1)
  have h₂ := h 2 a (fun x hx => (cell_edges g hx).2.2.1)
  have h₃ := h 0 b (fun x hx => (cell_edges g hx).2.2.2.1)
  have h₄ := h 1 a (fun x hx => (cell_edges g hx).2.2.2.2)
  have ht := sum_le_sum (s := box n) fun x _ => ext_cell g u x
  simp only [← mul_sum,sum_add_distrib] at ht
  rw [energy,← sum_product (f := fun x : T => tile (grid g u) x.1 x.2)]
  simp only [f,add_zero] at h₀ h₁ h₂ h₃ h₄
  change ∑ x ∈ box n, tile (grid g u) x.1 x.2 ≤ _
  linarith only [ht,h₀,h₁,h₂,h₃,h₄]

def patch (x : T) : Finset Bond :=
  {(x,0),(x+b,0),(x,1),(x+a,1),(x+a,2),(x,3)}

lemma patch_cover (g : Geometry) (n : ℕ) : active g n ⊆ (box n).biUnion patch := by
  rintro ⟨x,i⟩ hi
  rw [active_iff] at hi
  apply mem_biUnion.mpr
  fin_cases i
  · by_cases hx : x ∈ box n
    · exact ⟨x,hx,by simp [patch]⟩
    · exact ⟨x-b,by simp [vertices,box,a,b] at *; omega,by simp [patch]⟩
  · by_cases hx : x ∈ box n
    · exact ⟨x,hx,by simp [patch]⟩
    · exact ⟨x-a,by simp [vertices,box,a,b] at *; omega,by simp [patch]⟩
  · exact ⟨x-a,by simp [vertices,box,a,b] at *; omega,by simp [patch]⟩
  · exact ⟨x,by simp [vertices,box,a,b] at *; omega,by simp [patch]⟩

lemma patch_sum (A : Region) (f : Bond → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ A.biUnion patch, f e ≤ ∑ x ∈ A, ∑ e ∈ patch x, f e := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [biUnion_insert,sum_insert hx]
    exact (cover_sum Subset.rfl _ hf).trans (add_le_add_right ih _)

lemma patch_bound (g : Geometry) (u : T → V) (t : ℝ) (c : V) (x : T) :
    let v := adjust (grid g u) c t
    (∑ e ∈ patch x, sq (inc (shifted g u t) e)) ≤
      10 * full (col v x.1 x.2) (col v (x.1+1) x.2) := by
  intro v
  let w := shifted g u t
  let F := fun x : T => v x.1 x.2
  have hu (e : Bond) : sq (inc w e) ≤ 2 * sq (inc F e) := by
    apply (pull_sq g _).trans_eq
    simp only [inc,w,pull_sub,pull_shift g u c t,add_sub_add_right_eq_sub]
    rfl
  apply (sum_le_sum (s := patch x) fun e _ => hu e).trans
  rw [← mul_sum]
  have ha : x ≠ x+a := by simp [a]
  have hb : x ≠ x+b := by simp [b]
  have hf : full (col v x.1 x.2) (col v (x.1+1) x.2) =
      sq (inc F (x,0)) + sq (inc F (x+b,0)) + sq (inc F (x,1)) + sq (inc F (x+a,1)) := by
    simp [full,col,inc,F,a,b]
  have h₂ : inc F (x+a,2) = inc F (x,1) - inc F (x,0) := by
    simp [inc,show x+a+(b-a) = x+b by abel]
  have h₃ : inc F (x,3) = inc F (x,0) + inc F (x+a,1) := by simp [inc,← add_assoc]
  have hsub (r s : V) : sq (r-s) ≤ 2 * sq r + 2 * sq s := by
    simpa [sub_eq_add_neg,sq,dot] using Square.sq_add_le r (-s)
  rw [hf]
  simp [patch,ha,hb,h₂,h₃]
  linarith only [hsub (inc F (x,1)) (inc F (x,0)),Square.sq_add_le (inc F (x,0)) (inc F (x+a,1)),
    sq_nonneg' (inc F (x,1)),sq_nonneg' (inc F (x+a,1)),sq_nonneg' (inc F (x+b,0))]

lemma norm_bound (g : Geometry) (n : ℕ) (u : T → V) (c : V) (t : ℝ) :
    normSq g n (inc (shifted g u t)) ≤ 10 * grad n (adjust (grid g u) c t) := by
  apply (sum_le_sum_of_subset_of_nonneg (patch_cover g n)
    (fun _ _ _ => sq_nonneg' _)).trans
  apply (patch_sum _ _ (fun _ => sq_nonneg' _)).trans
  apply (sum_le_sum (s := box n) fun x _ => patch_bound g u t c x).trans_eq
  simp only [← mul_sum,box,sum_product,grad,I]

end Grid
end Orientation.Ext.Free
