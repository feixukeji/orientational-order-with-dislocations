import Orientation.General.Box.Mechanical.Stress
import Orientation.Free.Uniform.Korn
import Orientation.Periodic.Finite

/-! A small vector load plus a linear functional with integral phase on
lattice slips. Only the former is charged directly to the modular cost. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Mechanical

inductive Box : Domain → Prop
  | free {n : ℕ} (hn : 0 < n) : Box (.free n)
  | periodic {n : ℕ} (hn : 0 < n) : Box (.periodic n)

variable {g : Geometry} {D : Domain} {X : Field} {C β ε M B : ℝ}

def disp (g : Geometry) (s : Config) (x : T) := phys g (s.1 x)
def lattice (g : Geometry) (m : Bond → T) : Field := fun e => point g (m e)
def draw (g : Geometry) (D : Domain) := install g D 0

lemma lattice_closed {m : Bond → T}
    (hm : ∀ x ∈ cells D, ∀ i ∈ triangles g, circuit (m ∘ rep D) x i = 0) :
    Closed g D (lattice g m) := by
  intro x hx i hi
  rw [← point_zero g,← hm x hx i hi]
  simp only [circuit,Function.comp_apply,lattice]
  split_ifs <;> simp [point_add,point_sub]

lemma draw_closed (hD : Box D) (p : Draw g D) :
    Closed g D (inc (disp g (draw g D p))) := by
  have he : inc (disp g (draw g D p)) ∘ rep D = inc (disp g (draw g D p)) := by
    cases hD with
    | free => rfl
    | @periodic n hn =>
      have hu := (Periodic.installed g p).1
      have hv : Periodic.Torus n (disp g (draw g (.periodic n) p)) :=
        fun x z => congrArg (phys g) (hu x z)
      funext e
      exact (Periodic.torus_inc hv e.2).red_eq e.1
  intro x _ i _
  rw [he,circuit_inc]

lemma angle_eq (hD : Box D) (g : Geometry) (s : Config) :
    angle g D s = spin g D (raw g s) := by cases hD <;> rfl

lemma norm_nonneg (g : Geometry) (D : Domain) (F : Field) : 0 ≤ normSq g D F :=
  sum_nonneg fun _ _ => sq_nonneg' _

lemma ext_nonneg (g : Geometry) (D : Domain) (F : Field) : 0 ≤ extSq g D F :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma stress_nonneg (g : Geometry) (D : Domain) (s : Bond → ℝ) : 0 ≤ stressSq g D s :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma norm_scale (g : Geometry) (D : Domain) (F : Field) (t : ℝ) :
    normSq g D (t • F) = t^2 * normSq g D F := by
  rw [normSq,normSq,mul_sum]
  exact sum_congr rfl fun _ _ => by simp [sq,dot]; ring

lemma norm_sub (g : Geometry) (D : Domain) (F H : Field) :
    normSq g D (F-H) ≤ 2*normSq g D F + 2*normSq g D H := by
  rw [normSq,normSq,normSq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have h := sq_nonneg' (F e + H e)
  simp [sq,dot] at h ⊢
  linarith

lemma vec_sq (g : Geometry) (i : Dir) (hi : i ∈ dirs g) : sq (vector g i) ≤ 2 := by
  cases g
  · fin_cases i <;> norm_num [dirs] at hi <;>
      norm_num [vector,point,phys,cart,a,b,sq,dot] <;>
      nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · fin_cases i <;> norm_num [sq,dot]

lemma norm_stress (hD : Box D) (g : Geometry) (s : Bond → ℝ) :
    normSq g D (stressField g s) ≤ 2 * stressSq g D s := by
  rw [normSq,stressSq,mul_sum]
  refine sum_le_sum fun e he => ?_
  have hi : e.2 ∈ dirs g := by
    cases hD
    · exact ((Free.active_iff e).mp he).2.1
    · exact (mem_product.mp he).2
  have ht := mul_le_mul_of_nonneg_right (vec_sq g e.2 hi) (sq_nonneg (s e))
  apply le_trans _ ht
  exact le_of_eq (by simp [sq,stressField,dot]; ring)

lemma work_sub (g : Geometry) (D : Domain) (F H X : Field) :
    work g D (F-H) X = work g D F X - work g D H X := by
  simp only [work,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp [dot]; ring

lemma work_scale (g : Geometry) (D : Domain) (F X : Field) (t : ℝ) :
    work g D (t • F) X = t * work g D F X := by
  rw [work,work,mul_sum]
  exact sum_congr rfl fun _ _ => by simp [dot]; ring

lemma stress_distortion (g : Geometry) (D : Domain) (s : Bond → ℝ) (u : Config) :
    work g D (stressField g s) (raw g u) =
      ∑ e ∈ bonds g D, s e * dot (vector g e.2) (distortion g D u e) := by
  rw [stress_work]
  exact sum_congr rfl fun _ _ => by congr 1; simp [distortion,R,J,dot]; ring

def IntegralTest (g : Geometry) (P : Field →ₗ[ℝ] ℝ) :=
  ∀ m : Bond → T, ∃ k : ℤ, P (lattice g m) = k * (2*π)

lemma integral_zero (g : Geometry) : IntegralTest g 0 := fun _ => ⟨0,by simp⟩

theorem decompose (hD : Box D) (F : Field) (P : Field →ₗ[ℝ] ℝ) (hp : IntegralTest g P)
    (hm : 0 ≤ M)
    (hφ : ∀ X, Closed g D X → (work g D F X + P X)^2 ≤ M * extSq g D X) :
    ∃ (s : Bond → ℝ) (G : Field), stressSq g D s ≤ M ∧
      normSq g D G ≤ 4*M + 2*normSq g D F ∧ ClosedTest g D G ∧
      ∀ p : Draw g D, let u := draw g D p
        modularPhase g D s G u = work g D F (raw g u) + P (inc (disp g u)) := by
  obtain ⟨s,hs,h⟩ := stress_representation (g := g) (D := D) (workL g D F + P) hm hφ
  let G := stressField g s - F
  have he (X : Field) (hx : Closed g D X) : work g D G X = P X := by
    rw [show G = stressField g s - F from rfl,work_sub,h X hx]
    change work g D F X + P X - _ = _
    abel
  refine ⟨s,G,hs,?_,?_,?_⟩
  · apply (norm_sub g D (stressField g s) F).trans
    linarith only [hs,norm_stress hD g s]
  · intro m hclosed
    obtain ⟨k,hk⟩ := hp m
    exact ⟨k,(he _ (lattice_closed hclosed)).trans hk⟩
  · intro p u
    have hh : raw g u = inc (disp g u) - lattice g u.2 := rfl
    have h₁ : work g D G (raw g u) = P (inc (disp g u)) - work g D G (lattice g u.2) := by
      change workL g D G (raw g u) = _
      rw [hh,map_sub]
      exact congrArg (· - work g D G (lattice g u.2)) (he _ (draw_closed hD p))
    rw [show G = stressField g s - F from rfl,work_sub,stress_distortion] at h₁
    change (∑ e ∈ bonds g D, s e * dot (vector g e.2) (distortion g D u e)) +
      work g D G (lattice g u.2) = _
    unfold G
    linarith only [h₁]

lemma compare_cost (s : Bond → ℝ) (G : Field) (hb : 0 < β) (hc : 0 < C)
    (hε : ε ≤ 1/β) (hs : stressSq g D s ≤ M) (hg : normSq g D G ≤ 4*M + 2*B) :
    C/β * stressSq g D s + ε * normSq g D G ≤ ((C+4)*M + 2*B)/β := by
  have h₁ := mul_le_mul_of_nonneg_right hε (norm_nonneg g D G)
  have h₂ := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1/β)
  have h₃ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C/β)
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

abbrev law (g : Geometry) (D : Domain) (L : Law) (w : Core) (β : ℝ) :=
  sample g D L w β 0

theorem cosine_bound {L : Law} {w : Core}
    (hD : Box D) (hb : 0 < β) (hc : 0 < C) (hε : ε ≤ 1/β)
    (hmod : ModularBound g D (law g D L w β) β C ε)
    (F : Field) (P : Field →ₗ[ℝ] ℝ) (hp : IntegralTest g P)
    (hm : 0 ≤ M) (hf : normSq g D F ≤ B)
    (hφ : ∀ X, Closed g D X → (work g D F X + P X)^2 ≤ M * extSq g D X)
    (f : Config → ℝ)
    (he : ∀ p : Draw g D, let u := draw g D p
      f u = work g D F (raw g u) + P (inc (disp g u))) :
    exp (-(((C+4)*M + 2*B)/β)) ≤ law g D L w β (fun u => cos (f u)) := by
  obtain ⟨s,G,hs,hg,hcl,heq⟩ := decompose hD F P hp hm hφ
  apply le_trans _ ((hmod s G hcl).trans_eq ?_)
  · apply exp_le_exp.mpr
    exact neg_le_neg (compare_cost s G hb hc hε hs (hg.trans (by linarith only [hf])))
  · unfold law sample
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with p
    exact congrArg (fun y => density g D L w β 0 0 0 p * cos y) ((heq p).trans (he p).symm)

end Orientation.Ext.Mechanical
