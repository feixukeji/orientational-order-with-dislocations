import Orientation.Periodic.Response.Bound

/-! An explicit charge representative of a modular constant stress.
After eliminating each diagonal locally, the axis loads are reciprocal
vectors. Reducing the linear face test across a seam therefore changes
the phase by an integer multiple of 2π. -/
noncomputable section
open Finset Real
namespace Orientation.Ext.Periodic

variable {g : Geometry} {ν : Dir → ℝ} {n : ℕ} {G : Dir → V}

lemma stressPhase_slip (hn : 0 < n) (hG : DualStress g ν G) (p : Sample g n) :
    stressPhase g n G p =
      -constantTest g n G (fun e => point g ((fill g n p).2 e)) := by
  let U := fun x => phys g ((fill g n p).1 x)
  have hu : Torus n U := fun x z => congrArg (phys g) ((installed g p).1 x z)
  have he (e) : dot (G e.2) (proj g n p e) =
      dot (G e.2) (inc U e) - dot (G e.2) (point g ((fill g n p).2 e)) -
        theta g n p * dot (G e.2) (J (vector g e.2)) := by
    simp only [proj,distortion,raw,U,theta,R]
    simp [dot]; ring
  have h₁ : (∑ e ∈ bonds g (.periodic n), dot (G e.2) (inc U e)) = 0 := by
    rw [bonds,sum_product,sum_comm]
    exact sum_eq_zero fun i _ => sum_dot_inc hn hu i (G i)
  have h₂ : (∑ e ∈ bonds g (.periodic n), dot (G e.2) (J (vector g e.2))) = 0 := by
    rw [bonds,sum_product]
    exact sum_eq_zero fun _ _ => hG.2.1
  unfold stressPhase constantTest
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,h₁,h₂]; ring

def rising (g : Geometry) (G : Dir → V) : V := if g = .tri then 0 else G 3
def loadA (g : Geometry) (G : Dir → V) := G 0 - G 2 + rising g G
def loadB (g : Geometry) (G : Dir → V) := G 1 + G 2 + rising g G

private lemma column_integer (hG : DualStress g ν G) (u v : T) :
    ∃ k : ℤ, dot (loadA g G) (point g u) + dot (loadB g G) (point g v) = 2*π*k := by
  let Y : Bond → T := fun e => lin (u,v) (step e.2)
  have he : Y = inc (lin (u,v)) := by
    funext e
    simp only [inc,lin_add,add_sub_cancel_left,Y]
  have hc : Closed g Y := fun x i _ => by rw [he,circuit_inc]
  obtain ⟨k,hk⟩ := hG.2.2 1 (by norm_num) Y (fun _ _ _ => rfl) hc
  have hb : box 1 = {0} := by ext x; simp [box,Prod.ext_iff]; omega
  have h₂ : lin (u,v) (b-a) = v-u := by simp [lin,a,b,sub_eq_add_neg,add_comm]
  have h₃ : lin (u,v) (a+b) = u+v := by rw [lin_add,lin_a,lin_b]
  refine ⟨k,?_⟩
  rw [← hk,constantTest,bonds,hb,sum_product,sum_singleton]
  cases g
  · rw [sum_three]
    simp [Y,h₂,point_sub,loadA,loadB,rising,dot]; ring
  · rw [sum_four]
    simp [Y,h₂,h₃,point_sub,point_add,loadA,loadB,rising,dot]; ring

lemma reciprocal_loads (hG : DualStress g ν G) :
    dualVector g (loadA g G) ∧ dualVector g (loadB g G) := by
  have h₁ (u : T) : ∃ k : ℤ, dot (loadA g G) (point g u) = 2*π*k := by
    simpa [dot] using column_integer hG u 0
  have h₂ (v : T) : ∃ k : ℤ, dot (loadB g G) (point g v) = 2*π*k := by
    simpa [dot] using column_integer hG 0 v
  exact ⟨⟨h₁ a,h₁ b⟩,h₂ a,h₂ b⟩

def ramp (g : Geometry) (n : ℕ) (G : Dir → V) (x : T) :=
  ((red n x).2:ℝ) • loadA g G - ((red n x).1:ℝ) • loadB g G

lemma ramp_periodic (g : Geometry) (n : ℕ) (G : Dir → V) : Torus n (ramp g n G) := by
  intro x z; rw [ramp,ramp,red_shift]

private lemma ramp_error (hG : DualStress g ν G) (n : ℕ) (x z y : T) :
    ∃ k : ℤ, dot (ramp g n G (x+z) - ramp g n G x -
      ((z.2:ℝ) • loadA g G - (z.1:ℝ) • loadB g G)) (point g y) = n * (2*π*k) := by
  let d := block n (x+z) - block n x
  have he : red n (x+z) - red n x - z = -(n • d) := by
    have hh (u : T) : red n u = u - n • block n u :=
      eq_sub_iff_add_eq.mpr (red_block n u)
    rw [hh,hh,show d = block n (x+z) - block n x from rfl,smul_sub]; abel
  have h₁ := congrArg (fun u : T => (u.1:ℝ)) he
  have h₂ := congrArg (fun u : T => (u.2:ℝ)) he
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,
    nsmul_eq_mul,Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast,
    Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_natCast] at h₁ h₂
  obtain ⟨i,hi⟩ := dual_integer (reciprocal_loads hG).1 y
  obtain ⟨j,hj⟩ := dual_integer (reciprocal_loads hG).2 y
  refine ⟨d.1*j-d.2*i,?_⟩
  have ha (v w u : V) : dot (v-w) u = dot v u - dot w u := by simp [dot]; ring
  have hs (r : ℝ) (v u : V) : dot (r • v) u = r * dot v u := by simp [dot]; ring
  simp only [ramp,ha,hs,hi,hj,Int.cast_sub,Int.cast_mul]
  linear_combination -(j*(2*π)) * h₁ + (i*(2*π)) * h₂

def localCorrection (g : Geometry) (G : Dir → V) (Y : Bond → T) (x : T) :=
  dot (G 2) (point g (circuit Y x 0)) - dot (rising g G) (point g (circuit Y x 2))

def chargeStress (g : Geometry) (n : ℕ) (G : Dir → V) (Y : Bond → T) :=
  (n:ℝ)⁻¹ * ∑ x ∈ box n, (dot (ramp g n G x) (point g (boundary Y x)) +
    localCorrection g G Y x)

private lemma reduce_diagonals (hn : 0 < n) (g : Geometry) (G : Dir → V)
    {Y : Bond → T} (hy : Repeats n Y) :
    (∑ e ∈ bonds g (.periodic n), dot (G e.2) (point g (Y e))) =
      ∑ x ∈ box n, (dot (loadA g G) (point g (Y (x,0))) +
        dot (loadB g G) (point g (Y (x,1))) + localCorrection g G Y x) := by
  have ht (v : V) (i : Dir) : Torus n (fun x => dot v (point g (Y (x,i)))) :=
    fun x z => congrArg (fun y => dot v (point g y)) (hy i x z)
  have eq (x : T) : dot (loadA g G) (point g (Y (x,0))) +
      dot (loadB g G) (point g (Y (x,1))) + localCorrection g G Y x =
      dot (G 0) (point g (Y (x,0))) + dot (G 1) (point g (Y (x,1))) +
      dot (G 2) (point g (Y (x+a,2))) + dot (rising g G) (point g (Y (x,3))) +
      (dot (rising g G) (point g (Y (x,1))) - dot (rising g G) (point g (Y (x+a,1)))) := by
    norm_num [loadA,loadB,localCorrection,circuit,point_sub,point_add,dot]; ring
  rw [bonds,sum_product]
  simp_rw [eq]
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [sum_shift hn (ht (G 2) 2) a,sum_shift hn (ht (rising g G) 1) a,sub_self,add_zero]
  cases g
  · simp [sum_three,sum_add_distrib,rising,dot]; ring
  · simp [sum_four,sum_add_distrib,rising]

private lemma axis_terms (hG : DualStress g ν G) (n : ℕ) (Y : Bond → T) (x : T) :
    let f := fun y => dot (ramp g n G y - loadA g G) (point g (Y (y,0)))
    let h := fun y => dot (ramp g n G y + loadB g G) (point g (Y (y,1)))
    ∃ k : ℤ, dot (loadA g G) (point g (Y (x,0))) +
      dot (loadB g G) (point g (Y (x,1))) - dot (ramp g n G x) (point g (boundary Y x)) =
      (f (x+b) - f x) + (h x - h (x+a)) + n * (2*π*k) := by
  obtain ⟨i,hi⟩ := ramp_error hG n x b (Y (x+b,0))
  obtain ⟨j,hj⟩ := ramp_error hG n x a (Y (x+a,1))
  refine ⟨j-i,?_⟩
  simp only [a,b,Int.cast_zero,Int.cast_one,zero_smul,one_smul,sub_zero,zero_sub] at hi hj
  simp only [boundary,point_sub,point_add,Int.cast_sub,a,b,dot,Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub] at hi hj ⊢
  linarith only [hi,hj]

theorem stress_mod_charge (hn : 0 < n) (hG : DualStress g ν G)
    {Y : Bond → T} (hy : Repeats n Y) :
    ∃ k : ℤ, constantTest g n G (fun e => point g (Y e)) =
      chargeStress g n G Y + 2*π*k := by
  let f := fun y => dot (ramp g n G y - loadA g G) (point g (Y (y,0)))
  let h := fun y => dot (ramp g n G y + loadB g G) (point g (Y (y,1)))
  have hf : Torus n f := fun y z => congrArg₂ (fun r t => dot (r - loadA g G) (point g t))
    (ramp_periodic g n G y z) (hy 0 y z)
  have hh : Torus n h := fun y z => congrArg₂ (fun r t => dot (r + loadB g G) (point g t))
    (ramp_periodic g n G y z) (hy 1 y z)
  choose k hk using fun x => axis_terms hG n Y x
  refine ⟨∑ x ∈ box n, k x,?_⟩
  have he (x) : dot (loadA g G) (point g (Y (x,0))) +
      dot (loadB g G) (point g (Y (x,1))) + localCorrection g G Y x =
      (dot (ramp g n G x) (point g (boundary Y x)) + localCorrection g G Y x) +
        (f (x+b)-f x) + (h x-h (x+a)) + n*(2*π*k x) := by
    unfold f h
    linarith only [hk x]
  rw [constantTest,reduce_diagonals hn g G hy]
  simp_rw [he]
  simp only [chargeStress,sum_add_distrib,sum_sub_distrib,← mul_sum,Int.cast_sum]
  rw [sum_shift hn hf b,sum_shift hn hh a]
  field_simp
  ring

theorem stress_cos_charge (hn : 0 < n) (hG : DualStress g ν G) (p : Sample g n) :
    cos (stressPhase g n G p) = cos (chargeStress g n G (fill g n p).2) := by
  obtain ⟨k,hk⟩ := stress_mod_charge hn hG (installed g p).2
  rw [stressPhase_slip hn hG,cos_neg,hk,mul_comm (2*π),cos_add_int_mul_two_pi]

def ChargeCosines (g : Geometry) (n : ℕ) (ν : Dir → ℝ) (w : Core) (β ε : ℝ) : Prop :=
  ∀ G : Dir → V, DualStress g ν G →
    1 - avg g n ν w β (fun p => cos (chargeStress g n G (fill g n p).2)) ≤ ε * stressCost g G

lemma ChargeCosines.toCosineBound {w : Core} {β ε : ℝ} (hn : 0 < n)
    (h : ChargeCosines g n ν w β ε) : CosineBound g n ν w β ε := by
  intro G hG
  simp_rw [stress_cos_charge hn hG]
  exact h G hG

theorem response_of_charge_cosine (hν : springOK g ν) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {n : ℕ}, 4 ≤ n → ∀ {w₀ : ℝ} {w : Core}, coreOK g w₀ w →
      ∀ {β ε : ℝ}, 1 ≤ β → 0 ≤ ε → ChargeCosines g n ν w β ε →
      Response g (.periodic n) (springs g ν) w β C (ε + exp (-c*β)) := by
  obtain ⟨C,c,hC,hc,H⟩ := response_of_cosine hν
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn w₀ w hw β ε hb he h
  exact H hn hw hb he (h.toCosineBound (by omega))

end Orientation.Ext.Periodic
