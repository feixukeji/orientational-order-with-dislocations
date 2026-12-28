import Orientation.Periodic.Quotient

/-! Relaxation over periodic displacements. In scaled variables the constant
part is exactly the physical image of the two periods. -/
noncomputable section
namespace Orientation.Ext.Periodic

variable {n : ℕ} {g : Geometry}

lemma real_split (hn : 0 < n) {X : Field} {t : V × V} (h : Winding g n X t) :
    ∃ u : T → V, Torus n u ∧ u 0 = 0 ∧ ∀ x, ∀ i ∈ dirs g,
      X (x,i) = inc u (x,i) + (n:ℝ)⁻¹ • lin t (step i) := by
  obtain ⟨v,h0,hv,hp⟩ := h
  let u := fun x => v x - (n:ℝ)⁻¹ • lin t x
  refine ⟨u,fun x z => ?_,by simp [u,h0],fun x i hi => ?_⟩
  · have he : lin t (n • z) = n • lin t z := by
      let f : T →+ V := ⟨⟨lin t,lin_zero t⟩,lin_add t⟩
      exact map_nsmul f n z
    simp only [u,hp x z,lin_add,he,smul_add]
    rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0)]
    abel
  · rw [hv x i hi]
    simp only [u,inc,lin_add,smul_add]
    abel

lemma sum_dot_inc (hn : 0 < n) {u : T → V} (hu : Torus n u) (i : Dir) (v : V) :
    ∑ x ∈ box n, dot v (inc u (x,i)) = 0 := by
  have he (x) : dot v (inc u (x,i)) = inc (fun y => dot v (u y)) (x,i) := by
    simp [inc,dot]; ring
  simp_rw [he]
  exact sum_inc hn (fun x z => congrArg (dot v) (hu x z)) i

lemma spin_inc (g : Geometry) (hn : 0 < n) {u : T → V} (hu : Torus n u) :
    spin g (.periodic n) (inc u) = 0 := by
  unfold spin
  have he (x : T) (i : Dir) : dot (inc u (x,i)) (R g (x,i)) =
      dot (turn g (step i)) (inc u (x,i)) := by
    change dot _ (turn g (step i)) = _
    simp [dot,mul_comm]
  rw [bonds,Finset.sum_product,Finset.sum_comm]
  simp only [he,sum_dot_inc hn hu,Finset.sum_const_zero,zero_div]

def RelaxedZero (g : Geometry) (n : ℕ) (X : Bond → T) :=
  ∃ u : T → V, Torus n u ∧ u 0 = 0 ∧ ∀ e ∈ bonds g (.periodic n),
    dot (vector g e.2) (inc u e - point g (X e)) = 0

lemma slip_split (hn : 0 < n) {X : Bond → T} {t : T × T} (h : Winding g n X t) :
    ∃ u : T → V, Torus n u ∧ u 0 = 0 ∧ ∀ x, ∀ i ∈ dirs g,
      point g (X (x,i)) = inc u (x,i) + (n:ℝ)⁻¹ • lattice g (lin t (step i)) := by
  let s := (lattice g t.1,lattice g t.2)
  have he (z) : lattice g (lin t z) = lin s z := by simp only [lin,s,map_add,map_zsmul]
  simp_rw [he]
  apply real_split hn (X := fun e => point g (X e)) (t := s)
  obtain ⟨v,h0,hv,hp⟩ := h
  refine ⟨fun x => lattice g (v x),by simp [h0],?_,?_⟩
  · intro x i hi
    change lattice g (X (x,i)) = _
    rw [hv x i hi]
    simp only [inc,map_sub]
  · intro x z
    simp only [hp x z,map_add,he]

theorem relaxed_iff (hn : 0 < n) {X : Bond → T} {t : T × T} (h : Winding g n X t) :
    RelaxedZero g n X ↔ ∃! k : ℤ, t = skewPair g k := by
  rw [← flat_iff]
  obtain ⟨v,hv,h0,he⟩ := slip_split hn h
  have calcDot (u : T → V) (x) (i) (hi : i ∈ dirs g) :
      dot (vector g i) (inc u (x,i) - point g (X (x,i))) =
        dot (vector g i) (inc u (x,i)) - dot (vector g i) (inc v (x,i)) -
          (n:ℝ)⁻¹ * dot (vector g i) (lattice g (lin t (step i))) := by
    rw [he _ _ hi]
    simp [dot]; ring
  constructor
  · rintro ⟨u,hu,_,hz⟩ i hi
    have hh : (∑ x ∈ box n, dot (vector g i) (inc u (x,i) - point g (X (x,i)))) = 0 :=
      Finset.sum_eq_zero (fun x hx => hz (x,i) (Finset.mem_product.mpr ⟨hx,hi⟩))
    have hb : 0 < (box n).card := Finset.card_pos.mpr ⟨_,red_mem hn 0⟩
    simp_rw [fun x => calcDot u x i hi] at hh
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,sum_dot_inc hn hu,sum_dot_inc hn hv,
      Finset.sum_const,nsmul_eq_mul,sub_self,zero_sub,neg_eq_zero] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))).resolve_left
      (by positivity)
  · intro hf
    refine ⟨v,hv,h0,?_⟩
    rintro ⟨x,i⟩ hi
    have hi' := (Finset.mem_product.mp hi).2
    exact (calcDot v x i hi').trans (by rw [hf i hi',sub_self,mul_zero,sub_zero])

lemma projected_circuit (g : Geometry) (n : ℕ) (s : Config) (x : T) (i : Dir) :
    circuit (distortion g (.periodic n) s) x i = -point g (circuit s.2 x i) := by
  let u := fun x => phys g (s.1 x) - angle g (.periodic n) s • turn g x
  have he (e) : distortion g (.periodic n) s e = inc u e - lattice g (s.2 e) := by
    change inc (fun x => phys g (s.1 x)) e - lattice g (s.2 e) -
      angle g (.periodic n) s • turn g (step e.2) = _
    simp only [u,inc,map_add,smul_add]
    abel
  change _ = -lattice g _
  rw [← zero_sub,← circuit_inc u x i]
  fin_cases i <;> norm_num [circuit,he,map_add,map_sub] <;> abel

end Orientation.Ext.Periodic
