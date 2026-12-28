import Orientation.Periodic.Response.Dual

/-! Integer winding shifts on the given quotient. For every integral mode
the translated density equals the original density times an exponential
tilt with compensator one half of the Gram square. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Periodic

variable {g : Geometry} {n : ℕ} {ν : Dir → ℝ} {w : Core} {β : ℝ}

def latticeCoordsFor (g : Geometry) (v : V) := if g = .tri then latticeCoords v else v

lemma phys_coords (g : Geometry) (v : V) : phys g (latticeCoordsFor g v) = v := by
  cases g
  · exact cart_latticeCoords _
  · rfl

lemma packPhysical (g : Geometry) (hn : 0 < n) {u : T → V} (hu : Torus n u)
    {Y : Bond → T} (hy : Repeats n Y) :
    ∃ a : Sample g n, (∀ x, phys g ((fill g n a).1 x) = u x - u 0) ∧
      ∀ x, ∀ i ∈ dirs g, (fill g n a).2 (x,i) = Y (x,i) := by
  let v := fun x => latticeCoordsFor g (u x - u 0)
  have hv : Torus n v := fun x z => by simp only [v,hu x z]
  have h0 : v 0 = 0 := by cases g <;> simp [v,latticeCoordsFor,latticeCoords]
  obtain ⟨a,ha,h⟩ := pack g hn v Y h0 hv hy
  exact ⟨a,fun x => by rw [ha]; exact phys_coords _ _,h⟩

lemma core_translate {a : Sample g n} (hc : Closed g (fill g n a).2) (p : Sample g n)
    (w : Core) : coreCost g (.periodic n) w (fill g n (a+p)) =
      coreCost g (.periodic n) w (fill g n p) := by
  have ha := fill_sub (a+p) p
  rw [add_sub_cancel_right] at ha
  refine sum_congr rfl fun x _ => sum_congr rfl fun i hi => congrArg w ?_
  have h := hc x i hi
  rw [ha,Prod.snd_sub,circuit_sub,sub_eq_zero] at h
  exact h

lemma field_add (a p : Sample g n) : field g n (a+p) = field g n a + field g n p := by
  have h := field_sub (a+p) p
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

theorem winding_shift (g : Geometry) (hn : 0 < n) (m : Indices) :
    ∃ a : Sample g n, Closed g (fill g n a).2 ∧ ∀ e ∈ bonds g (.periodic n),
      field g n a e = -((n:ℝ)⁻¹ • cellMap g (asReal m) (step e.2)) := by
  obtain ⟨Y,hy,hc,ht⟩ := realize g hn (integerPair g m)
  obtain ⟨u,hu,_,he⟩ := slip_split hn ht
  obtain ⟨a,ha,hs⟩ := packPhysical g hn hu hy
  refine ⟨a,?_,?_⟩
  · obtain ⟨v,_,hv⟩ := potential hc
    exact Potential.closed (g := g) (u := v) (X := (fill g n a).2)
      fun x i hi => (hs x i hi).trans (hv x i hi)
  · rintro ⟨x,i⟩ hi
    have h := (mem_product.mp hi).2
    rw [field,raw,hs x i h,he x i h,← integral_mode]
    change _ - (_ + _ • lattice g _) = -(_ • lattice g _)
    simp only [inc,ha]
    abel

def gain (g : Geometry) (ν : Dir → ℝ) (m : Indices) (x : Modes) :=
  gram g ν x (asReal m) - gram g ν (asReal m) (asReal m) / 2

lemma energy_shift (hν : springOK g ν) (hn : 0 < n) (m : Indices) {a : Sample g n}
    (ha : ∀ e ∈ bonds g (.periodic n),
      field g n a e = -((n:ℝ)⁻¹ • cellMap g (asReal m) (step e.2))) (p : Sample g n) :
    localElastic g (.periodic n) (springs g ν) (proj g n (a+p)) =
      localElastic g (.periodic n) (springs g ν) (proj g n p) -
        gain g ν m (responsePoint hν p) := by
  let P := fun (q : Sample g n) (e : Bond) =>
    projection g (weights g ν) e.2 (proj g n q e)
  let C := fun i => component g ν i (asReal m)
  let D := bonds g (.periodic n)
  have he (e : Bond) (h : e ∈ D) : P (a+p) e ^ 2 =
      P p e ^ 2 - 2 * (n:ℝ)⁻¹ * (C e.2 * P p e) + ((n:ℝ)⁻¹)^2 * C e.2 ^ 2 := by
    have hh : P (a+p) e = P p e - (n:ℝ)⁻¹ * C e.2 := by
      unfold P
      rw [project_proj,project_proj,field_add,Pi.add_apply,ha e h]
      change _ = _ - _ * projection g (weights g ν) e.2 (cellMap g (asReal m) (step e.2))
      simp [projection,dot]; ring
    rw [hh]; ring
  have hC : ((n:ℝ)⁻¹)^2 * ∑ e ∈ D, C e.2 ^ 2 = gram g ν (asReal m) (asReal m) := by
    rw [show D = box n ×ˢ dirs g from rfl,sum_product]
    simp only [sum_const,nsmul_eq_mul,card_box,Nat.cast_pow,gram_sq]
    unfold C
    field_simp
  have hp : gram g ν (responsePoint hν p) (asReal m) = (n:ℝ)⁻¹ * ∑ e ∈ D, C e.2 * P p e := by
    rw [point_pair]
    simp only [constantTest,probe_dot,P,C,D]
  change (∑ e ∈ D, P (a+p) e ^ 2) / 2 = (∑ e ∈ D, P p e ^ 2) / 2 - _
  rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hC,gain,hp]
  ring

theorem density_tilt_winding (hν : springOK g ν) (hn : 0 < n) (m : Indices)
    (w : Core) (β : ℝ) :
    ∃ a : Sample g n, ∀ p, ρ g n ν w β (a+p) =
      ρ g n ν w β p * exp (β * gain g ν m (responsePoint hν p)) := by
  obtain ⟨a,hc,ha⟩ := winding_shift g hn m
  refine ⟨a,fun p => ?_⟩
  have he := energy_shift hν hn m ha p
  unfold proj at he
  change boltzmann g (.periodic n) (springs g ν) w β 0 0 (fill g n (a+p)) =
    boltzmann g (.periodic n) (springs g ν) w β 0 0 (fill g n p) * _
  simp only [boltzmann,he,core_translate hc,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
  split
  · rw [zero_mul]
  · rw [← exp_add]; congr 1; ring

theorem winding_mgf (hν : springOK g ν) (hn : 0 < n)
    (h : Normalized g (.periodic n) (springs g ν) w β) (m : Indices) :
    let f := fun p : Sample g n => ρ g n ν w β p * exp (β * gain g ν m (responsePoint hν p))
    Integrable f (measure g (.periodic n)) ∧
      (∫ p, f p ∂measure g (.periodic n)) = mass g (.periodic n) (springs g ν) w β 0 0 0 := by
  obtain ⟨a,ha⟩ := density_tilt_winding hν hn m w β
  have ht := translation hn (ρ g n ν w β) (density_invariant hn _ _ _ _ _ _) a
  dsimp only
  simp_rw [← ha]
  exact ⟨ht.2 (h.integrable 0 0),ht.1⟩

end Orientation.Ext.Periodic
