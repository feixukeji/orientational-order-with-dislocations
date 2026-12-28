import Orientation.General.Box.Dual.Decomposition
import Orientation.General.Box.Dual.Response
import Orientation.General.Box.Integral

/-! Apply the face comparison to closed tests. Equality of the cosines
is needed only on installed samples, where the slip already repeats. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid

variable {G : Grid} {g : Geometry} {ν : Dir → ℝ} {w : Core} {β C ε : ℝ}

theorem Characteristic.dual_bound (hc : G.Characteristic g ν w β C ε) (he : 0 ≤ ε) :
    ModularBound g G.dom (sample g G.dom (springs g ν) w β 0) β C (18 * ε) := by
  intro s U hU
  obtain ⟨h,u,H,hh,hH,hu,hcost,hphase⟩ := G.split_closed_test g U hU
  have haux (a : Face → V → ℝ) (ha : ∀ f, a f 0 = 0) :
      (∑ f ∈ G.F, a f (u f)) = ∑ f ∈ G.extra g, a f (u f) := by
    by_cases ht : g = .tri
    · simp [extra,ht,hu ht,ha]
    · simp [extra,ht]
  have hcos (p : G.Sample g) :
      cos (modularPhase g G.dom s U (install g G.dom 0 p)) =
        cos (G.signal g s h u (install g G.dom 0 p)) := by
    let z := G.fill g p
    have hr : z.2 ∘ rep G.dom = z.2 := by
      funext e
      simpa only [Function.comp_apply,rep,z,add_zero] using (G.fill_red g p e.1 0 e.2).2
    obtain ⟨j,hj⟩ := hphase z.2
    rw [hr,haux (fun f v => -dot v (lat (circuit z.2 f.1 (if f.2 then 2 else 3))))
      (by simp [dot])] at hj
    change cos (modularPhase g G.dom s U z) = cos (G.signal g s h u z)
    rw [modularPhase,hj,← add_assoc,← add_assoc,cos_add_int_mul_two_pi]
    rfl
  have h := hc s h u H hH hh
  unfold sample at h ⊢
  simp_rw [hcos]
  apply le_trans _ h
  apply exp_le_exp.mpr
  apply neg_le_neg
  unfold price
  apply add_le_add le_rfl
  rw [← haux (fun _ v => sq v) (fun _ => sq_zero),mul_comm 18 ε,mul_assoc]
  exact mul_le_mul_of_nonneg_left hcost he

/-- The same constants apply to both boundary conditions. -/
theorem dual_modular_bound (hν : springOK g ν) :
    ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ 0 < T ∧
    ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ G : Grid, ModularBound g G.dom (sample g G.dom (springs g ν) w β 0)
      β C ((18*C) * exp (-c * min 1 w₀ * β)) := by
  obtain ⟨C,c,T,hC,hc,hT,h⟩ := characteristic hν
  refine ⟨C,c,T,hC,hc,hT,?_⟩
  intro w₀ w hw β hb ht G
  rw [mul_assoc 18 C]
  exact (h _ _ hw _ hb ht G).dual_bound (by positivity)

theorem dual_response (hν : springOK g ν) :
    ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ 0 < T ∧
    ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ n : ℕ, 4 ≤ n →
      Response g (.periodic n) (springs g ν) w β C (exp (-c * min 1 w₀ * β)) := by
  obtain ⟨A,a,T,hA,ha,hT,hm⟩ := dual_modular_bound hν
  obtain ⟨C,c,hC,hc,h⟩ := response_modular_rate hν (show 0 < 18*A by positivity) ha
  refine ⟨C,c,max 1 T,hC,hc,lt_max_of_lt_right hT,?_⟩
  intro w₀ w hw β hb ht n hn
  have hb' : 1 ≤ β := (le_max_left _ _).trans (ht.trans
    (mul_le_of_le_one_left hb.le (min_le_left _ _)))
  exact h hn hw hb' (hm _ _ hw _ hb ((le_max_right _ _).trans ht) ⟨n,true,by omega⟩)

end Orientation.Ext.Grid
