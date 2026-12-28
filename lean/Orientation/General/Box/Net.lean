import Orientation.General.Box.Local

/-! The square boundary is the sum over the first subdivision. Its
diagonal disappears exactly from the dual gradient cost. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid

def netTest (g : Geometry) (h : Face → V) (f : Face) :=
  coordTest g (h (f.1,if g = .tri then f.2 else true))

lemma coord_diff (g : Geometry) (v w : V) :
    sq (coordTest g v - coordTest g w) ≤ 2 * sq (v-w) := by
  have he : coordTest g v - coordTest g w = coordTest g (v-w) := by
    cases g
    · rfl
    · ext <;> simp [coordTest,Square.invT]
      ring
  rw [he]
  exact coord_le _ _

variable (G : Grid) (g : Geometry)

lemma prolong_net (h : Face → V) (x : T) (j : Bool) :
    G.prolong (netTest g h) (x,j) = coordTest g (G.prolong h (x,if g = .tri then j else true)) := by
  simp only [prolong,down,F,mem_product,mem_univ,and_true,netTest]
  split
  · rfl
  · cases g <;> simp [coordTest,Square.invT]
    rfl

lemma net_cost (h : Face → V) (A : Region) :
    ∑ x ∈ G.zone, dualCost .tri (G.prolong (netTest g h)) x ≤ 2 * cost g G.dom A h := by
  rw [G.price_eq,mul_sum]
  apply sum_le_sum
  intro x _
  simp only [Free.dual_formula,G.prolong_net,Free.last,↓reduceIte]
  cases g
  · simp only [↓reduceIte]
    linarith only [coord_diff .tri (G.prolong h (x,true)) (G.prolong h (x-a,false)),
      coord_diff .tri (G.prolong h (x,true)) (G.prolong h (x-b,false)),
      coord_diff .tri (G.prolong h (x,true)) (G.prolong h (x,false))]
  · simp
    linarith only [coord_diff .square (G.prolong h (x,true)) (G.prolong h (x-a,true)),
      coord_diff .square (G.prolong h (x,true)) (G.prolong h (x-b,true))]

lemma net_eq (h : Face → V) (A : Region) (z : Config) :
    G.signal g 0 (G.prolong (netTest g h)) 0 z = -faceWork g G.dom A h z := by
  have hf : faceSites G.dom A = box G.n := by unfold dom; split <;> rfl
  simp only [signal,Pi.zero_apply,zero_mul,sum_const_zero,zero_add]
  have hz (v : V) : dot 0 v = 0 := by simp [dot]
  simp only [hz,neg_zero,sum_const_zero,add_zero]
  rw [faceWork,hf,← sum_neg_distrib]
  have hh : ∑ f ∈ G.F, -dot (G.prolong (netTest g h) f)
        (lat (circuit z.2 f.1 (if f.2 then 0 else 1))) =
      ∑ f ∈ G.F, -dot (netTest g h f) (lat (circuit z.2 f.1 (if f.2 then 0 else 1))) :=
    sum_congr rfl fun f hf => by rw [G.prolong_on _ hf]
  rw [hh,F,sum_product]
  apply sum_congr rfl
  intro x _
  cases g
  · simp [netTest,coord_dot]
  · simp [netTest,coord_dot,← (Square.circuit_pair z.2 x).1,point_add]
    simp [dot]; ring

variable {G g} {ν : Dir → ℝ} {w : Core} {β C ε η : ℝ}
theorem Characteristic.charge_bound (hc : G.Characteristic g ν w β C ε)
    (hn : Normalized g G.dom (springs g ν) w β) (he : 0 ≤ ε) (hu : 4*ε ≤ η) :
    ChargeBound g G.dom (sample g G.dom (springs g ν) w β 0) η := by
  intro A h
  have hh := G.cost_nn g A h
  have hm := (hc.moment hn he _ 0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh)
    (G.ordinary _ (G.net_cost g h A))).2
  simp only [G.net_eq g h A,neg_sq,Pi.zero_apply,sq_zero,sum_const_zero,add_zero] at hm
  exact hm.trans (by linarith only [mul_le_mul_of_nonneg_right hu hh])

end Orientation.Ext.Grid
