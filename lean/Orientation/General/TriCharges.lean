import Orientation.General.Triangular
import Orientation.General.SquareCharges

/-! Sharp triangular charge estimates for finite-range elasticity. -/
noncomputable section
open MeasureTheory Real Finset
namespace Orientation.Ext.Range

variable {K : Kernel} {β C ε w₀ : ℝ} {w : Core} {Λ : Region}

def probe (h : Face → V) (p : TriDraw Λ) :=
  -∑ f ∈ faces Λ, dot (h f) (lat (Joint.charge (toTri p) f))

lemma probe_sub (h : Face → V) (p q : TriDraw Λ) : probe h (p-q) = probe h p - probe h q := by
  have he (u v z : V) : dot u (v-z) = dot u v - dot u z := by simp [dot]; ring
  simp only [probe,toTri_sub,Joint.charge_sub,lat_sub,he,sum_sub_distrib]
  ring

lemma probe_scale (h : Face → V) (p : TriDraw Λ) (t : ℝ) :
    probe (t • h) p = t * probe h p := by
  have he (u v : V) : dot (t • u) v = t * dot u v := by simp [dot]; ring
  simp [probe,he,mul_sum]

lemma probe_inv (h : Face → V) : Invariant (gauge .tri Λ).range (probe h) := by
  rintro _ ⟨m,rfl⟩ p
  simp only [probe,tri_charge]
  congr 1
  apply sum_congr rfl
  intro f _
  rw [circuit_gauge]
  split <;> simp [triangles]

lemma probe_meas (Λ : Region) (h : Face → V) : Measurable (probe (Λ := Λ) h) := by
  apply measurable_from_prod_countable_right
  intro m
  exact measurable_const (a := probe (Λ := Λ) h (m,0))

def TriMoment (Λ : Region) (K : Kernel) (w : Core) (β ε : ℝ) : Prop :=
  ∀ h : Face → V, ∀ H : ℝ, (∀ t : ℝ, phaseBudget Λ (t • h) (t^2 * H)) →
    Integrable (fun p => density .tri (.fixed Λ) (.quadratic K) w β 0 0 0 p * probe h p ^ 2)
      (measure .tri (.fixed Λ)) ∧
    mean K w β (fun p : TriDraw Λ => probe h p ^ 2) ≤ ε * H

theorem tri_moments (hk : stable .tri K) (hs : SymbolBound .tri K C) (hc : 0 < C) :
    ∃ A a T : ℝ, 0 < A ∧ 0 < a ∧ 0 < T ∧
    ∀ w₀ w, coreOK .tri w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, TriMoment Λ K w β (A * exp (-a * min 1 w₀ * β)) := by
  obtain ⟨a,T,ha,hT,H⟩ := Square.triangular_compare
  have hd := rate_pos hc
  refine ⟨10800,a * rate C,T / rate C,by norm_num,by positivity,by positivity,?_⟩
  intro w₀ w hw β hb ht Λ h B hB
  let b := β * (rate C * min 1 w₀)
  have ht' : T ≤ min 1 (1:ℝ) * b := by
    rw [min_self,one_mul]
    unfold b
    linarith only [(div_le_iff₀ hd).mp ht]
  have hb' : 0 < b := hT.trans_le (by simpa using ht')
  have hz := normalized Λ hk hw hb
  have hB' : 0 ≤ B := by simpa using Square.budget_nonneg (hB 1)
  let M := 5400 * exp (-a*b) * B
  have hm : 0 ≤ M := by unfold M; positivity
  rw [show 10800*exp (-(a * rate C)*min 1 w₀*β)*B = 2*M by unfold M b; ring_nf]
  apply Ext.variance_of_cosine (u := probe h) (density_measurable _ _ _ _ _ _ _ _)
    (hz.integrable 0 0) (density_nn _ _ _ _ _ _ _ _) (hz.mass_pos 0 0) (probe_meas Λ h) hm
  intro t
  simp_rw [← probe_scale,neg_mul]
  refine kernel_test hk hs hc hw hb _ (probe_meas Λ (t • h)) (probe_inv _) (probe_sub _) _ ?_
  intro w' hw' N p
  have hcmp := H 1 w' hw' b hb' ht' Λ _ _ (hB t) N (toTri ∘ p)
  simp only [tri_density hw',toTri_sub]
  apply hcmp.weaken
  rw [min_self,mul_one]
  unfold M
  exact le_of_eq (by ring)

set_option maxHeartbeats 700000 in
lemma probe_cells (h : Face → V) (p : TriDraw Λ) :
    probe h p = -∑ x ∈ cells (.fixed Λ),
      (dot (h (x,true)) (point .tri (circuit (installed .tri Λ p).2 x 0)) +
       dot (h (x,false)) (point .tri (circuit (installed .tri Λ p).2 x 1))) := by
  have hh : ∑ f ∈ faces Λ, dot (h f) (lat (Joint.charge (toTri p) f)) =
      ∑ f ∈ Square.panel Λ, dot (h f) (lat (Joint.charge (toTri p) f)) :=
    sum_subset (Square.faces_subset_panel Λ) fun f _ hf => by
      simp [Joint.charge_outside _ _ hf,dot]
  rw [probe,hh,Square.panel,sum_product]
  apply congrArg Neg.neg
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool,tri_charge,tri_charge]
  rfl

lemma probe_fin (A : Region) (h : Face → V) (p : TriDraw Λ) :
    probe (Ext.extend (.fixed Λ) A h) p = -faceWork .tri (.fixed Λ) A h (installed .tri Λ p) := by
  let f := fun x : T => dot (h (x,true)) (lat (Joint.charge (toTri p) (x,true))) +
      dot (h (x,false)) (lat (Joint.charge (toTri p) (x,false)))
  have he : faceWork .tri (.fixed Λ) A h (installed .tri Λ p) = ∑ x ∈ A, f x := by
    apply sum_congr rfl
    intro x _
    unfold f
    rw [tri_charge,tri_charge]
    rfl
  have hs : (∑ x ∈ A, f x) = ∑ x ∈ (cells (.fixed Λ)).filter (· ∈ A), f x := by
    symm
    apply sum_subset (fun x hx => (mem_filter.mp hx).2)
    intro x hx h'
    have ho : x ∉ cells (.fixed Λ) := fun hm => h' (mem_filter.mpr ⟨hm,hx⟩)
    have ho' (j : Bool) : (x,j) ∉ faces Λ :=
      fun hm => ho (mem_product.mp (Square.faces_subset_panel Λ hm)).1
    simp [f,Joint.charge_outside _ _ (ho' _),dot]
  rw [probe_cells,he,hs,sum_filter]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · simp [Ext.extend,faceSites,reduce,hx,f,tri_charge]
    rfl
  · simp [Ext.extend,faceSites,reduce,hx,dot]

end Orientation.Ext.Range
