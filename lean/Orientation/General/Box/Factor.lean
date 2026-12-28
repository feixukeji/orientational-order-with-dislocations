import Orientation.General.Box.Springs

/-! Exact factorization, with hard exclusions allowed on either diagonal. -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Orientation.Ext.Grid

def rescaled (d : ℝ) (w : Core) : Core := fun m => ENNReal.ofReal d * w m
def extra (G : Grid) (g : Geometry) := if g = .tri then ∅ else G.F

variable {g : Geometry} {ν : Dir → ℝ} {w : Core} {w₀ d : ℝ}

lemma core_ok (hw : coreOK g w₀ w) : admissibleCore (w₀/2) w := by
  cases g
  · have h := hw.1
    refine ⟨by positivity,hw.2.1,hw.2.2.1,fun m => le_trans ?_ (hw.2.2.2 m)⟩
    apply ENNReal.ofReal_le_ofReal
    change w₀ / 2 * sq (lat m) ≤ w₀ * sq (lat m)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg' _)
  · exact Square.core_second hw

lemma rescaled_ok (hd : 1 ≤ d) (hw : coreOK g w₀ w) :
    admissibleCore (w₀/2) (rescaled d w) := by
  have h := core_ok hw
  have hd' : (1:ℝ≥0∞) ≤ ENNReal.ofReal d := by simpa using ENNReal.ofReal_le_ofReal hd
  exact ⟨h.1,by simp [rescaled,h.2.1],fun m => by simp [rescaled,h.2.2.1],
    fun m => (h.2.2.2 m).trans (le_mul_of_one_le_left' hd')⟩

lemma rescaled_atom (hd : 0 < d) (w : Core) (β : ℝ) (m : T) :
    atom (rescaled d w) (β/d) m = atom w β m := by
  unfold atom rescaled
  by_cases hm : w m = ⊤
  · simp [hm,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne']
  · have h := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := d)) hm
    simp only [h,hm,↓reduceIte,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le]
    congr 1
    field_simp

variable (G : Grid) (g : Geometry)

lemma core_factor (w : Core) (β : ℝ) (p : G.Sample g) :
    (if coreCost g G.dom w (G.fill g p) = ⊤ then 0 else
      exp (-β * (coreCost g G.dom w (G.fill g p)).toReal)) =
      (∏ f ∈ G.F, atom w β (G.first g p f)) *
        ∏ f ∈ G.extra g, atom w β (G.second g p f) := by
  let D := box G.n ×ˢ triangles g
  let m := fun i : Bond => circuit (G.fill g p).2 i.1 i.2
  have hD : coreCost g G.dom w (G.fill g p) = ∑ i ∈ D, w (m i) := by
    rw [coreCost,cells_eq,show D = _ ×ˢ _ from rfl,sum_product]
  have he : (if (∑ i ∈ D, w (m i)) = ⊤ then 0 else exp (-β * (∑ i ∈ D, w (m i)).toReal)) =
      ∏ i ∈ D, atom w β (m i) := by
    split
    next ht =>
      have hh : ¬ ∀ i ∈ D, w (m i) ≠ ⊤ := fun h => ENNReal.sum_ne_top.mpr h ht
      push Not at hh
      obtain ⟨i,hi,he⟩ := hh
      exact (prod_eq_zero hi (by simp [atom,he])).symm
    next ht =>
      have hh := ENNReal.sum_ne_top.mp ht
      rw [ENNReal.toReal_sum hh,mul_sum,exp_sum]
      exact prod_congr rfl fun i hi => by simp [atom,hh i hi]
  rw [hD,he]
  unfold D extra F
  cases g
  · simp only [prod_product,↓reduceIte,prod_empty,mul_one]
    exact prod_congr rfl fun x _ => by simp [triangles,m,first]
  · rw [ite_eq_right (by decide : ¬ Geometry.square = .tri)]
    simp only [prod_product,← prod_mul_distrib]
    apply prod_congr rfl
    intro x _
    rw [show triangles .square = univ from rfl,Fin.prod_univ_four,
      Fintype.prod_bool]
    simp [m,first,second,mul_assoc,mul_left_comm]

variable {g}
abbrev rho (g : Geometry) (ν : Dir → ℝ) (w : Core) (β : ℝ) :=
  density g G.dom (springs g ν) w β 0 0 0

lemma density_split (hν : springOK g ν) (hd : Buffers g ν d)
    (w : Core) (β : ℝ) (p q : G.Sample g) :
    G.rho g ν w β (p-q) =
      ((exp (-(β/d) * G.normForm (G.values (G.liftedX g p)-G.values (G.liftedX g q)) / 2) *
        ∏ f ∈ G.F, atom (rescaled d w) (β/d) (G.labelsAt g p f - G.labelsAt g q f)) *
        ∏ f ∈ G.extra g, atom w β (G.second g p f - G.second g q f)) *
        exp (-β * (∑ e ∈ bonds g G.dom, G.rest ν d (p-q) e ^ 2) / 2) := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have he : (∏ f ∈ G.F, atom (rescaled d w) (β/d) (G.labelsAt g p f - G.labelsAt g q f)) =
      ∏ f ∈ G.F, atom w β (G.first g (p-q) f) :=
    prod_congr rfl fun f hf => by rw [labels_mem _ _ _ hf,labels_mem _ _ _ hf,
      first_sub,rescaled_atom hp]
  rw [he]
  simp_rw [← second_sub]
  rw [mul_assoc (exp _),← core_factor]
  change boltzmann _ _ _ _ _ _ _ (G.fill g (p-q)) = _
  simp only [boltzmann,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div,split_elastic G hν hd]
  split
  · ring
  · rw [← exp_add,← exp_add]
    congr 1
    ring

end Orientation.Ext.Grid
