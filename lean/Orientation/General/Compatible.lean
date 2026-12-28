import Orientation.General.Parseval
import Orientation.Periodic.Cover

/-! Strict positivity on finitely supported compatible fields. Testing
the horizontal difference removes the zero frequency before inversion. -/
noncomputable section
open Real MeasureTheory Finset
namespace Orientation.Ext.Range

variable {g : Geometry} {A : Region} {X : Field} {K : Kernel}

lemma difference (hx : Supported A X) (θ : V) (i : Dir) (l : Axis) (z : T) :
    (wave θ z - 1) * ft A X θ i l =
    ∑ᶠ x : T, star (wave θ x) * (coord (X (x+z,i) - X (x,i)) l : ℂ) := by
  have h₀ := transform_shift hx θ i l 0
  have h₁ := finite_shift hx θ i l 0
  simp only [add_zero] at h₀ h₁
  rw [show wave θ 0 = 1 by simp [wave,dot,phase]] at h₀
  rw [sub_mul,transform_shift hx,h₀,← finsum_sub_distrib (finite_shift hx θ i l z) h₁]
  congr 1
  funext x
  simp only [coord,Prod.fst_sub,Prod.snd_sub]
  split <;> simp [mul_sub]

lemma compatible (hx : Supported A X) (hc : Periodic.Closed g X) (θ : V)
    (i : Dir) (hi : i ∈ dirs g) (l : Axis) :
    (wave θ a - 1) * ft A X θ i l = (wave θ (step i)-1) * ft A X θ 0 l := by
  obtain ⟨u,_,hu⟩ := Periodic.potential hc
  have hh (x : T) : X (x+a,i) - X (x,i) = X (x+step i,0) - X (x,0) := by
    rw [hu _ _ hi,hu _ _ hi,hu _ _ (Periodic.dir0 _),hu _ _ (Periodic.dir0 _)]
    simp only [inc,show step 0 = a from rfl,add_right_comm x a (step i)]
    abel
  rw [difference hx,difference hx]
  simp_rw [hh]

lemma symbol_congr {U W : Dir → Pol} (g : Geometry) (K : Kernel) (θ : V)
    (h : ∀ i ∈ dirs g, U i = W i) :
    symbolForm g K θ U = symbolForm g K θ W := by
  unfold symbolForm
  congr 1
  refine sum_congr rfl fun z _ => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [h i hi,h j hj]

lemma missing_mode (hx : Supported A X) (hc : Periodic.Closed g X)
    (hk : stable g K) {θ : V} (he : symbolForm g K θ (ft A X θ) = 0)
    (i : Dir) (hi : i ∈ dirs g) (l : Axis) :
    (wave θ a - 1) * ft A X θ i l = 0 := by
  by_cases h : wave θ a = 1
  · simp [h]
  have hd := sub_ne_zero.mpr h
  let v : Pol := fun l => ft A X θ 0 l / (wave θ a-1)
  have hv (j : Dir) (hj : j ∈ dirs g) :
      ft A X θ j = fun l => (wave θ (step j)-1) * v l := by
    funext k
    unfold v
    rw [← mul_div_assoc,← compatible hx hc θ j hj k,mul_div_cancel_left₀ _ hd]
  have hz : v = 0 := by
    by_contra hn
    have hp := hk.2.2.2 θ (Or.inl h) v hn
    exact hp.ne' ((symbol_congr g K θ hv).symm.trans he)
  rw [hv i hi,hz]
  simp

lemma horizontal (hx : Supported A X) (hc : Periodic.Closed g X)
    (hk : stable g K) (he : energySum g K A X = 0) (i : Dir) (hi : i ∈ dirs g)
    (x : T) : X (x+a,i) = X (x,i) := by
  have h (l : Axis) : coord (X (x+a,i)) l = coord (X (x,i)) l := by
    have heq : (∫ θ, wave θ (x+a) * ft A X θ i l ∂μ) =
        ∫ θ, wave θ x * ft A X θ i l ∂μ := by
      apply integral_congr_ae
      filter_upwards [symbol_zero hx hk he] with θ ht
      have hz := missing_mode hx hc hk ht i hi l
      rw [sub_mul,one_mul,sub_eq_zero] at hz
      rw [wave_add,mul_assoc,hz]
    rw [inversion hx,inversion hx] at heq
    exact_mod_cast mul_left_cancel₀ (show (area:ℂ) ≠ 0 by exact_mod_cast area_pos.ne') heq
  exact Prod.ext (h 0) (h 1)

theorem strict (hx : Supported A X) (hc : Periodic.Closed g X)
    (hk : stable g K) (he : energySum g K A X = 0) :
    ∀ x, ∀ i ∈ dirs g, X (x,i) = 0 := by
  intro x i hi
  by_contra hn
  let B := A.filter fun y => X (y,i) ≠ 0
  have mem (z : T) (h : X (z,i) ≠ 0) : z ∈ B :=
    mem_filter.mpr ⟨by_contra fun hz => h (hx z hz i),h⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image B Prod.fst ⟨x,mem x hn⟩
  have h := hmax (y+a) (mem _ (by rw [horizontal hx hc hk he i hi]; exact (mem_filter.mp hy).2))
  simp [a] at h

end Orientation.Ext.Range
