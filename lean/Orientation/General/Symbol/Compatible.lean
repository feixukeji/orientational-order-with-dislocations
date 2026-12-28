import Orientation.General.Symbol.Origin

/-! At a nontrivial character the circuit equations enforce the exact
Fourier gradient form, including the two independent diagonal slots. -/
noncomputable section
open Finset
namespace Orientation.Ext.Range
open Periodic (dir0 dir1 dir2)

variable {g : Geometry} {K : Kernel} {θ : V} {X : Mode}

private lemma compatible_axes (hn : wave θ a ≠ 1 ∨ wave θ b ≠ 1)
    (hc : ∀ i ∈ triangles g, ∀ l, curlMode θ X i l = 0) :
    ∃ v : Pol, (∀ l, X 0 l = (wave θ a - 1) * v l) ∧
      ∀ l, X 1 l = (wave θ b - 1) * v l := by
  have h (l : Axis) : (wave θ a - 1) * X 1 l = (wave θ b - 1) * X 0 l := by
    apply sub_eq_zero.mp
    rw [← curl_pair,hc 0 (tri0 _),hc 1 (tri1 _),add_zero]
  rcases hn with ha|hb
  · have he := sub_ne_zero.mpr ha
    refine ⟨fun l => X 0 l / (wave θ a-1),fun l => ?_,fun l => ?_⟩
    · rw [mul_div_cancel₀ _ he]
    · rw [← mul_div_assoc,← h,mul_div_cancel_left₀ _ he]
  · have he := sub_ne_zero.mpr hb
    refine ⟨fun l => X 1 l / (wave θ b-1),fun l => ?_,fun l => ?_⟩
    · rw [← mul_div_assoc,h,mul_div_cancel_left₀ _ he]
    · rw [mul_div_cancel₀ _ he]

theorem closed_mode (hn : wave θ a ≠ 1 ∨ wave θ b ≠ 1)
    (hc : ∀ i ∈ triangles g, ∀ l, curlMode θ X i l = 0) :
    ∃ v : Pol, ∀ i ∈ dirs g, X i = fun l => (wave θ (step i)-1) * v l := by
  obtain ⟨v,h₀,h₁⟩ := compatible_axes hn hc
  refine ⟨v,?_⟩
  intro i hi
  funext l
  fin_cases i
  · exact h₀ l
  · exact h₁ l
  · change X 2 l = (wave θ (b-a)-1) * v l
    have h := hc 0 (tri0 _) l
    rw [curl0,h₀,h₁] at h
    apply mul_left_cancel₀ (wave_ne_zero θ a)
    have he : wave θ a * wave θ (b-a) = wave θ b := by
      rw [← wave_add,show a+(b-a) = b by abel]
    rw [← mul_assoc,mul_sub,he]
    linear_combination h
  · change X 3 l = (wave θ (a+b)-1) * v l
    have h := hc 2 (tri2_of_dir3 hi) l
    rw [curl2,h₀,h₁] at h
    rw [wave_add]
    linear_combination -h

lemma nontrivial_vanish (hk : stable g K) (hn : wave θ a ≠ 1 ∨ wave θ b ≠ 1)
    (hc : ∀ i ∈ triangles g, ∀ l, curlMode θ X i l = 0)
    (he : symbolForm g K θ X = 0) : ∀ i ∈ dirs g, X i = 0 := by
  obtain ⟨v,hv⟩ := closed_mode hn hc
  have hz : v = 0 := by
    by_contra h
    exact (hk.2.2.2 θ hn v h).ne' ((symbol_congr g K θ hv).symm.trans he)
  intro i hi
  rw [hv i hi,hz]
  funext l
  simp

lemma vanished_shift {Y : Mode} {z : ℂ} (hs : InSlice g Y)
    (h : ∀ i ∈ dirs g, (Y + z • rotMode g) i = 0) : Y = 0 := by
  have hz := congrFun (h 0 (dir0 _)) 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hs.1,(rot_axis _).2,zero_add,mul_one,
    Pi.zero_apply] at hz
  subst z
  funext i
  by_cases hi : i ∈ dirs g
  · simpa using h i hi
  · exact hs.2 i hi

end Orientation.Ext.Range
