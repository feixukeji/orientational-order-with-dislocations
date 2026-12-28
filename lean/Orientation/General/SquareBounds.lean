import Orientation.General.SquareIntegral
import Orientation.Square.Strain

/-! Distortion, orientation, square boundary charge and strain response. -/
noncomputable section
open Real MeasureTheory Finset
namespace Orientation.Ext.Square
variable {Λ : Region} {ν : Dir → ℝ} {w : Core} {β C ε : ℝ}

section
variable (hc : Characteristic Λ ν w β C ε)
  (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
  (hb : 0 < β) (hC : 0 ≤ C) (he : 0 ≤ ε)
include hc hn hb hC he

theorem Characteristic.charge :
    ChargeBound .square (.fixed Λ) (law Λ ν w β) (2 * ε) := by
  intro A u
  obtain ⟨h,H,_,hh,hb',hm⟩ := face_phase Λ A u
  change avg ν w β (fun p : FixedDraw Λ => faceWork .square (.fixed Λ) A u (state p)^2) ≤ _
  simp_rw [hh]
  apply (hc.moment hn hb hC he 0 h 0 H hb').2.trans
  simp only [stressCost,siteCost,Pi.zero_apply,sq_zero,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,mul_zero,add_zero,zero_add]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem Characteristic.response (hν : ∀ i, 0 < ν i) (hΛ : Λ.Nonempty) :
    Response .square (.fixed Λ) (.springs ν) w β (strainConstant ν) (2*ε) := by
  apply response_of_work hn hb (Finset.card_pos.mpr hΛ)
  intro F
  obtain ⟨h,g,H,_,hh,hb',hm⟩ := strain_phase_bound hν Λ F
  change avg ν w β (fun p : FixedDraw Λ =>
    strainWork .square (.fixed Λ) (.springs ν) F (state p)^2) ≤ _
  simp_rw [hh]
  apply (hc.moment hn hb hC he 0 h g H hb').2.trans
  rw [show stressCost Λ 0 = 0 by simp [stressCost],mul_zero,zero_add,size]
  linarith only [mul_le_mul_of_nonneg_left hm he]

theorem Characteristic.edge_moment (ht : ε ≤ C/β) (A : Finset Bond) (G : Field) :
    let X := fun p : FixedDraw Λ =>
      ∑ e ∈ A, dot (G e) (distortion .square (.fixed Λ) (state p) e)
    Integrable (fun p => ρ Λ ν w β p * X p ^ 2) (ref Λ) ∧
      avg ν w β (fun p => X p ^ 2) ≤ 6752*C/β * ∑ e ∈ A, sq (G e) := by
  obtain ⟨s,h,g,H,hH,hh,hb',hm⟩ := edge_phase Λ A G
  dsimp only
  simp_rw [hh]
  obtain ⟨hi,hu⟩ := hc.moment hn hb hC he s h g H hb'
  refine ⟨hi,hu.trans ?_⟩
  have hg : 0 ≤ siteCost Λ g := sum_nonneg fun _ _ => sq_nonneg' _
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hm (div_nonneg hC hb.le),
    mul_le_mul_of_nonneg_right ht (add_nonneg hH hg)]

theorem Characteristic.edge (ht : ε ≤ C/β) :
    EdgeBound .square (.fixed Λ) (law Λ ν w β) (6752*C) β :=
  fun A _ G => (hc.edge_moment hn hb hC he ht A G).2

omit hc hn hb hC he in
private lemma unit_card (x : T) : (unitStar .square (.fixed Λ) x).card = 4 := by
  have hh : unitStar .square (.fixed Λ) x =
      ({(x,0),(x-a,0),(x,1),(x-b,1)} : Finset Bond) := by
    ext e
    simp [unitStar,starAt,step]
    tauto
  rw [hh]
  have ha : x ≠ x-a := by intro hx; have := congrArg Prod.fst hx; simp [a] at this; omega
  have hb' : x ≠ x-b := by intro hx; have := congrArg Prod.snd hx; simp [b] at this; omega
  simp [ha,hb']

theorem Characteristic.rotation (ht : ε ≤ C/β) (x : T) :
    let f := fun p : FixedDraw Λ => omega .square (.fixed Λ) x (state p)
    Integrable (fun p => ρ Λ ν w β p * f p ^ 2) (ref Λ) ∧
      avg ν w β (fun p => f p ^ 2) ≤ 6752*C/β := by
  let A := unitStar .square (.fixed Λ) x
  have hr (e : Bond) (he : e ∈ A) : sq (R .square e) = 1 := by
    have hd : e.2 = 0 ∨ e.2 = 1 := by
      rcases e with ⟨y,i⟩
      simp [A,unitStar,starAt,step] at he
      simp only
      tauto
    rcases hd with h|h <;> norm_num [R,sq,dot,J,h]
  have hsum : (∑ e ∈ A, sq (R .square e)) = 4 := by
    rw [sum_congr rfl hr,sum_const,nsmul_eq_mul,unit_card]
    norm_num
  let f := fun p : FixedDraw Λ => ∑ e ∈ A,
    dot (R .square e) (distortion .square (.fixed Λ) (state p) e)
  have hf (p : FixedDraw Λ) : omega .square (.fixed Λ) x (state p) ^ 2 = 1/16 * f p ^ 2 := by
    unfold omega f A
    rw [unit_card]; push_cast; ring
  obtain ⟨hi,hu⟩ := hc.edge_moment hn hb hC he ht A (R .square)
  rw [hsum] at hu
  dsimp only
  simp_rw [hf,mul_left_comm (ρ Λ ν w β _) (1/16)]
  refine ⟨hi.const_mul _,?_⟩
  rw [show avg ν w β (fun p => 1/16 * f p^2) = 1/16 * avg ν w β (fun p => f p^2) by
    unfold avg
    simp_rw [mul_left_comm (ρ Λ ν w β _) (1/16),integral_const_mul,mul_div_assoc]]
  change avg ν w β (fun p => f p^2) ≤ _ at hu
  rw [mul_div_assoc] at hu ⊢
  linarith [div_nonneg hC hb.le]

end
end Orientation.Ext.Square
