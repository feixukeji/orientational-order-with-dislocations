import Orientation.Square.Finite

/-! A bound for one triangle channel, even when the other triangle of its
square is omitted. This gives the uniform integrability bound for the spectrum. -/
noncomputable section
open Finset MeasureTheory
namespace Orientation.Ext.Square.Limit

def slotWork (i : Slot) (A : Region) (h : T → V) (s : Config) :=
  ∑ x ∈ A, dot (h x) (charge .square s x i)
def firstSlot (i : Slot) (v : T → V) (f : Face) :=
  if i = 4 ∨ i = (if f.2 then 0 else 1) then v f.1 else 0
def secondSlot (i : Slot) (v : T → V) (f : Face) :=
  if i = (if f.2 then 2 else 3) then v f.1 else 0

variable {Λ : Region}

lemma slot_eq (i : Slot) (A : Region) (h : T → V) (p : FixedDraw Λ) :
    slotWork i A h (state p) =
      -phase 0 (firstSlot i (cut A h)) (secondSlot i (cut A h)) p := by
  let f := fun x => dot (cut A h x) (charge .square (state p) x i)
  have he : slotWork i A h (state p) = ∑ᶠ x, f x := by
    rw [finsum_eq_sum_of_support_subset _ (s := A)]
    · exact sum_congr rfl fun x hx => by simp [f,cut,hx]
    exact fun x hx => by_contra fun hn => hx (by simp [f,cut,show x ∉ A from hn,dot])
  rw [he,finsum_eq_sum_of_support_subset _ (s := cells (.fixed Λ))]
  · rw [phase,panel_first]
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_sub,neg_sub,sub_neg_eq_add,
      panel,sum_product]
    rw [add_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [Fintype.sum_bool,Fintype.sum_bool]
    have hq := (circuit_pair (state p).2 x).1
    fin_cases i <;>
      norm_num [f,charge,firstSlot,secondSlot,first,second,← hq,point_add,dot]
    ring
  · intro x hx
    by_contra hn
    have hc := Ext.circuit_outside _ (slip_outside p) x hn
    exact hx (by simp [f,charge,hc,boundary_outside p x hn,dot])

lemma first_budget (i : Slot) (A : Region) (h : T → V) (S : Finset Edge) :
    ∑ e ∈ S, sq (Orientation.dual (firstSlot i (cut A h)) e) ≤ 12 * ∑ x ∈ A, sq (h x) := by
  let D := S.image Prod.fst
  let U := firstSlot i (cut A h)
  let M := ∑ x ∈ A, sq (h x)
  have hu (z : T) (j : Bool) : ∑ x ∈ D, sq (U (x-z,j)) ≤ M := by
    apply le_trans (b := ∑ x ∈ D, sq (cut A h (x-z)))
    · apply sum_le_sum
      intro x _
      simp only [U,firstSlot]
      split_ifs <;> first | exact le_rfl | rw [sq_zero]; exact sq_nonneg' _
    have hi : Function.Injective (fun x => x-z) := by intro x y h'; simpa using h'
    have hh := cut_sq A (D.image fun x => x-z) h
    rw [sum_image hi.injOn] at hh
    exact hh
  have hs : S ⊆ D ×ˢ (univ : Finset (Fin 3)) :=
    fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg' _)).trans
  rw [sum_product]
  have hd (x : T) :
      (∑ j : Fin 3, sq (Orientation.dual U (x,j))) ≤
        6 * sq (U (x,true)) + 2 * sq (U (x-b,false)) +
        2 * sq (U (x-a,false)) + 2 * sq (U (x,false)) := by
    have hh (u v : V) : sq (u-v) ≤ 2*sq u + 2*sq v := by
      simp [sq,dot]; nlinarith [sq_nonneg (u.1+v.1),sq_nonneg (u.2+v.2)]
    norm_num [Fin.sum_univ_three,Orientation.dual]
    linarith only [hh (U (x,true)) (U (x-b,false)),hh (U (x-a,false)) (U (x,true)),
      hh (U (x,true)) (U (x,false))]
  apply (sum_le_sum (s := D) fun x _ => hd x).trans
  have ht := hu 0 true
  have hf := hu 0 false
  simp only [sub_zero] at ht hf
  simp only [sum_add_distrib,← mul_sum]
  change _ ≤ 12*M
  linarith only [ht,hf,hu b false,hu a false]

lemma second_budget (i : Slot) (A : Region) (h : T → V) :
    siteCost Λ (secondSlot i (cut A h)) ≤ 2 * ∑ x ∈ A, sq (h x) := by
  rw [siteCost,panel,sum_product]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cut_sq A (cells (.fixed Λ)) h) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [Fintype.sum_bool,two_mul]
  apply add_le_add <;> simp only [secondSlot] <;> split_ifs <;>
    first | exact le_rfl | rw [sq_zero]; exact sq_nonneg' _

theorem slot_moment {ν : Dir → ℝ} {w : Core} {β C ε : ℝ}
    (hc : Characteristic Λ ν w β C ε) (hn : Normalized .square (.fixed Λ) (.springs ν) w β)
    (hb : 0 < β) (hC : 0 ≤ C) (he : 0 ≤ ε) (i : Slot) (A : Region) (h : T → V) :
    Integrable (fun p => ρ Λ ν w β p * slotWork i A h (state p)^2) (ref Λ) ∧
      law Λ ν w β (fun s => slotWork i A h s ^ 2) ≤ 28*ε * ∑ x ∈ A, sq (h x) := by
  obtain ⟨hi,hu⟩ := hc.moment hn hb hC he 0 _ (secondSlot i (cut A h)) _
    (scaled_ordinary (first_budget i A h))
  change _ ∧ avg ν w β (fun p : FixedDraw Λ => slotWork i A h (state p)^2) ≤ _
  simp_rw [slot_eq,neg_sq]
  refine ⟨hi,hu.trans ?_⟩
  rw [show stressCost Λ 0 = 0 by simp [stressCost],mul_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_left (second_budget (Λ := Λ) i A h) he]

end Orientation.Ext.Square.Limit
