import Orientation.Free.Geometry.Gauge
import Orientation.Square.Korn

/-! Exactness with abelian coefficients on the closed parallelogram,
and the full real-rotation orbit of a pinned draw. -/
noncomputable section
open Finset
open Orientation.Ext.Periodic (turn dir0 dir1)
namespace Orientation.Ext.Free

variable {g : Geometry} {n : ℕ} {M : Type} [AddCommGroup M]

/-- Integrate along the bottom row, then vertically in the chosen column. -/
def primitive (X : Bond → M) (x : T) :=
  (∑ i ∈ range x.1.toNat, X (((i:ℤ),0),0)) +
    ∑ j ∈ range x.2.toNat, X ((x.1,(j:ℤ)),1)

@[simp] lemma primitive_zero (X : Bond → M) : primitive X 0 = 0 := by simp [primitive]

lemma primitive_vertical (X : Bond → M) (x : T) (hx : 0 ≤ x.2) :
    inc (primitive X) (x,1) = X (x,1) := by
  have he : (x.2+1).toNat = x.2.toNat + 1 := by omega
  simp [inc,primitive,b,he,sum_range_succ,Int.toNat_of_nonneg hx]

lemma primitive_horizontal (X : Bond → M) (h : ∀ y ∈ box n, boundary X y = 0)
    (x : T) (hx : x ∈ vertices n) (ha : x+a ∈ vertices n) :
    inc (primitive X) (x,0) = X (x,0) := by
  simp [vertices,box,a] at hx ha
  have he : (x.1+1).toNat = x.1.toNat + 1 := by omega
  let f := fun j : ℕ => X ((x.1,(j:ℤ)),0)
  have hh (j) (hj : j ∈ range x.2.toNat) :
      X ((x.1+1,(j:ℤ)),1) - X ((x.1,(j:ℤ)),1) = f (j+1) - f j := by
    have hy : (x.1,(j:ℤ)) ∈ box n := by simp [box] at hj ⊢; omega
    have ht := h _ hy
    simp [boundary,a,b,sub_eq_zero] at ht
    simp only [f,Nat.cast_add,Nat.cast_one]
    rw [← ht]; abel
  have hv := sum_congr rfl hh
  rw [sum_sub_distrib,sum_range_sub] at hv
  simp only [f,Int.toNat_of_nonneg hx.2.1,Nat.cast_zero,Prod.mk.eta] at hv
  simp only [inc,Periodic.step0,primitive,Prod.fst_add,Prod.snd_add,a,add_zero,
    he,sum_range_succ,Int.toNat_of_nonneg hx.1.1]
  rw [sub_eq_iff_eq_add.mp hv]
  abel

theorem closed_potential (X : Bond → M)
    (hc : ∀ x ∈ box n, ∀ i ∈ triangles g, circuit X x i = 0) :
    ∀ e ∈ active g n, X e = inc (primitive X) e := by
  have h (x) (hx : x ∈ box n) : boundary X x = 0 := by
    rw [← (Square.circuit_pair X x).1,hc x hx 0 (by cases g <;> simp [triangles]),
      hc x hx 1 (by cases g <;> simp [triangles]),add_zero]
  have hh (x) (hx : (x,0) ∈ active g n) : X (x,0) = inc (primitive X) (x,0) := by
    obtain ⟨ht,_,he⟩ := (active_iff _).mp hx
    exact (primitive_horizontal X h x ht he).symm
  have hv (x) (hx : (x,1) ∈ active g n) : X (x,1) = inc (primitive X) (x,1) := by
    have ht := (active_iff _).mp hx |>.1
    simp [vertices,box] at ht
    exact (primitive_vertical X x ht.2.1).symm
  rintro ⟨x,i⟩ hi
  fin_cases i
  · exact hh x hi
  · exact hv x hi
  · have hx : x-a ∈ box n := by
      simp [active_iff,vertices,box,a,b] at hi ⊢; omega
    have eh := cell_edges g hx
    have he := (hc (x-a) hx 0 (by cases g <;> simp [triangles])).trans
      (circuit_inc (primitive X) (x-a) 0).symm
    norm_num [circuit,hh _ eh.1,hv _ eh.2.1] at he
    exact he
  · have ht : 2 ∈ triangles g := by
      have := ((active_iff _).mp hi).2.1
      cases g <;> norm_num [dirs,triangles] at *
    have hx : x ∈ box n := by simp [active_iff,vertices,box,a,b] at hi ⊢; omega
    have eh := cell_edges g hx
    have he := (hc x hx 2 ht).trans (circuit_inc (primitive X) x 2).symm
    norm_num [circuit,hh _ eh.1,hv _ eh.2.2.2.2] at he
    exact he

lemma constant_on_box (u : T → M) (h : ∀ e ∈ active g n, inc u e = 0)
    (x : T) (hx : x ∈ vertices n) : u x = u 0 := by
  apply box_induction (P := fun x => u x = u 0) rfl _ _ hx
  · intro y hy hz he
    exact (sub_eq_zero.mp (h (y,0) ((active_iff _).mpr ⟨hy,dir0 g,hz⟩))).trans he
  · intro y hy hz he
    exact (sub_eq_zero.mp (h (y,1) ((active_iff _).mpr ⟨hy,dir1 g,hz⟩))).trans he

lemma circuit_congr {X Y : Bond → M} (h : ∀ e ∈ active g n, X e = Y e)
    (x : T) (hx : x ∈ box n) (i : Dir) (hi : i ∈ triangles g) :
    circuit X x i = circuit Y x i := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := cell_edges g hx
  have hd (hj : (2:Dir) = i ∨ (3:Dir) = i) : (x,3) ∈ active g n := by
    have ht : 3 ∈ dirs g := by
      rcases hj with rfl | rfl <;> cases g <;> norm_num [triangles,dirs] at *
    simp [box] at hx
    simp [active_iff,ht,vertices,box,a,b]
    omega
  fin_cases i
  · norm_num [circuit,h _ h₀,h _ h₁,h _ h₂]
  · norm_num [circuit,h _ h₂,h _ h₃,h _ h₄]
  · norm_num [circuit,h _ h₀,h _ h₄,h _ (hd (Or.inl rfl))]
  · norm_num [circuit,h _ h₁,h _ h₃,h _ (hd (Or.inr rfl))]

lemma proj_circuit (p : Sample g n) (x : T) (i : Dir) :
    circuit (proj g n p) x i = -point g (circuit (fill g n p).2 x i) :=
  (remove_circuit g n (field g n p) x i).trans (circuit_raw g (fill g n p) x i)

lemma fill_slip (p : Sample g n) (e : ↥(active g n)) : (fill g n p).2 e = p.1 e := by
  simp [fill,install,show rep (.free n) e = e from rfl,e.property]

lemma fill_site (p : Sample g n) (x : ↥(mobile (.free n))) :
    (fill g n p).1 x = p.2 x := by simp [fill,install,reduce,x.property]

lemma field_injective (p q : Sample g n) (hs : p.1 = q.1)
    (he : ∀ e ∈ active g n, field g n p e = field g n q e) : p = q := by
  let u := fun x => phys g ((fill g n p).1 x) - phys g ((fill g n q).1 x)
  have hu (e) (h : e ∈ active g n) : inc u e = 0 := by
    have hh : (fill g n p).2 e = (fill g n q).2 e := by
      exact (fill_slip p ⟨e,h⟩).trans ((congrFun hs _).trans (fill_slip q ⟨e,h⟩).symm)
    have h' := he e h
    simp only [field,raw,hh,sub_left_inj,inc] at h'
    simp only [inc,u]
    rw [sub_eq_iff_eq_add.mp h']; abel
  apply Prod.ext hs
  funext x
  have ht := constant_on_box u hu x (mem_erase.mp x.property).2
  have h0 : u 0 = 0 := by simp [u,fill,install,reduce,mobile]
  rw [h0] at ht
  apply Periodic.phys_injective g
  rw [← fill_site p x,← fill_site q x]
  exact sub_eq_zero.mp ht

theorem orbit_iff (hn : 0 < n) (p q : Sample g n) :
    (∀ e ∈ active g n, proj g n p e = proj g n q e) ↔
      ∃ (m : SiteShift (mobile (.free n))) (r : ℝ),
        q = gaugeMap g n (0,m) + (rotation g n r + p) := by
  constructor
  · intro he
    let X := (fill g n q).2 - (fill g n p).2
    have hc (x) (hx : x ∈ box n) (i) (hi : i ∈ triangles g) : circuit X x i = 0 := by
      have h := circuit_congr he x hx i hi
      rw [proj_circuit,proj_circuit,neg_inj] at h
      unfold X
      exact (circuit_sub _ _ _ _).trans (sub_eq_zero.mpr (Periodic.lattice_injective g h).symm)
    let m : SiteShift (mobile (.free n)) := fun x => primitive X x
    let r := theta g n q - theta g n p
    have hm (x) (hx : x ∈ vertices n) : zeroExtend m x = primitive X x := by
      by_cases hz : x = 0
      · simp [hz,zeroExtend,mobile]
      · simp [zeroExtend,m,show x ∈ mobile (.free n) from mem_erase.mpr ⟨hz,hx⟩]
    refine ⟨m,r,field_injective _ _ ?_ ?_⟩
    · funext e
      rw [← fill_slip,← fill_slip,gauge_slip _ _ _ e.property,rotation,shift_slips]
      have hx := closed_potential X hc e e.property
      obtain ⟨h₀,_,h₁⟩ := (active_iff _).mp e.property
      rw [inc,hm _ h₁,hm _ h₀]
      exact sub_eq_iff_eq_add.mp hx
    · intro e h
      rw [gauge_field _ _ _ h,rotation_raw _ _ _ h]
      have hh : field g n p e - theta g n p • R g e =
          field g n q e - theta g n q • R g e := he e h
      rw [sub_eq_iff_eq_add.mp hh]
      simp only [r,Int.cast_zero,zero_smul,sub_smul]
      abel
  · rintro ⟨m,r,rfl⟩ e h
    exact (rotation_proj hn p r e h).symm.trans
      (proj_gauge hn (show gaugeMap g n (0,m) ∈ gauge g n from ⟨_,rfl⟩) _ e h)

end Orientation.Ext.Free
