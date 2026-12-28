import Orientation.General.Gibbs.Kernel

/-! Local variations of a finite-range quadratic energy. Each pair of
updated bonds is counted with half weight, whereas a pair crossing the
boundary is counted once. No decay is needed for either exterior field. -/
noncomputable section
open Finset
namespace Orientation.Ext.Range.Gibbs

variable {g : Geometry} {K : Kernel} {Λ Δ : Region} {X Y : Field}

/-- Equality off the updated bonds, restricted to actual directions. -/
def SameExterior (g : Geometry) (Λ : Region) (X Y : Field) : Prop :=
  ∀ e : Bond, e.2 ∈ dirs g → e ∉ active g Λ → X e = Y e

lemma outer_raw (s : Config) (p : FixedDraw g Λ) :
    SameExterior g Λ (raw g (fill g Λ s p)) (raw g s) := by
  intro e hi he
  have h : e.1 ∉ Λ ∧ e.1 + step e.2 ∉ Λ := not_or.mp fun hm => he ((bond_mem _).mpr ⟨hi,hm⟩)
  simp [raw,inc,fill,h,he]

lemma convolve_congr (g : Geometry) (K : Kernel) (e : Bond)
    (he : ∀ f : Bond, f.2 ∈ dirs g → X f = Y f) :
    convolve g K X e = convolve g K Y e := by
  exact sum_congr rfl fun z _ => sum_congr rfl fun j hj =>
    congrArg (action (K.block z e.2 j)) (he (e.1+z,j) hj)

lemma convolve_sub (g : Geometry) (K : Kernel) (X Y : Field) (e : Bond) :
    convolve g K (X-Y) e = convolve g K X e - convolve g K Y e := by
  simp only [convolve,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun j _ => ?_
  ext <;> simp [action] <;> ring

def mask (g : Geometry) (Λ : Region) (X : Field) : Field :=
  fun e => if e ∈ active g Λ then X e else 0

def halfInside (g : Geometry) (Λ : Region) (X : Field) : Field :=
  fun e => if e ∈ active g Λ then (1/2:ℝ) • X e else X e

lemma convolve_halfInside (g : Geometry) (K : Kernel) (Λ : Region) (X : Field) (e : Bond) :
    convolve g K (halfInside g Λ X) e =
      convolve g K X e - (1/2:ℝ) • convolve g K (mask g Λ X) e := by
  rw [← convolve_half,← convolve_sub]
  congr 2
  funext f
  by_cases h : f ∈ active g Λ
  · ext <;> simp [mask,halfInside,h] <;> ring
  · simp [mask,halfInside,h]

/-- Rewrite the masked convolution as a sum over the updated bonds.
Using `coeff` also covers the case of a nonsymmetric support set. -/
lemma convolve_mask (g : Geometry) (K : Kernel) (Λ : Region) (Y : Field) (e : Bond) :
    convolve g K (mask g Λ Y) e = ∑ f ∈ active g Λ,
      action (coeff K (f.1-e.1) e.2 f.2) (Y f) := by
  let shift := fun p : Bond => (e.1+p.1,p.2)
  let S := (K.support ×ˢ dirs g).image shift
  let F := fun f : Bond => action (coeff K (f.1-e.1) e.2 f.2) (Y f)
  have hi : Function.Injective shift := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    simpa [shift] using he
  have hs : (∑ f ∈ S, if f ∈ active g Λ then F f else 0) = ∑ f ∈ active g Λ, F f := by
    rw [← sum_filter]
    apply sum_subset (fun f hf => (mem_filter.mp hf).2)
    intro f hf h
    have ht : f.1-e.1 ∉ K.support := by
      intro hz
      apply h
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(f.1-e.1,f.2),mem_product.mpr
        ⟨hz,(bond_mem f).mp hf |>.1⟩,?_⟩,hf⟩
      simp [shift]
    simp [F,coeff,ht,action]
  change _ = ∑ f ∈ active g Λ, F f
  rw [← hs]
  unfold S
  rw [sum_image hi.injOn,sum_product]
  refine sum_congr rfl fun z hz => sum_congr rfl fun j _ => ?_
  by_cases h : (e.1+z,j) ∈ active g Λ <;> simp [mask,F,shift,h,coeff,hz,action]

def pairing (g : Geometry) (K : Kernel) (Λ : Region) (X Y : Field) :=
  ∑ e ∈ active g Λ, dot (X e) (convolve g K Y e)

def internal (g : Geometry) (K : Kernel) (Λ : Region) (X Y : Field) :=
  pairing g K Λ X (mask g Λ Y)

lemma internal_symm (hk : stable g K) (Λ : Region) (X Y : Field) :
    internal g K Λ X Y = internal g K Λ Y X := by
  simp only [internal,pairing,convolve_mask,dot_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => sum_congr rfl fun e he => ?_
  rw [← dot_action,← dot_action,sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  rw [hk.1 (f.1-e.1) e.2 (bond_dir he) f.2 (bond_dir hf),neg_sub]
  ring

lemma pairing_sub (g : Geometry) (K : Kernel) (Λ : Region) (X Y Z : Field) :
    pairing g K Λ (X-Y) Z = pairing g K Λ X Z - pairing g K Λ Y Z := by
  rw [pairing,pairing,pairing,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp [dot]; ring

lemma internal_change (he : SameExterior g Λ X Y) (K : Kernel) (Z : Field) :
    internal g K Λ Z X - internal g K Λ Z Y =
      pairing g K Λ Z X - pairing g K Λ Z Y := by
  have hh (e : Bond) : convolve g K (mask g Λ X - mask g Λ Y) e = convolve g K (X-Y) e := by
    apply convolve_congr
    intro f hf
    by_cases h : f ∈ active g Λ
    · simp [mask,h]
    · simp [mask,h,he _ hf h]
  have hd (u v w : V) : dot u v - dot u w = dot u (v-w) := by simp [dot]; ring
  simp only [internal,pairing,← sum_sub_distrib,hd,← convolve_sub,hh]

lemma elastic_eq (g : Geometry) (K : Kernel) (Λ : Region) (X : Field) :
    localElastic g (.fixed Λ) (.quadratic K) X =
      pairing g K Λ X X - internal g K Λ X X / 2 := by
  change pairing g K Λ X (halfInside g Λ X) = _
  simp only [internal,pairing,sum_div,← sum_sub_distrib,convolve_halfInside]
  exact sum_congr rfl fun _ _ => by simp [dot]; ring

def increment (g : Geometry) (K : Kernel) (X Y : Field) (e : Bond) :=
  (dot (X e - Y e) (convolve g K X e) + dot (X e - Y e) (convolve g K Y e)) / 2

theorem local_variation (hk : stable g K) (he : SameExterior g Λ X Y) :
    localElastic g (.fixed Λ) (.quadratic K) X - localElastic g (.fixed Λ) (.quadratic K) Y =
      ∑ e ∈ active g Λ, increment g K X Y e := by
  have hh : (∑ e ∈ active g Λ, increment g K X Y e) =
      (pairing g K Λ (X-Y) X + pairing g K Λ (X-Y) Y)/2 := by
    simp only [increment,pairing,Pi.sub_apply,sum_add_distrib,← sum_div]
  rw [elastic_eq,elastic_eq,hh,pairing_sub,pairing_sub]
  linarith only [internal_symm hk Λ X Y,internal_change he K X,internal_change he K Y]

theorem variation_region (hk : stable g K) (h : Λ ⊆ Δ) (he : SameExterior g Λ X Y) :
    localElastic g (.fixed Δ) (.quadratic K) X - localElastic g (.fixed Δ) (.quadratic K) Y =
      localElastic g (.fixed Λ) (.quadratic K) X - localElastic g (.fixed Λ) (.quadratic K) Y := by
  have hs : active g Λ ⊆ active g Δ := biUnion_subset_biUnion_of_subset_left _ h
  have hd : SameExterior g Δ X Y := fun e hi ho => he e hi (mt (@hs e) ho)
  rw [local_variation hk hd,local_variation hk he]
  exact (sum_subset hs (fun e hm hn => by simp [increment,he e (bond_dir hm) hn,dot])).symm

end Orientation.Ext.Range.Gibbs
