import Orientation.General.Box.Work
import Orientation.General.Gaussian

/-! Removing the simultaneously tested modes from the elastic energy
leaves a nonnegative quadratic form on the finite extension array. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint

abbrev Values (G : Grid) := ↥G.E → ℝ
def values (G : Grid) (X : Edge → V) : G.Values := fun e => P X e
def normForm (G : Grid) : QuadraticForm ℝ G.Values :=
  ∑ i : ↥G.E, QuadraticMap.linMulLin (LinearMap.proj i) (LinearMap.proj i)

lemma normForm_eq (G : Grid) (x : G.Values) : G.normForm x = ∑ e, x e^2 := by
  simp [normForm,QuadraticMap.linMulLin,pow_two]

def readAt (G : Grid) (e : Edge) : G.Values →ₗ[ℝ] ℝ :=
  if h : G.edge e ∈ G.E then LinearMap.proj ⟨_,h⟩ else 0
def testMap (G : Grid) (p : Face) (t : ℕ) (w : Jet) : G.Values →ₗ[ℝ] ℝ :=
  ∑ e ∈ ringEdges p t w, stressOf w e • G.readAt e

lemma readAt_eq (G : Grid) (e : Edge) (x : G.Values) :
    G.readAt e x = if h : G.edge e ∈ G.E then x ⟨_,h⟩ else 0 := by
  unfold readAt
  split <;> rfl

variable {G : Grid} {B : Finset Block} {k t : ℕ} {p : Face} {b : Block} {w : Jet} {l : Slope}

lemma test_value (h : G.Shape B k b t p l w) {M : T →+ T} {X : Edge → V} {q : Charges}
    (hx : G.Realizes M X q) :
    G.testMap p t w (G.values X) = -G.evaluate M p w q := by
  rw [← h.work hx,testMap,LinearMap.sum_apply]
  refine sum_congr rfl fun e he => ?_
  simp only [LinearMap.smul_apply,smul_eq_mul,readAt_eq,h.inside e he,↓reduceDIte,values]

def normalizedMap (G : Grid) (k : ℕ) (B : Finset Block) (M : T →+ T)
    (W : G.Index k B → Jet) (i : G.Index k B) : G.Values →ₗ[ℝ] ℝ :=
  (-G.evaluate M (mark i) (W i) i.1.val.q)⁻¹ • G.testMap (mark i) (stage i) (W i)

def residual (G : Grid) (k : ℕ) (B : Finset Block) (M : T →+ T) (W : G.Index k B → Jet) :=
  G.normForm - stressConstant⁻¹ • (∑ i : G.Index k B, QuadraticMap.linMulLin
    (G.normalizedMap k B M W i) (G.normalizedMap k B M W i))

lemma residual_eq (M : T →+ T) (W : G.Index k B → Jet) (x : G.Values) :
    G.residual k B M W x = G.normForm x -
      stressConstant⁻¹ * ∑ i, (G.normalizedMap k B M W i x)^2 := by
  simp [residual,QuadraticMap.linMulLin,pow_two]

variable {M : T →+ T} {L : G.Index k B → Slope} {W : G.Index k B → Jet}
  (hs : ∀ i, G.Shape B k i.1.val (stage i) (mark i) (L i) (W i))
  (ha : ∀ i, 1 ≤ G.evaluate M (mark i) (W i) i.1.val.q)
include hs ha

theorem residual_nonneg
    (hc : ∀ i, ∑ e ∈ ringEdges (mark i) (stage i) (W i), stressOf (W i) e ^ 2 ≤ stressConstant)
    (x : G.Values) : 0 ≤ G.residual k B M W x := by
  let D := fun i : G.Index k B => (ringEdges (mark i) (stage i) (W i)).image G.edge
  let f := fun e => if h : e ∈ G.E then (x ⟨e,h⟩)^2 else 0
  have hf (e) : 0 ≤ f e := by unfold f; split <;> positivity
  have hd : (↑(univ : Finset (G.Index k B)) : Set _).PairwiseDisjoint D := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro e hei hej
    obtain ⟨e',he',heq⟩ := mem_image.mp hei
    obtain ⟨f',hf',hfq⟩ := mem_image.mp hej
    obtain ⟨hb,ht,hp⟩ := (hs i).unique (hs j) he' hf' (heq.trans hfq.symm)
    exact hn (event_inj hb ht hp)
  have hb (i) : (G.normalizedMap k B M W i x)^2 ≤ stressConstant * ∑ e ∈ D i, f e := by
    rw [normalizedMap,LinearMap.smul_apply,smul_eq_mul,mul_pow,inv_pow,neg_sq]
    have hh := ha i
    apply le_trans (mul_le_of_le_one_left (sq_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hh)))
    unfold D
    rw [testMap,LinearMap.sum_apply,sum_image (hs i).injective]
    simp only [LinearMap.smul_apply,smul_eq_mul]
    apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    refine mul_le_mul (hc i) ?_ (sum_nonneg fun _ _ => sq_nonneg _) stressConstant_pos.le
    exact le_of_eq (sum_congr rfl fun e he => by
      simp only [readAt_eq,f,(hs i).inside e he,↓reduceDIte])
  have hu : univ.biUnion D ⊆ G.E := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨e',he',rfl⟩ := mem_image.mp hi
    exact (hs i).inside _ he'
  rw [residual_eq,sub_nonneg,inv_mul_le_iff₀ stressConstant_pos]
  apply (sum_le_sum (s := univ) fun i _ => hb i).trans
  rw [← mul_sum,← sum_biUnion hd]
  apply mul_le_mul_of_nonneg_left _ stressConstant_pos.le
  apply (sum_le_sum_of_subset_of_nonneg hu (fun e _ _ => hf e)).trans_eq
  rw [normForm_eq,← sum_attach]
  exact sum_congr rfl fun e _ => by simp [f,e.property]

theorem normalized_value {X : Edge → V} {q : Charges} (hx : G.Realizes M X q)
    (c : ↥B → ℤ) (he : q = ∑ j, c j • labels B j) (i : G.Index k B) :
    G.normalizedMap k B M W i (G.values X) = (c i.1:ℝ) := by
  have hv := test_value (hs i) hx
  rw [he,map_sum,Finset.sum_eq_single i.1] at hv
  · rw [normalizedMap,LinearMap.smul_apply,smul_eq_mul,hv,map_zsmul,zsmul_eq_mul]
    have hn := zero_lt_one.trans_le (ha i)
    unfold labels
    field_simp
  · intro j _ hj
    rw [map_zsmul,show G.evaluate M (mark i) (W i) (labels B j) = 0 from
      (hs i).other M j.property (fun h => hj (Subtype.ext h.symm)),smul_zero]
  · simp

theorem residual_value {X Y : Edge → V} {q r : Charges} (hx : G.Realizes M X q)
    (hy : G.Realizes M Y r) (c : ↥B → ℤ) (he : q-r = ∑ j, c j • labels B j) :
    G.residual k B M W (G.values X-G.values Y) =
      G.normForm (G.values X-G.values Y) -
        stressConstant⁻¹ * ∑ b : ↥B, (G.countAt k b.val:ℝ)*(c b:ℝ)^2 := by
  have hr : G.Realizes M (X-Y) (q-r) := by
    refine ⟨fun e => by simp [hx.agree,hy.agree],fun f hf => ?_⟩
    have hd : curl (X-Y) f = curl X f - curl Y f := by
      simp only [curl,Pi.sub_apply]; split <;> abel
    rw [hd,hx.cycle _ hf,hy.cycle _ hf,Pi.sub_apply,map_sub,lat_sub]; abel
  have hh : G.values (X-Y) = G.values X - G.values Y := by
    funext e; simp [values,P,dot]; ring
  rw [residual_eq,← hh]
  simp_rw [normalized_value hs ha hr c he]
  simp [Index,Fintype.sum_sigma,countAt]

end Orientation.Ext.Grid
