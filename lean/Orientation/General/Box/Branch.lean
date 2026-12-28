import Orientation.General.Box.Budget

/-! Charging the dyadic annuli and comparing the elastic factor for a
single terminal product. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint
variable {G : Grid} {B : Finset Block} {k : ℕ} {h : Face → V} {H u t : ℝ}

def multiplicities (G : Grid) (k : ℕ) (B : Finset Block) (i : ↥B) := G.countAt k i.val
def weights (B : Finset Block) (i : ↥B) := i.val.K
def factorsAt (G : Grid) (k : ℕ) (B : Finset Block) (β : ℝ) :=
  damp (weights B) (G.multiplicities k B) (2*β) stressConstant

lemma phase_cost (hb : ∀ b ∈ B, G.finalAt u k b) (hp : packing B)
    (hh : G.Budget h H) (ht : 8 ≤ t) {z : ↥B → ℝ}
    (hz : ∀ i, |z i| ≤ exp (-t*(weightSq G.F (labels B i) + G.order i.val))) :
    ∃ δ : ↥B → ℝ, (∀ i, ∃ n : ℤ, probe G.F h (labels B i) = δ i + n * (2*π)) ∧
      branchCost z δ ≤ 21600 * exp (-t/2) * H := by
  have hs (i : ↥B) := (hb _ i.property).1
  choose o ho using fun i => (hs i).1
  have hinj : Function.Injective o := by
    intro i j he
    by_contra hn
    have hd := hp i.property j.property (fun hv => hn (Subtype.ext hv))
    exact disjoint_left.mp hd (ho i) (he.symm ▸ ho j)
  obtain ⟨R,hr,c,hc,hH,he⟩ := hh.cost
  let J := fun i : ↥B => G.order i.val
  let M := fun i => ∑ e ∈ G.vicinity (o i) (J i), c e
  have hm (i) : 0 ≤ M i := sum_nonneg fun _ _ => hc _
  have hM : ∑ i, decay (J i) * M i ≤ 100 * H :=
    weighted hinj (fun i => (hs i).2.1 (ho i)) J c hc hH
  choose δ hδ hd using fun i : ↥B => phase_one (hb _ i.property) (ho i) hh R hr (M i) (hm i)
    (fun e hh' => (he e).trans (single_le_sum (f := c) (fun a _ => hc a)
      (mem_image_of_mem _ (mem_product.mpr ⟨hh',mem_univ _⟩))))
  refine ⟨δ,hδ,?_⟩
  calc
    _ ≤ 216 * exp (-t/2) * ∑ i, decay (J i) * M i := by
      rw [branchCost,mul_sum]
      apply sum_le_sum
      intro i _
      have hw : 1 ≤ weightSq G.F (labels B i) :=
        (show (1:ℝ) ≤ i.val.S.card by exact_mod_cast card_pos.mpr (hs i).1).trans (card_weight (hs i))
      have hh' := absorb ht hw (le_refl (J i:ℝ)) (hz i)
      have hi : δ i ^ 2 ≤ 144 * ((2:ℝ)^J i)^2 * weightSq G.F (labels B i)^2 * M i := hd i
      linarith only [mul_le_mul_of_nonneg_right hh' (hm i),
        mul_le_mul_of_nonneg_left hi (abs_nonneg (z i))]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hM (exp_nonneg (-t/2))]

variable {ι : Type} [Fintype ι] {M : T →+ T} {X : ι → Edge → V} {q : ι → Charges}
  {β : ℝ}

def elastic (G : Grid) (X : ι → Edge → V) (β : ℝ) (i j : ι) :=
  exp (-β * G.normForm (G.values (X i)-G.values (X j)) / 2)

theorem branch (hM : Function.Injective M) (hx : ∀ i, G.Realizes M (X i) (q i))
    (hk : wide k) (hs : G.apartAt k B)
    (hb : ∀ b ∈ B, sound G.F b ∧ G.cuts k b) (ht : 0 < β)
    (δ : ↥B → ℝ) (hz : ∀ i, |G.factorsAt k B β i| ≤ 1/4)
    (hd : ∀ i, ∃ n : ℤ, probe G.F h (labels B i) = δ i + n * (2*π)) :
    Compare (fun i j => G.elastic X β i j * gas B (q i-q j))
      (fun i => probe G.F h (q i)) (branchCost (G.factorsAt k B β) δ) := by
  obtain ⟨L,W,hS,hcost,ha⟩ := simultaneous M hM hk hs hb
  have hr (i : ↥B) : labels B i ≠ 0 := by
    have hu := (hb _ i.property).1
    obtain ⟨f,hf⟩ := hu.1
    exact fun he => hu.2.2.2 f hf (congrFun he f)
  let x := fun i : ↥B => restrictQ i.val.S
  have hc := product_compare (labels B) hr x q (probe G.F h) _ δ hz hd
  have hh := hc.quadratic ht _ (residual_nonneg hS ha hcost) (fun i => G.values (X i))
  unfold branchCost
  convert hh using 1
  funext i j
  rw [gas_eq,mul_comm]
  change productWeight (labels B) x (weights B) (q i-q j) * G.elastic X β i j =
    productWeight (labels B) x (G.factorsAt k B β) (q i-q j) * _
  by_cases hn : productWeight (labels B) x (weights B) (q i-q j) = 0
  · rw [hn,zero_mul,factorsAt,damp_zero hr x _ hn,zero_mul]
  obtain ⟨c,he,hc'⟩ := product_cases _ _ _ _ hn
  rw [factorsAt,product_damping _ hr _ _ _ _ _ _ c hc',mul_assoc,← exp_add,elastic,
    residual_value hS ha (hx i) (hx j) c he]
  unfold multiplicities
  congr 2
  ring

end Orientation.Ext.Grid
