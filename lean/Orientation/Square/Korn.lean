import Orientation.General.Model
import Orientation.Korn

/-! The first subdivision uses the old triangular indexing, including the
shift of the tail of its diagonal. The fourth bond has its own field value. -/
noncomputable section
open Function Real
namespace Orientation.Ext.Square

@[simp] lemma vector₀ : vector .square 0 = (1,0) := by
  simp [vector,point,phys,step,a]
@[simp] lemma vector₁ : vector .square 1 = (0,1) := by
  simp [vector,point,phys,step,b]
@[simp] lemma vector₂ : vector .square 2 = (-1,1) := by
  simp [vector,point,phys,step,a,b]
@[simp] lemma vector₃ : vector .square 3 = (1,1) := by
  simp [vector,point,phys,step,a,b]

def P (X : Field) (e : Bond) := dot (vector .square e.2) (X e)

def bond (e : Edge) : Bond := (tail e,e.2.castSucc)

@[simp] lemma bond₀ (x : T) : bond (x,0) = (x,0) := rfl
@[simp] lemma bond₁ (x : T) : bond (x,1) = (x,1) := rfl
@[simp] lemma bond₂ (x : T) : bond (x,2) = (x+a,2) := rfl

lemma bond_injective : Injective bond := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have h' : i = j := Fin.ext (congrArg (fun e : Bond => e.2.val) h)
  subst j
  fin_cases i <;> simpa using h

section
variable {M : Type} [AddCommGroup M]

lemma curl_bond (X : Bond → M) (f : Face) :
    curl (X ∘ bond) f = circuit X f.1 (if f.2 then 0 else 1) := by
  rcases f with ⟨x,c⟩
  cases c <;> rfl

lemma circuit_pair (X : Bond → M) (x : T) :
    circuit X x 0 + circuit X x 1 = boundary X x ∧
    circuit X x 2 + circuit X x 3 = boundary X x := by
  norm_num [circuit,boundary]
  constructor <;> abel

lemma path_diag {X : Bond → M} (hc : ∀ x i, circuit X x i = 0) (x : T) :
    X (x,3) = X (x,0) + X (x+a,1) :=
  (sub_eq_zero.mp (show X (x,0) + X (x+a,1) - X (x,3) = 0 from hc x 2)).symm

@[simp] lemma circuit_inc (v : T → M) (x : T) (i : Dir) :
    circuit (inc v) x i = 0 := by
  fin_cases i <;> norm_num [circuit,inc,step,add_right_comm x b a,
    show x+a+(b-a) = x+b by abel,← add_assoc x a b]

/-- Exactness, also for the integer slip group. -/
theorem closed_potential (X : Bond → M) (hc : ∀ x i, circuit X x i = 0) :
    ∃ v : T → M, v 0 = 0 ∧ X = inc v := by
  obtain ⟨v,hv,he⟩ := Orientation.closed_potential (X ∘ bond)
    (fun f => by rw [curl_bond,hc])
  have h₀ (x : T) : X (x,0) = v (x+a) - v x := he (x,0)
  have h₁ (x : T) : X (x,1) = v (x+b) - v x := he (x,1)
  refine ⟨v,hv,?_⟩
  funext e
  obtain ⟨x,i⟩ := e
  fin_cases i
  · exact h₀ x
  · exact h₁ x
  · simpa [inc,step,head,tail,
      show x+(b-a) = x-a+b by abel] using he (x-a,2)
  · change X (x,3) = v (x+(a+b)) - v x
    rw [path_diag hc,h₀,h₁,← add_assoc]
    abel

lemma row_finite {ι : Type} {g : T × ι → M} (hg : HasFiniteSupport g) (i : ι) :
    HasFiniteSupport (fun x => g (x,i)) :=
  HasFiniteSupport.comp_of_injective (g := fun x => (x,i)) (by intro x y h; simpa using h) hg

lemma sum_dirs {ι : Type} [Fintype ι] {g : T × ι → M} (hg : HasFiniteSupport g) :
    ∑ᶠ p, g p = ∑ i, ∑ᶠ x : T, g (x,i) := by
  classical
  let S := (hg.image Prod.fst).toFinset
  have hm (x : T) (i : ι) (hi : g (x,i) ≠ 0) : x ∈ S :=
    (hg.image Prod.fst).mem_toFinset.mpr ⟨(x,i),hi,rfl⟩
  have hs : support g ⊆ ↑(S ×ˢ (Finset.univ : Finset ι)) :=
    fun ⟨x,i⟩ h => Finset.mem_product.mpr ⟨hm x i h,Finset.mem_univ _⟩
  rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_product,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (finsum_eq_sum_of_support_subset _ (s := S) (fun x hx => hm x i hx)).symm

lemma sum_bonds {g : Bond → M} (hg : HasFiniteSupport g) :
    ∑ᶠ e, g e = (∑ᶠ e, g (bond e)) + ∑ᶠ x, g (x,3) := by
  have ht : HasFiniteSupport (fun e => g (bond e)) :=
    HasFiniteSupport.comp_of_injective bond_injective hg
  have h : ∑ᶠ x, g (x+a,2) = ∑ᶠ x, g (x,2) :=
    finsum_comp_equiv (Equiv.addRight a) (f := fun x => g (x,2))
  rw [sum_dirs hg,sum_dirs ht,Fin.sum_univ_four,Fin.sum_univ_three]
  simp only [bond₀,bond₁,bond₂,h]

end

/-- Inverse transpose of the map `cart`. -/
def invT (v : V) : V := (v.1,(2*v.2-v.1)*√3/3)

lemma invT_dot (v w : V) : dot (cart v) (invT w) = dot v w := by
  simp only [cart,invT,dot]
  linear_combination (v.2 * (2*w.2-w.1)/6) *
    Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

lemma invT_sq (v : V) : 2 * sq v ≤ 3 * sq (invT v) := by
  have h : 3 * sq (invT v) - 2 * sq v = 2 * (v.1-v.2)^2 := by
    simp only [invT,sq,dot]
    linear_combination ((2*v.2-v.1)^2/3) *
      Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linarith [sq_nonneg (v.1-v.2)]

lemma dir_bond (e : Edge) : cart (vector .square (bond e).2) = dir e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> norm_num [cart]

def pull (X : Field) (e : Edge) := invT (X (bond e))

lemma pull_proj (X : Field) (e : Edge) : Orientation.P (pull X) e = P X (bond e) := by
  rw [Orientation.P,← dir_bond]
  exact invT_dot _ _

lemma pull_closed {X : Field} (hc : ∀ x i, circuit X x i = 0) (f : Face) :
    curl (pull X) f = 0 := by
  have h : curl (pull X) f = invT (curl (X ∘ bond) f) := by
    rcases f with ⟨x,c⟩
    cases c <;> ext <;> simp [curl,pull,invT] <;> ring
  rw [h,curl_bond,hc]
  simp [invT]

lemma sq_add_le (u v : V) : sq (u+v) ≤ 2 * sq u + 2 * sq v := by
  have h := sq_nonneg' (u-v)
  simp [sq,dot] at *
  linarith

lemma diagonal_bound {X : Field} (hx : HasFiniteSupport X)
    (hc : ∀ x i, circuit X x i = 0) :
    ∑ᶠ x, sq (X (x,3)) ≤ 2 * ∑ᶠ e, sq (X (bond e)) := by
  have hs : HasFiniteSupport (fun e => sq (X e)) := hx.comp sq_zero
  have ht : HasFiniteSupport (fun e => sq (X (bond e))) :=
    HasFiniteSupport.comp_of_injective bond_injective hs
  have h₀ := row_finite hs 0
  have h₁ : HasFiniteSupport (fun x => sq (X (x+a,1))) :=
    HasFiniteSupport.comp_of_injective (g := fun x => x+a)
      (Equiv.addRight a).injective (row_finite hs 1)
  have h := finsum_le_finsum (row_finite hs 3)
    ((h₀.comp (g := fun t => 2*t) (mul_zero _)).add
      (h₁.comp (g := fun t => 2*t) (mul_zero _)))
    (fun x => by rw [path_diag hc]; exact sq_add_le _ _)
  have he : ∑ᶠ x, sq (X (x+a,1)) = ∑ᶠ x, sq (X (x,1)) :=
    finsum_comp_equiv (Equiv.addRight a) (f := fun x => sq (X (x,1)))
  rw [sum_dirs ht,Fin.sum_univ_three]
  simp only [bond₀,bond₁,bond₂]
  erw [finsum_add_distrib (h₀.comp (g := fun t => 2*t) (mul_zero _))
    (h₁.comp (g := fun t => 2*t) (mul_zero _)), ← mul_finsum, ← mul_finsum, he] at h
  linarith [show 0 ≤ ∑ᶠ x, sq (X (x+a,2)) from finsum_nonneg fun _ => sq_nonneg' _]

theorem korn {X : Field} (hx : HasFiniteSupport X) (hc : ∀ x i, circuit X x i = 0) :
    ∑ᶠ e, sq (X e) ≤ 18 * ∑ᶠ e, P X e ^ 2 := by
  have hb : HasFiniteSupport (fun e => X (bond e)) :=
    HasFiniteSupport.comp_of_injective bond_injective hx
  have ht : HasFiniteSupport (pull X) := hb.comp (g := invT) (by simp [invT])
  have hp : HasFiniteSupport (fun e => P X e ^ 2) := by
    apply Set.Finite.subset hx
    intro e h hz
    exact h (by simp [P,hz,dot])
  have hk := Orientation.korn ht (pull_closed hc)
  simp_rw [pull_proj] at hk
  have hn : ∑ᶠ e, 2 * sq (X (bond e)) ≤ ∑ᶠ e, 3 * sq (pull X e) :=
    finsum_le_finsum (hb.comp (g := fun v => 2*sq v) (by simp))
      (ht.comp (g := fun v => 3*sq v) (by simp)) (fun _ => invT_sq _)
  rw [← mul_finsum,← mul_finsum] at hn
  rw [sum_bonds (show HasFiniteSupport (fun e => sq (X e)) from hx.comp sq_zero),sum_bonds hp]
  linarith [diagonal_bound hx hc,
    show 0 ≤ ∑ᶠ x, P X (x,3) ^ 2 from finsum_nonneg fun _ => sq_nonneg _]

theorem korn_finset (D : Finset Bond) (X : Field) (hd : ∀ e, e ∉ D → X e = 0)
    (hc : ∀ x i, circuit X x i = 0) :
    ∑ e ∈ D, sq (X e) ≤ 18 * ∑ e ∈ D, P X e ^ 2 := by
  have hx : HasFiniteSupport X := D.finite_toSet.subset fun e he =>
    by_contra fun hn => he (hd e hn)
  have h := korn hx hc
  rw [finsum_eq_sum_of_support_subset _ (s := D),
    finsum_eq_sum_of_support_subset (s := D) (fun e => P X e ^ 2)] at h
  · exact h
  · exact fun e he => by_contra fun hn => he (by simp [P,dot,hd e hn])
  · exact fun e he => by_contra fun hn => he (by simp [hd e hn])

theorem rigid {X : Field} (hx : HasFiniteSupport X)
    (hp : ∀ e, P X e = 0) (hc : ∀ x i, circuit X x i = 0) : X = 0 := by
  have h := korn hx hc
  simp [hp] at h
  funext e
  exact sq_eq_zero.mp (le_antisymm
    ((single_le_finsum e (show HasFiniteSupport (fun e => sq (X e)) from hx.comp sq_zero)
      (fun _ => sq_nonneg' _)).trans h) (sq_nonneg' _))

lemma bond_mem_iff (Λ : Region) (e : Bond) :
    e ∈ bonds .square (.fixed Λ) ↔ e.1 ∈ Λ ∨ e.1 + step e.2 ∈ Λ := by
  rcases e with ⟨x,i⟩
  simp [bonds,starAt,dirs,eq_sub_iff_add_eq,-Prod.exists,and_or_left,exists_or]

lemma inc_zero_outside {M : Type} [AddCommGroup M] (Λ : Region) (v : T → M)
    (hv : ∀ x, x ∉ Λ → v x = 0) (e : Bond) (he : e ∉ bonds .square (.fixed Λ)) :
    inc v e = 0 := by
  rw [bond_mem_iff,not_or] at he
  simp [inc,hv _ he.1,hv _ he.2]

theorem Pinc_injective (Λ : Region) (v : T → V) (hv : ∀ x, x ∉ Λ → v x = 0)
    (hp : ∀ e ∈ bonds .square (.fixed Λ), P (inc v) e = 0) : v = 0 := by
  have hn := inc_zero_outside Λ v hv
  have hx : HasFiniteSupport (inc v) :=
    (bonds .square (.fixed Λ)).finite_toSet.subset fun e he => by_contra fun h => he (hn e h)
  have he : inc v = 0 := by
    apply rigid hx _ (circuit_inc v)
    intro e
    by_cases h : e ∈ bonds .square (.fixed Λ)
    · exact hp e h
    · simp [P,dot,hn _ h]
  have hv' (x : T) : v x = v 0 := by
    obtain ⟨i,j⟩ := x
    have h₁ (k : ℤ) : v (k+1,j) = v (k,j) := by
      simpa [inc,step,a,sub_eq_zero] using congrFun he ((k,j),0)
    have h₂ (k : ℤ) : v (0,k+1) = v (0,k) := by
      simpa [inc,step,b,sub_eq_zero] using congrFun he ((0,k),1)
    exact (constant_int (fun k => v (k,j)) h₁ i).trans (constant_int (fun k => v (0,k)) h₂ j)
  obtain ⟨x,hx'⟩ := Infinite.exists_notMem_finset Λ
  exact funext fun y => (hv' y).trans ((hv' x).symm.trans (hv x hx'))

end Orientation.Ext.Square
