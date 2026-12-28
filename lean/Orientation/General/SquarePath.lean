import Orientation.General.Sublattice
import Orientation.General.SquareIntegral

/-! A reciprocal square character as a path test on the transformed lattice. -/
noncomputable section
open Real Finset MeasureTheory
namespace Orientation.Ext.Square

variable {Λ : Region} {x y : T} {v : V} {p : Edge →₀ ℤ}

lemma reciprocal_back (hv : dualVector .square v) : reciprocal (invT v) := by
  simp only [reciprocal,second_dot]
  exact hv

lemma faceMap_inverse (v : V) : squareTest (faceMap v) = v := by
  ext <;> simp [faceMap,cart,squareTest]
  · linear_combination -v.2/6 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  · linear_combination v.2/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

lemma back_sz (z : V) : sq (backTest z) ≤ 72 * sq z := by
  have h : sq (squareTest z) ≤ 36 * sq z := by
    have h₁ : (√3*z.2)^2 = 3*z.2^2 := by rw [mul_pow,sq_sqrt (by norm_num)]
    simp only [squareTest,sq,dot]
    nlinarith only [sq_nonneg (3*z.1 + √3*z.2),h₁,sq_nonneg z.1,sq_nonneg z.2]
  exact (invT_upper _).trans (by linarith)

lemma back_sub (z w : V) : backTest (z-w) = backTest z - backTest w := by
  ext <;> simp [backTest,squareTest,invT] <;> ring

lemma path_budget (hv : dualVector .square v) {s : Edge → ℝ} {h : Face → V}
    (he : ∀ e, cut p.support (pathVec p (faceMap v)) e = s e • dir e + Orientation.dual h e)
    (hb : ∀ S : Finset Edge, ∑ e ∈ S, s e ^ 2 ≤ pathLoss x y (faceMap v)) :
    phaseBudget Λ (backTest ∘ h) (72 * pathLoss x y (faceMap v)) := by
  let G := cut p.support (pathVec p (faceMap v))
  have hg (e : Edge) : backTest (G e) = cut p.support (pathVec p (invT v)) e := by
    have hs (r : ℝ) : backTest (r • faceMap v) = r • invT v := by
      rw [backTest,show squareTest (r • faceMap v) = r • squareTest (faceMap v) by
        ext <;> simp [squareTest] <;> ring,faceMap_inverse]
      ext <;> simp [invT]
      ring
    by_cases h : e ∈ p.support
    · simp [G,cut,pathVec,h,hs]
    · ext <;> simp [G,cut,h,backTest,invT,squareTest]
  refine Or.inl ⟨fun e => backTest (G e),?_,fun S => ?_⟩
  · intro e
    dsimp only
    rw [hg]
    exact reciprocal_path (reciprocal_back hv) p e
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb S) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  have hd : Orientation.dual (backTest ∘ h) e = backTest (Orientation.dual h e) := by
    simp only [Orientation.dual,Function.comp_apply]
    split_ifs <;> exact (back_sub _ _).symm
  rw [hd,← back_sub,show G e = _ from he e]
  apply (back_sz _).trans_eq
  rw [show Orientation.dual h e - (s e • dir e + Orientation.dual h e) =
    -(s e • dir e) by abel]
  have hu := dir_sq e
  simp [sq,dot] at hu ⊢
  linarith only [congrArg (fun u => s e^2 * u) hu]

def along (p : Edge →₀ ℤ) (v : V) (z : FixedDraw Λ) :=
  ∑ e ∈ p.support, dot (pathVec p v e) (raw .square (state z) (bond e))

lemma along_measurable (Λ : Region) (p : Edge →₀ ℤ) (v : V) :
    Measurable (along (Λ := Λ) p v) := by
  apply Finset.measurable_fun_sum
  intro e _
  have h := measurable_field .square Λ (bond e)
  exact (measurable_const.mul h.fst).add (measurable_const.mul h.snd)

lemma along_gauge (p : Edge →₀ ℤ) (v : V) :
    Invariant (gauge .square Λ).range (along p v) := by
  rintro _ ⟨m,rfl⟩ z
  simp [along,raw_gauge]

lemma along_split {s : Edge → ℝ} {h : Face → V}
    (he : ∀ e, cut p.support (pathVec p (faceMap v)) e = s e • dir e + Orientation.dual h e)
    (z : FixedDraw Λ) :
    along p v z = Joint.obs s h (triSample z) := by
  rw [Joint.obs,← split_observable _ _ _ _ _ he]
  apply sum_congr rfl
  intro e _
  have hh : B (fill Λ 0 (triSample z)) e = (3:ℝ) • invT (raw .square (state z) (bond e)) := by
    rw [B,slips_eq,lat_matrix,Orientation.d,displacement_eq,displacement_eq,raw,inc,bond_head]
    change _ = (3:ℝ) • invT ((state z).1 (head e) - (state z).1 (tail e) -
      point .square ((state z).2 (bond e)))
    ext <;> simp [invT] <;> ring
  rw [hh]
  have hdot (r : ℝ) (u w : V) : dot (r • u) w = r * dot u w := by simp [dot]; ring
  rw [pathVec,pathVec,hdot,hdot,faceMap,hdot,Ext.dot_smul,invT_dot]
  ring

lemma position_along (hp : Routes x y p) (hv : dualVector .square v) (z : FixedDraw Λ) :
    position .square (.fixed Λ) v x y (state z) = cos (along p v z) := by
  obtain ⟨n,hn⟩ := reciprocal_integer (reciprocal_back hv)
  simp only [second_dot] at hn
  let m := fun e => (state z).2 (bond e)
  have he (e : Edge) :
      dot (pathVec p v e) (raw .square (state z) (bond e)) =
        (p e:ℝ) * (dot v ((state z).1 (head e)) - dot v ((state z).1 (tail e))) -
        ((p e * n (m e) : ℤ):ℝ) * (2*π) := by
    rw [Int.cast_mul,mul_assoc (p e:ℝ) _ (2*π),← hn,raw,inc,bond_head]
    change dot (pathVec p v e) ((state z).1 (head e) - (state z).1 (tail e) -
      point .square (m e)) = _
    simp [dot,pathVec]
    ring
  have hd := hp (fun u => dot v ((state z).1 u))
  unfold Finsupp.sum at hd
  unfold along
  simp_rw [he]
  rw [sum_sub_distrib,hd,← sum_mul,← Int.cast_sum,cos_sub_int_mul_two_pi]
  simp [position,angle,phys,dot]
  congr 1
  ring

end Orientation.Ext.Square
