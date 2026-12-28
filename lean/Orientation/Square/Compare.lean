import Orientation.Square.Factor

/-! Joint kernel comparison on fixed square samples. Tests are given in
square physical coordinates. The sign on the core terms is the convention
of `Orientation.jointObs`; the stresses couple to the unweighted extensions. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Square

variable {Λ : Region} {ν : Dir → ℝ} {d β w₀ : ℝ} {w : Core}

def stressCost (Λ : Region) (s : Bond → ℝ) := ∑ e ∈ active Λ, s e ^ 2
def siteCost (Λ : Region) (g : Face → V) := ∑ f ∈ panel Λ, sq (g f)

def phase (s : Bond → ℝ) (h g : Face → V) (p : FixedDraw Λ) :=
  (∑ e ∈ active Λ, s e * extn p e) -
  (∑ f ∈ faces Λ, dot (h f) (point .square (first p f))) -
  ∑ f ∈ panel Λ, dot (g f) (point .square (second p f))

lemma first_sub (p q : FixedDraw Λ) (f : Face) :
    first (p-q) f = first p f - first q f := by
  simp [first,state_sub,circuit_sub]

lemma phase_sub (s : Bond → ℝ) (h g : Face → V) (p q : FixedDraw Λ) :
    phase s h g (p-q) = phase s h g p - phase s h g q := by
  have hh (z v u : V) : dot z (v-u) = dot z v - dot z u := by simp [dot]; ring
  simp only [phase,extn_sub,first_sub,second_sub,point_sub,hh,mul_sub,sum_sub_distrib]
  ring

lemma phase_scale (s : Bond → ℝ) (h g : Face → V) (t : ℝ) (p : FixedDraw Λ) :
    phase (t • s) (t • h) (t • g) p = t * phase s h g p := by
  have hh (v u : V) : dot (t • v) u = t * dot v u := by simp [dot]; ring
  simp only [phase,Pi.smul_apply,smul_eq_mul,hh,mul_sub,mul_sum,mul_assoc]

lemma stressCost_scale (Λ : Region) (s : Bond → ℝ) (t : ℝ) :
    stressCost Λ (t • s) = t^2 * stressCost Λ s := by
  simp [stressCost,mul_pow,mul_sum]

lemma siteCost_scale (Λ : Region) (g : Face → V) (t : ℝ) :
    siteCost Λ (t • g) = t^2 * siteCost Λ g := by
  rw [siteCost,siteCost,mul_sum]
  apply sum_congr rfl
  intro f _
  simp [sq,dot]
  ring

lemma budget_nonneg {h : Face → V} {H : ℝ} (hh : phaseBudget Λ h H) : 0 ≤ H := by
  rcases hh with ⟨R,_,hr⟩|⟨L,hL,_,hle⟩
  · simpa using hr ∅
  · exact le_trans (by positivity) hle

lemma faceMap_diff (v u : V) : sq (faceMap v - faceMap u) ≤ sq (v-u) := by
  have h : 6 * sq (v-u) - 36 * sq (faceMap v - faceMap u) =
      2 * ((v.1-u.1)-(v.2-u.2))^2 := by
    simp [sq,dot,faceMap,cart]
    linear_combination -((v.2-u.2)^2) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linarith [sq_nonneg' (v-u),sq_nonneg ((v.1-u.1)-(v.2-u.2))]

lemma budget_of_ordinary {h : Face → V} {H : ℝ}
    (hh : ∀ S : Finset Edge, ∑ e ∈ S, sq (Orientation.dual h e) ≤ H) :
    phaseBudget Λ (faceMap ∘ h) H := by
  refine Or.inl ⟨0,fun e => ⟨⟨0,by simp [dot]⟩,⟨0,by simp [dot]⟩⟩,fun S => ?_⟩
  apply le_trans _ (hh S)
  apply sum_le_sum
  intro e _
  simp only [Pi.zero_apply,sub_zero,Orientation.dual,Function.comp_apply]
  split_ifs <;> exact faceMap_diff _ _

lemma budget_of_lip {h : Face → V} {H L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ f ∈ faces Λ, ∀ g ∈ faces Λ,
      sq (h f - h g) ≤ L * sq (center f - center g))
    (hc : (faces Λ).card * L ≤ H) : phaseBudget Λ (faceMap ∘ h) H :=
  Or.inr ⟨L,hL,fun f hf g hg => (faceMap_diff _ _).trans (hh f hf g hg),hc⟩

private lemma stress_bound (hd : Buffer ν d) (hb : 0 < β) (s : Bond → ℝ) :
    (∑ e ∈ active Λ, (s e / residual Λ ν d e)^2)/(2*β) ≤
      d/β * stressCost Λ s := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hs : (∑ e ∈ active Λ, (s e / residual Λ ν d e)^2) ≤ d * stressCost Λ s := by
    rw [stressCost,mul_sum]
    apply sum_le_sum
    intro e _
    have hh := (residual_sq (Λ := Λ) hd e).2
    rw [div_pow,div_le_iff₀ (lt_of_lt_of_le (by positivity) hh)]
    have hu := (div_le_iff₀ hp).mp hh
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (s e))]
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
      show d * stressCost Λ s * (2*β) / β = 2 * (d * stressCost Λ s) by field_simp]
  linarith only [hs,show 0 ≤ ∑ e ∈ active Λ, (s e / residual Λ ν d e)^2 from
    sum_nonneg fun _ _ => sq_nonneg _]

private lemma append_rest {N : ℕ} (p : Fin N → FixedDraw Λ) (s : Bond → ℝ)
    (h g : Face → V) (hν : ∀ i, 0 < ν i) (hd : Buffer ν d) (hw : coreOK .square w₀ w)
    (hb : 0 < β) (ht : Joint.siteThreshold ≤ β*(w₀/2)) {r : ℝ}
    (hc : Joint.Compare (fun i j => Joint.elasticFactor (β/d) (triSample (p i)-triSample (p j)) *
        ∏ f ∈ faces Λ, atom (pushCore d w) (β/d)
          (Joint.charge (triSample (p i)-triSample (p j)) f))
        (fun i => -∑ f ∈ faces Λ, dot ((faceMap ∘ h) f)
          (lat (Joint.charge (triSample (p i)) f))) r) :
    Joint.Compare (fun i j => density .square (.fixed Λ) (.springs ν) w β 0 0 0 (p i-p j))
      (fun i => phase s h g (p i))
      (d/β * stressCost Λ s + r + 3 * exp (-(β*w₀)/4) * siteCost Λ g) := by
  have hh := append_sites hc (core_second hw) hb ht (panel Λ)
    (fun i => second (p i)) (invT ∘ g)
  have ha := hh.bonds hb (active Λ) (fun e i => rest ν d (p i) e)
    (fun e => s e / residual Λ ν d e)
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hx (e : Bond) : residual Λ ν d e ≠ 0 := by
    have hu := (residual_sq (Λ := Λ) hd e).2
    exact fun he => by rw [he,zero_pow (by decide : 2 ≠ 0)] at hu; exact (not_lt.mpr hu) (by positivity)
  have ht' : (∑ f ∈ panel Λ, sq ((invT ∘ g) f)) ≤ 2 * siteCost Λ g := by
    rw [siteCost,mul_sum]
    exact sum_le_sum fun _ _ => invT_upper _
  have ha' := ha.weaken (d := d/β * stressCost Λ s + r +
      3 * exp (-(β*w₀)/4) * siteCost Λ g) (by
    rw [show -(β*(w₀/2))/2 = -(β*w₀)/4 by ring]
    linarith only [mul_le_mul_of_nonneg_left ht' (exp_nonneg (-(β*w₀)/4)),
      stress_bound (Λ := Λ) hd hb s])
  convert ha' using 1
  · funext i j
    simp only [density_split hν hd hw,triSample_sub,second_sub,rest_sub]
  · funext i
    have hs (e : Bond) : s e / residual Λ ν d e * rest ν d (p i) e = s e * extn (p i) e := by
      rw [rest,← mul_assoc,div_mul_cancel₀ _ (hx e)]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hs,Function.comp_apply,
      charge_eq,faceMap_dot,second_dot,phase]
    ring

private lemma scale_min (w₀ : ℝ) :
    min 1 w₀ / 18 ≤ min 1 (w₀/18) := by
  apply le_min
  · linarith [min_le_left (1:ℝ) w₀]
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

private lemma exponent_bound {a c : ℝ} (ha : 0 < a) (hc : c ≤ a/(18*d))
    (hd : 0 < d) (hw : 0 < w₀) (hb : 0 < β) :
    exp (-a * min 1 (w₀/18) * (β/d)) ≤ exp (-c * min 1 w₀ * β) := by
  apply exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right (scale_min w₀)
    (show 0 ≤ a*(β/d) by positivity)
  have hu := mul_le_mul_of_nonneg_right hc (show 0 ≤ min 1 w₀ * β by positivity)
  linarith only [hm,hu,show a/(18*d) * (min 1 w₀ * β) =
    min 1 w₀ / 18 * (a * (β/d)) by ring]

/-- The physical first-face test costs at most its ordinary or Lipschitz
budget by `budget_of_ordinary` and `budget_of_lip`. The general hypothesis
also permits reciprocal shifts after mapping to the triangular system. -/
theorem joint_compare (hν : ∀ i, 0 < ν i) :
    ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ 0 < T ∧
    ∀ w₀ w, coreOK .square w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ (Λ : Region) (s : Bond → ℝ) (h g : Face → V) (H : ℝ),
      phaseBudget Λ (faceMap ∘ h) H → ∀ N : ℕ, ∀ p : Fin N → FixedDraw Λ,
      Joint.Compare (fun i j => density .square (.fixed Λ) (.springs ν) w β 0 0 0 (p i-p j))
        (fun i => phase s h g (p i))
        (C/β * stressCost Λ s + C * exp (-c * min 1 w₀ * β) * (H + siteCost Λ g)) := by
  obtain ⟨d,hd⟩ := buffer_exists hν
  obtain ⟨a,T,ha,hT,ht⟩ := triangular_compare
  let C := max d 5400
  let c := min (a/(18*d)) (1/4)
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hC : 0 < C := lt_max_of_lt_left hp
  have hc : 0 < c := by unfold c; positivity
  refine ⟨C,c,max (18*d*T) (2*Joint.siteThreshold),hC,hc,lt_max_of_lt_left (by positivity),?_⟩
  intro w₀ w hw β hb hβ Λ s h g H hH N p
  have hw' := hw.1
  have hm : T ≤ min 1 (w₀/18) * (β/d) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [(le_max_left _ _).trans hβ,
      mul_le_mul_of_nonneg_right (scale_min w₀) hb.le]
  have hsite : Joint.siteThreshold ≤ β * (w₀/2) := by
    linarith only [(le_max_right _ _).trans hβ,
      mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) w₀) hb.le]
  have htr := ht _ _ (pushCore_ok hd.1 hw) _ (by positivity) hm Λ _ _ hH N (triSample ∘ p)
  apply (append_rest p s h g hν hd hw hb hsite htr).weaken
  have hs : 0 ≤ stressCost Λ s := sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ siteCost Λ g := sum_nonneg fun _ _ => sq_nonneg' _
  have h₁ := exponent_bound ha (show c ≤ a/(18*d) from min_le_left _ _) hp hw' hb
  have h₂ : exp (-(β*w₀)/4) ≤ exp (-c * min 1 w₀ * β) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ 1/4 from min_le_right _ _)
      (show 0 ≤ min 1 w₀ * β by positivity),
      mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) w₀) hb.le]
  have h5400 : 5400 ≤ C := le_max_right _ _
  have h₃ : d/β * stressCost Λ s ≤ C/β * stressCost Λ s :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hb.le) hs
  rw [mul_add,← add_assoc]
  exact add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_right
    (mul_le_mul h5400 h₁ (exp_nonneg _) hC.le) (budget_nonneg hH)))
    (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : 3 ≤ C) h₂ (exp_nonneg _) hC.le) hg)

theorem joint_compare_first (hν : ∀ i, 0 < ν i) :
    ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ 0 < T ∧
    ∀ w₀ w, coreOK .square w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ (Λ : Region) (s : Bond → ℝ) (h : Face → V) (H : ℝ),
      phaseBudget Λ (faceMap ∘ h) H → ∀ N : ℕ, ∀ p : Fin N → FixedDraw Λ,
      Joint.Compare (fun i j => density .square (.fixed Λ) (.springs ν) w β 0 0 0 (p i-p j))
        (fun i => (∑ e ∈ active Λ, s e * extn (p i) e) -
          ∑ f ∈ faces Λ, dot (h f) (point .square (first (p i) f)))
        (C/β * stressCost Λ s + C * exp (-c * min 1 w₀ * β) * H) := by
  obtain ⟨C,c,T,hC,hc,hT,he⟩ := joint_compare hν
  refine ⟨C,c,T,hC,hc,hT,?_⟩
  intro w₀ w hw β hb hβ Λ s h H hH N p
  simpa [siteCost,phase,dot] using he w₀ w hw β hb hβ Λ s h 0 H hH N p

/-- Convert an old triangular test (with its original `phaseBudget`,
including the wrapped case) into a physical first-subdivision test. -/
def squareTest (v : V) : V := (3*v.1 - √3*v.2,2*√3*v.2)

lemma faceMap_squareTest (v : V) : faceMap (squareTest v) = v := by
  ext <;> simp [faceMap,squareTest,cart]
  · ring
  · linear_combination v.2/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

lemma budget_of_tri {h : Face → V} {H : ℝ} (hh : phaseBudget Λ h H) :
    phaseBudget Λ (faceMap ∘ (squareTest ∘ h)) H := by
  have he : faceMap ∘ (squareTest ∘ h) = h := funext fun _ => faceMap_squareTest _
  rwa [he]

end Orientation.Ext.Square
