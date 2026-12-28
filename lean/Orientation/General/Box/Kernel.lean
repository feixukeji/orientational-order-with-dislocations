import Orientation.General.Box.Factor

/-! Joint matrix comparison with the physical Boltzmann density. The
two face tests are in triangular coordinates also for square samples. -/
noncomputable section
open Real Finset
namespace Orientation.Ext.Grid
open Joint

def signal (G : Grid) (g : Geometry) (s : Bond → ℝ) (h u : Face → V) (z : Config) :=
  (∑ e ∈ bonds g G.dom, s e * dot (vector g e.2) (distortion g G.dom z e)) +
  (∑ f ∈ G.F, -dot (h f) (lat (circuit z.2 f.1 (if f.2 then 0 else 1)))) +
  ∑ f ∈ G.extra g, -dot (u f) (lat (circuit z.2 f.1 (if f.2 then 2 else 3)))

def price (G : Grid) (g : Geometry) (β C ε : ℝ) (s : Bond → ℝ) (u : Face → V) (H : ℝ) :=
  C/β * (∑ e ∈ bonds g G.dom, s e ^ 2) + ε * (H + ∑ f ∈ G.extra g, sq (u f))

variable {g : Geometry} {ν : Dir → ℝ} {w : Core} {w₀ d β : ℝ} {G : Grid}
  {N : ℕ}

lemma signal_eq (p : G.Sample g) (s : Bond → ℝ) (h u : Face → V) :
    G.signal g s h u (G.fill g p) =
      (∑ e ∈ bonds g G.dom, s e * G.extn g p e) + probe G.F h (G.labelsAt g p) -
        ∑ f ∈ G.extra g, dot (u f) (lat (G.second g p f)) := by
  have he : probe G.F h (G.labelsAt g p) = ∑ f ∈ G.F, -dot (h f) (lat (G.first g p f)) :=
    sum_congr rfl fun f hf => by rw [labels_mem _ _ _ hf]
  simp only [signal,he,extn_proj,first,second,sum_neg_distrib,sub_eq_add_neg]

private lemma append (p : Fin N → G.Sample g) (s : Bond → ℝ) (h u : Face → V)
    (hν : springOK g ν) (hd : Buffers g ν d) (hw : coreOK g w₀ w)
    (hb : 0 < β) (ht : siteThreshold ≤ β*(w₀/2)) {r : ℝ}
    (hc : Compare (fun i j => G.elastic (G.liftedX g ∘ p) (β/d) i j *
      ∏ f ∈ G.F, atom (rescaled d w) (β/d) (G.labelsAt g (p i) f - G.labelsAt g (p j) f))
      (fun i => probe G.F h (G.labelsAt g (p i))) r) :
    Compare (fun i j => G.rho g ν w β (p i-p j)) (fun i => G.signal g s h u (G.fill g (p i)))
      (d/β * (∑ e ∈ bonds g G.dom, s e^2) + r +
        3/2 * exp (-(β*w₀)/4) * ∑ f ∈ G.extra g, sq (u f)) := by
  have hh := Square.append_sites hc (core_ok hw) hb ht (G.extra g) (G.second g ∘ p) u
  have ha := hh.bonds hb (bonds g G.dom) (fun e i => G.rest ν d (p i) e)
    (fun e => s e / G.reserveAt g ν d e)
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hx (e : Bond) : G.reserveAt g ν d e ≠ 0 := by
    have hu := (G.reserve_sq hd e).2
    exact fun he => by rw [he,zero_pow (by decide : 2 ≠ 0)] at hu; exact (not_lt.mpr hu) (by positivity)
  have ha' := ha.weaken (d := d/β * (∑ e ∈ bonds g G.dom, s e^2) + r +
      3/2 * exp (-(β*w₀)/4) * ∑ f ∈ G.extra g, sq (u f)) (by
    rw [show -(β*(w₀/2))/2 = -(β*w₀)/4 by ring]
    linarith only [G.stress_bound hd hb s])
  convert ha' using 1
  · funext i j
    simp only [density_split G hν hd,elastic,Function.comp_apply,rest_sub]
  · funext i
    have hs (e : Bond) : s e / G.reserveAt g ν d e * G.rest ν d (p i) e =
        s e * G.extn g (p i) e := by
      rw [rest,← mul_assoc,div_mul_cancel₀ _ (hx e)]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hs,Function.comp_apply,
      signal_eq]
    ring

theorem kernel_compare (hν : springOK g ν) :
    ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ 0 < T ∧
    ∀ w₀ w, coreOK g w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ (G : Grid) (s : Bond → ℝ) (h u : Face → V) (H : ℝ), 0 ≤ H → G.Budget h H →
    ∀ N : ℕ, ∀ p : Fin N → G.Sample g,
      Compare (fun i j => G.rho g ν w β (p i-p j)) (fun i => G.signal g s h u (G.fill g (p i)))
        (G.price g β C (C * exp (-c * min 1 w₀ * β)) s u H) := by
  obtain ⟨d,hd⟩ := buffers hν
  obtain ⟨a,T,ha,hT,ht⟩ := charge_compare
  let C := max d 21600
  let c := min (a/(2*d)) (1/4)
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd.1
  have hC : 0 < C := lt_max_of_lt_left hp
  have hc : 0 < c := by unfold c; positivity
  refine ⟨C,c,max (2*d*T) (2*siteThreshold),hC,hc,lt_max_of_lt_left (by positivity),?_⟩
  intro w₀ w hw β hb hβ G s h u H hH hh N p
  have hw' := hw.1
  have hmin : min 1 w₀ / 2 ≤ min 1 (w₀/2) :=
    le_min (by linarith [min_le_left (1:ℝ) w₀])
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hm : T ≤ min 1 (w₀/2) * (β/d) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [(le_max_left _ _).trans hβ,mul_le_mul_of_nonneg_right hmin hb.le]
  have hsite : siteThreshold ≤ β * (w₀/2) := by
    linarith only [(le_max_right _ _).trans hβ,
      mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) w₀) hb.le]
  have htr := ht _ _ (rescaled_ok hd.1 hw) _ (by positivity) hm G _ (code_inj g)
    (Fin N) (G.liftedX g ∘ p) (G.labelsAt g ∘ p) (fun i => G.realizes g (p i))
    (fun i => G.labels_out g (p i)) (fun h i => G.total_zero g h (p i)) h H hh
  apply (append p s h u hν hd hw hb hsite htr).weaken
  have hu : 0 ≤ ∑ f ∈ G.extra g, sq (u f) := sum_nonneg fun _ _ => sq_nonneg' _
  have h₁ : exp (-a * min 1 (w₀/2) * (β/d)) ≤ exp (-c * min 1 w₀ * β) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hmin (show 0 ≤ a*(β/d) by positivity),
      mul_le_mul_of_nonneg_right (show c ≤ a/(2*d) from min_le_left _ _)
        (show 0 ≤ min 1 w₀ * β by positivity),
      show a/(2*d) * (min 1 w₀ * β) = min 1 w₀ / 2 * (a * (β/d)) by ring]
  have h₂ : exp (-(β*w₀)/4) ≤ exp (-c * min 1 w₀ * β) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ 1/4 from min_le_right _ _)
      (show 0 ≤ min 1 w₀ * β by positivity),
      mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) w₀) hb.le]
  have hd' : 21600 ≤ C := le_max_right _ _
  rw [price,mul_add,← add_assoc]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hb.le)
      (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul hd' h₁ (exp_nonneg _) hC.le) hH))
    (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : 3/2 ≤ C) h₂ (exp_nonneg _) hC.le) hu)

end Orientation.Ext.Grid
