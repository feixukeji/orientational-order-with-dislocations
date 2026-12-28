import Orientation.General.Symbol.Compatible
import Orientation.General.Symbol.Rotation

/-! Compactness on the rotation slice. A vanishing energy sequence forces
the limit of the sliced modes to vanish even if the rotation coefficients
have no finite limit. -/
noncomputable section
open Filter Topology
namespace Orientation.Ext.Range

variable {g : Geometry} {K : Kernel} {θ : ℕ → V} {u : V}
  {X Y : ℕ → Mode} {W : Mode} {z : ℕ → ℂ}

lemma symbol_tendsto_zero (hk : stable g K)
    (he : Tendsto (fun n => modeEnergy g K (θ n) (X n)) atTop (𝓝 0)) :
    Tendsto (fun n => symbolForm g K (θ n) (X n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => hk.2.1 _ _) (fun _ => symbol_le_mode _ _ _ _)

lemma curl_tendsto_zero (hk : stable g K)
    (he : Tendsto (fun n => modeEnergy g K (θ n) (X n)) atTop (𝓝 0))
    (i : Dir) (hi : i ∈ triangles g) (l : Axis) :
    Tendsto (fun n => curlMode (θ n) (X n) i l) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => ‖curlMode (θ n) (X n) i l‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => sq_nonneg _) (fun _ => curl_le_mode hk _ _ i hi l)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp hh

private lemma curl_limit (ht : Tendsto θ atTop (𝓝 u)) (hy : Tendsto Y atTop (𝓝 W))
    (i : Dir) (l : Axis) :
    Tendsto (fun n => curlMode (θ n) (Y n) i l) atTop (𝓝 (curlMode u W i l)) := by
  simpa only [Function.comp_def] using ((curl_cont i l).tendsto (u,W)).comp (ht.prodMk_nhds hy)

private lemma symbol_limit (g : Geometry) (K : Kernel)
    (ht : Tendsto θ atTop (𝓝 u)) (hy : Tendsto Y atTop (𝓝 W)) :
    Tendsto (fun n => symbolForm g K (θ n) (Y n)) atTop (𝓝 (symbolForm g K u W)) := by
  simpa only [Function.comp_def] using ((symbol_cont g K).tendsto (u,W)).comp (ht.prodMk_nhds hy)

private def pairMode (u : V) (W : Mode) (l : Axis) :=
  curlMode u W 0 l + curlMode u W 1 l

private lemma pair_rot (g : Geometry) (u : V) (W : Mode) (z : ℂ) (l : Axis) :
    pairMode u (W + z • rotMode g) l - pairMode u W l =
      defect u z a * rotMode g 1 l - defect u z b * rotMode g 0 l := by
  simp only [pairMode,curl_pair,defect,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma rot10_ne (g : Geometry) : rotMode g 1 0 ≠ 0 := by
  simpa [rotMode,realMode,coord,J] using (vector1_pos g).ne'

/-- Project the parallelogram circulation onto the two coordinate axes.
The resulting triangular system determines the limits of both defects. -/
lemma axis_limits (hk : stable g K) (ht : Tendsto θ atTop (𝓝 u))
    (hy : Tendsto Y atTop (𝓝 W))
    (he : Tendsto (fun n => modeEnergy g K (θ n) (Y n + z n • rotMode g)) atTop (𝓝 0)) :
    ∃ A B : ℂ, Tendsto (fun n => defect (θ n) (z n) a) atTop (𝓝 A) ∧
      Tendsto (fun n => defect (θ n) (z n) b) atTop (𝓝 B) ∧
      (wave u a = 1 → wave u b = 1 → A = 0 ∧ B = 0) := by
  have hh (l : Axis) :
      Tendsto (fun n => defect (θ n) (z n) a * rotMode g 1 l -
        defect (θ n) (z n) b * rotMode g 0 l) atTop (𝓝 (-pairMode u W l)) := by
    have hc := (curl_tendsto_zero hk he 0 (tri0 _) l).add (curl_tendsto_zero hk he 1 (tri1 _) l)
    have hd := (curl_limit ht hy 0 l).add (curl_limit ht hy 1 l)
    have hp : Tendsto (fun n => pairMode (θ n) (Y n + z n • rotMode g) l -
        pairMode (θ n) (Y n) l) atTop (𝓝 (-pairMode u W l)) := by
      simpa only [pairMode,zero_add,zero_sub] using hc.sub hd
    simpa only [pair_rot] using hp
  let A := -pairMode u W 0 / rotMode g 1 0
  let B := A * rotMode g 1 1 + pairMode u W 1
  have ha : Tendsto (fun n => defect (θ n) (z n) a) atTop (𝓝 A) := by
    simpa only [(rot_axis g).1,mul_zero,sub_zero,mul_div_cancel_right₀ _ (rot10_ne g),A]
      using (hh 0).div_const (rotMode g 1 0)
  have hb : Tendsto (fun n => defect (θ n) (z n) b) atTop (𝓝 B) := by
    simpa only [(rot_axis g).2,mul_one,sub_sub_cancel,sub_neg_eq_add,B]
      using (ha.mul_const (rotMode g 1 1)).sub (hh 1)
  refine ⟨A,B,ha,hb,?_⟩
  intro h₀ h₁
  simp [A,B,pairMode,curl_pair,h₀,h₁]

private lemma recover_scale {x : T} {A : ℂ} (ht : Tendsto θ atTop (𝓝 u))
    (ha : Tendsto (fun n => defect (θ n) (z n) x) atTop (𝓝 A))
    (hx : wave u x ≠ 1) : ∃ d : ℂ, Tendsto z atTop (𝓝 d) := by
  have hd : Tendsto (fun n => wave (θ n) x - 1) atTop (𝓝 (wave u x - 1)) :=
    (((wave_cont x).tendsto _).comp ht).sub_const _
  have hx' := sub_ne_zero.mpr hx
  refine ⟨_,(ha.div hd hx').congr' ?_⟩
  filter_upwards [hd.eventually_ne hx'] with n hn
  exact mul_div_cancel_left₀ _ hn

private lemma nontrivial_limit (hk : stable g K) (hs : InSlice g W)
    (ht : Tendsto θ atTop (𝓝 u)) (hy : Tendsto Y atTop (𝓝 W))
    (he : Tendsto (fun n => modeEnergy g K (θ n) (Y n + z n • rotMode g)) atTop (𝓝 0))
    (hn : wave u a ≠ 1 ∨ wave u b ≠ 1) {d : ℂ} (hz : Tendsto z atTop (𝓝 d)) :
    W = 0 := by
  have hx : Tendsto (fun n => Y n + z n • rotMode g) atTop (𝓝 (W + d • rotMode g)) :=
    hy.add (hz.smul tendsto_const_nhds)
  apply vanished_shift (z := d) hs
  apply nontrivial_vanish hk hn
  · exact fun i hi l => tendsto_nhds_unique (curl_limit ht hx i l) (curl_tendsto_zero hk he i hi l)
  · exact tendsto_nhds_unique (symbol_limit g K ht hx)
      (symbol_tendsto_zero hk he)

private lemma trivial_limit (hk : stable g K) (hs : InSlice g W)
    (ht : Tendsto θ atTop (𝓝 u)) (hy : Tendsto Y atTop (𝓝 W))
    (he : Tendsto (fun n => modeEnergy g K (θ n) (Y n + z n • rotMode g)) atTop (𝓝 0))
    (h₀ : wave u a = 1) (h₁ : wave u b = 1)
    (ha : Tendsto (fun n => defect (θ n) (z n) a) atTop (𝓝 0))
    (hb : Tendsto (fun n => defect (θ n) (z n) b) atTop (𝓝 0)) : W = 0 := by
  apply trivial_vanish hk hs h₀ h₁
  · intro i hi l
    apply tendsto_nhds_unique (curl_limit ht hy i l)
    simpa only [curl_add,add_sub_cancel_right,sub_zero] using
      (curl_tendsto_zero hk he i hi l).sub (rot_curl_tendsto g ha hb i l)
  · have hs' := symbol_limit g K ht hy
    apply le_antisymm _ (hk.2.1 _ _)
    have hq := ((symbol_tendsto_zero hk he).const_mul 2).add
      ((rot_symbol_tendsto hk ht ha hb).const_mul 2)
    rw [mul_zero,add_zero] at hq
    apply le_of_tendsto_of_tendsto hs' hq
    filter_upwards with n
    simpa only [add_sub_cancel_right] using
      symbol_sub_le hk (θ n) (Y n + z n • rotMode g) (z n • rotMode g)

theorem slice_limit (hk : stable g K) (hs : InSlice g W)
    (ht : Tendsto θ atTop (𝓝 u)) (hy : Tendsto Y atTop (𝓝 W))
    (he : Tendsto (fun n => modeEnergy g K (θ n) (Y n + z n • rotMode g)) atTop (𝓝 0)) :
    W = 0 := by
  obtain ⟨A,B,ha,hb,hz⟩ := axis_limits hk ht hy he
  by_cases h₀ : wave u a = 1
  · by_cases h₁ : wave u b = 1
    · obtain ⟨rfl,rfl⟩ := hz h₀ h₁
      exact trivial_limit hk hs ht hy he h₀ h₁ ha hb
    · obtain ⟨d,hd⟩ := recover_scale ht hb h₁
      exact nontrivial_limit hk hs ht hy he (Or.inr h₁) hd
  · obtain ⟨d,hd⟩ := recover_scale ht ha h₀
    exact nontrivial_limit hk hs ht hy he (Or.inl h₀) hd

end Orientation.Ext.Range
