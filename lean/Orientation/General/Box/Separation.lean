import Orientation.General.Box.Expansion

/-! Finite separation for both boundaries. The last round is chosen from
the box size, independently of the branch and of the letters. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Ext.Grid
open Joint
variable (G : Grid)

def totalFee (k : ℕ) (b : Block) := G.fees b.S (G.last k b+1)
def validAt (u : ℝ) (k j : ℕ) (b : Block) :=
  sound G.F b ∧ affordable G.F u b ∧ G.cuts k b ∧ G.connected j b.S ∧
    (¬G.active k j b → b.fee ≤ 1352 * G.totalFee k b)
def finalAt (u : ℝ) (k : ℕ) (b : Block) :=
  sound G.F b ∧ affordable G.F u b ∧ G.cuts k b ∧
    (G.periodic → neutral G.F b) ∧ b.fee ≤ 1352 * G.totalFee k b

variable {G} {k j : ℕ} {b c d : Block} {B : Finset Block} {u : ℝ}

lemma validAt.initial {w₀ β : ℝ} {w : Core} (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hi : Joint.initial G.F w β b) : G.validAt (β*w₀) k 0 b := by
  have h := initial_valid (k := k) hw hb hi
  refine ⟨h.1,h.2.1,?_,?_,fun hn => (hn (Nat.zero_le _)).elim⟩
  · obtain ⟨f,hf,a,ha,rfl⟩ := hi
    intro E hE he hn
    obtain ⟨g,hg⟩ := hE
    have hh : g = f := mem_singleton.mp (he hg)
    exact (hn (Subset.antisymm he (singleton_subset_iff.mpr (hh ▸ hg)))).elim
  · obtain ⟨f,hf,a,ha,rfl⟩ := hi
    intro E _ x hx y hy
    rw [show x = f from mem_singleton.mp hx,show y = f from mem_singleton.mp hy]

lemma validAt.move (hb : G.validAt u k j b) (hc : G.validAt u k j c) (hd : Disjoint b.S c.S)
    (hl : G.active k j b) (hr : G.active k j c) (hn : G.close j b.S c.S)
    (hs : ∀ i, i < j → ¬G.close i b.S c.S) (hout : Outcome b c d) :
    G.validAt u k j d := by
  have hv := active_move hout hb.1 hc.1 hl hr hs
  refine ⟨hout.sound' hb.1 hc.1 hd,?_,?_,?_,fun h => (h hv).elim⟩
  · cases hout with
    | left => exact hb.2.1.keep
    | right => exact hc.2.1.keep
    | join ε => exact hb.2.1.join hc.2.1 hb.1 hc.1 hd ε
  · cases hout with
    | left => exact hb.2.2.1
    | right => exact hc.2.2.1
    | join ε => exact join_cuts hb.1 hc.1 hd hl hr hb.2.2.1 hc.2.2.1 hb.2.2.2.1 hc.2.2.2.1 hn hs ε
  · cases hout with
    | left => exact hb.2.2.2.1
    | right => exact hc.2.2.2.1
    | join ε => exact hb.2.2.2.1.union hc.2.2.2.1 hn

lemma validAt.next (h : G.validAt u k j b) (hp : b.fee ≤ 1352 * G.fees b.S (j+1)) :
    G.validAt u k (j+1) b := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.mono (Nat.le_succ _),fun hn => ?_⟩
  by_cases hl : G.active k j b
  · unfold active at hn hl
    unfold totalFee
    rwa [← show j = G.last k b by omega]
  exact h.2.2.2.2 hl

lemma sparseAt.move (h : G.sparseAt k j (insert b (insert c B)))
    (hb : b ∉ insert c B) (hc : c ∉ B)
    (hl : G.active k j b) (hr : G.active k j c) (hout : Outcome b c d) :
    G.sparseAt k j (insert d B) := by
  have h₀ : B ⊆ insert b (insert c B) := (subset_insert _ _).trans (subset_insert _ _)
  have hd (e : Block) (he : e ∈ B) (i : ℕ) (hi : i < j) (hx : G.active k i e) :
      ¬G.close i d.S e.S := by
    intro hn
    rcases close_union.mp (hn.mono le_rfl hout.subset Subset.rfl) with h' | h'
    · exact h b (mem_insert_self _ _) e (h₀ he) (fun heq => hb (heq.symm ▸ mem_insert_of_mem he))
        i hi (hl.earlier hi.le) hx h'
    · exact h c (mem_insert_of_mem (mem_insert_self _ _)) e (h₀ he) (fun heq => hc (heq.symm ▸ he))
        i hi (hr.earlier hi.le) hx h'
  intro x hx y hy hne i hi h₁ h₂ hn
  rcases mem_insert.mp hx with hx'|hx' <;> rcases mem_insert.mp hy with hy'|hy'
  · exact hne (hx'.trans hy'.symm)
  · exact hd y hy' i hi h₂ (hx' ▸ hn)
  · exact hd x hx' i hi h₁ (hy' ▸ hn.symm)
  · exact h x (h₀ hx') y (h₀ hy') hne i hi h₁ h₂ hn

variable {ι : Type} [Fintype ι] {P : G.Family ι}

private theorem end_round (B : Finset Block) (hp : packing B) (hs : G.sparseAt k j B)
    (hv : ∀ b ∈ B, G.validAt u k j b) (hc : G.payingAt k j B) (hn : ¬P.accepts (gas B)) :
    ∃ D : Finset Block, packing D ∧ G.sparseAt k (j+1) D ∧
      (∀ d ∈ D, G.validAt u k (j+1) d) ∧ G.paidAt (j+1) D ∧ ¬P.accepts (gas D) := by
  by_cases hf : G.sparseAt k (j+1) B
  · exact ⟨B,hp,hf,fun d hd => (hv d hd).next (hc.finish.member hd),hc.finish,hn⟩
  unfold sparseAt at hf
  push Not at hf
  obtain ⟨b,hb,c,hc',hne,i,hi,hl,hr,hnear⟩ := hf
  have he : i = j := by
    have hh : ¬ i < j := fun h' => hs b hb c hc' hne _ h' hl hr hnear
    omega
  subst i
  let R := (B.erase b).erase c
  have hm : c ∈ B.erase b := mem_erase.mpr ⟨hne.symm,hc'⟩
  have hB : insert b (insert c R) = B := by unfold R; rw [insert_erase hm,insert_erase hb]
  have h₁ : b ∉ insert c R := by unfold R; simp [hne]
  have h₂ : c ∉ R := notMem_erase _ _
  have hsub : R ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have hd : Disjoint b.S c.S := hp hb hc' hne
  have ha : Joint.apart b R := fun x hx => hp hb (hsub hx)
    (fun he => h₁ (mem_insert_of_mem (he.symm ▸ hx)))
  have ha' : Joint.apart c R := fun x hx => hp hc' (hsub hx) (fun he => h₂ (he.symm ▸ hx))
  have hex : ∃ d, Outcome b c d ∧ ¬P.accepts (gas (insert d R)) := by
    by_contra! hall
    apply hn
    rw [← hB]
    exact Family.pair (hv b hb).1 (hv c hc').1 hd ha ha' hall
  obtain ⟨d,hout,hbad⟩ := hex
  have hprev (t : ℕ) (ht : t < j) := hs b hb c hc' hne t ht (hl.earlier ht.le) (hr.earlier ht.le)
  have hvalid := (hv b hb).move (hv c hc') hd hl hr hnear hprev hout
  have hap := hout.apart' ha ha'
  have h₃ := hap.fresh hvalid.1.1
  have hR : packing R := fun _ hx _ hy => hp (hsub hx) (hsub hy)
  have hs' : G.sparseAt k j (insert b (insert c R)) := hB.symm ▸ hs
  have hc'' : G.payingAt k j (insert b (insert c R)) := hB.symm ▸ hc
  exact end_round (insert d R) (packing_insert hR hap) (hs'.move h₁ h₂ hl hr hout)
    (fun x hx => (mem_insert.mp hx).elim (fun h' => h'.symm ▸ hvalid)
      (fun h' => hv x (hsub h')))
    (hc''.move (hv b hb).1 (hv c hc').1 hl hr hnear hout h₁ h₂ h₃) hbad
termination_by B.card
decreasing_by
  have he := congrArg Finset.card hB
  rw [card_insert_of_notMem h₁,card_insert_of_notMem h₂] at he
  rw [card_insert_of_notMem h₃]
  omega

private theorem last_round (hp : packing B) (hs : G.sparseAt k (freeze k G.n+1) B)
    (hv : ∀ b ∈ B, G.validAt u k (freeze k G.n+1) b)
    (ha : ∀ D : Finset Block, packing D → G.apartAt k D →
       (∀ b ∈ D, G.finalAt u k b) → P.accepts (gas D)) :
    P.accepts (gas B) := by
  have upper (b) (hb : b ∈ B) : G.last k b ≤ freeze k G.n :=
    freeze_mono _ (order_le (hv b hb).1.2.1 (Nat.lt_two_pow_self (n := G.n)).le)
  have sepB : G.apartAt k B := fun b hb c hc hne =>
    hs b hb c hc hne _ (Nat.lt_succ_of_le ((min_le_left _ _).trans (upper b hb)))
      (min_le_left _ _) (min_le_right _ _)
  have he (D : Finset Block) (hd : D ⊆ B) (hn : ∀ b ∈ D, G.periodic → neutral G.F b) :
      P.accepts (gas D) := by
    apply ha D (fun _ hx _ hy => hp (hd hx) (hd hy))
      (fun _ hx _ hy => sepB _ (hd hx) _ (hd hy))
    intro b hb
    obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hv b (hd hb)
    exact ⟨h₁,h₂,h₃,hn _ hb,h₄ (fun hl => Nat.not_succ_le_self _ (le_trans hl (upper b (hd hb))))⟩
  by_cases hh : ∀ b ∈ B, G.periodic → neutral G.F b
  · exact he B Subset.rfl hh
  push Not at hh
  obtain ⟨b,hb,hp',hnb⟩ := hh
  have depth (b) (hb : b ∈ B) (hn : ¬neutral G.F b) : G.n ≤ 2^G.last k b := by
    have h := (hv b hb).1
    obtain ⟨x,hx⟩ := h.1
    have hz := ((G.spec b.S b.q).2.resolve_left (fun hu => hn (h.sum.symm.trans hu))) x hx
    rw [Grid.depth,ite_eq_left hp'] at hz
    exact hz.trans (Nat.pow_le_pow_right (by decide) (freeze_ge _ _))
  have hn (c : Block) (hc : c ∈ B.erase b) : neutral G.F c := by
    obtain ⟨hne,hc'⟩ := mem_erase.mp hc
    by_contra hnc
    obtain ⟨x,hx⟩ := (hv c hc').1.1
    obtain ⟨y,hy⟩ := (hv b hb).1.1
    have hxy := G.apart_diam ((hv c hc').1.2.1 hx) ((hv b hb).1.2.1 hy)
    apply sepB c hc' b hb hne
    refine ⟨x,hx,y,hy,hxy.trans ?_⟩
    rcases le_total (G.last k c) (G.last k b) with h|h
    · rw [min_eq_left h]; exact depth _ hc' hnc
    · rw [min_eq_right h]; exact depth _ hb hnb
  have hd : Joint.apart b (B.erase b) := fun c hc =>
    hp hb (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
  have htrim := Family.trim hp' hn (hv b hb).1 hnb hd
    (he _ (erase_subset _ _) fun c hc _ => hn c hc)
  rwa [insert_erase hb] at htrim

theorem separation {w : Core} {w₀ β : ℝ} (hw : admissibleCore w₀ w) (hb : 0 < β) (k : ℕ)
    (ha : ∀ D : Finset Block, packing D → G.apartAt k D →
       (∀ b ∈ D, G.finalAt (β*w₀) k b) → P.accepts (gas D)) :
    P.accepts (fun q => ∏ f ∈ G.F, atom w β (q f)) := by
  apply Family.expand_core hw
  intro B hp hi
  by_contra hn
  have aux (j : ℕ) : ∃ D : Finset Block, packing D ∧ G.sparseAt k j D ∧
      (∀ b ∈ D, G.validAt (β*w₀) k j b) ∧ G.paidAt j D ∧ ¬P.accepts (gas D) := by
    induction j with
    | zero =>
      refine ⟨B,hp,by simp [sparseAt],fun b h' => validAt.initial hw hb (hi b h'),?_,hn⟩
      intro S
      apply le_trans (le_of_eq (sum_eq_zero ?_)) (Nat.zero_le _)
      intro b h'
      obtain ⟨f,_,a,_,rfl⟩ := hi b h'
      simp [debt,Joint.point]
    | succ j ih =>
      obtain ⟨D,hD,hs,hv,hc,hbad⟩ := ih
      exact end_round D hD hs hv (hc.start hD (fun b h => (hv b h).1.2.1) hs) hbad
  obtain ⟨D,hD,hs,hv,_,hbad⟩ := aux (freeze k G.n+1)
  exact hbad (last_round hD hs hv ha)

end Orientation.Ext.Grid
