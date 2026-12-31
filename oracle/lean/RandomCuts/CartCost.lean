import RandomCuts.CartPeak

/-! # Every pruning pays at the good places

A place is good if the path near it is still on long distances and has no calm peak. This depends on
the path only. A bin fails if its candidates leave a gap. `lost` adds the lengths of the first bins
that fail on every branch. `cart_cost`: every pruning pays L²/120000 per unit of length of the good
places, except for what is lost. -/

open MeasureTheory Set Filter GrownNoise
noncomputable section
namespace OracleCount.RandomCuts

variable {M : ℕ} {w : ℝ → ℝ} {a c u v l L N : ℝ} {Z : Set ℝ}

/-- Distance from the ends at which a long bin needs a candidate. -/
def reach (L r : ℝ) : ℝ := min (r/4) (25*L)

/-- The candidates leave a gap: none is well inside, or some cell of a short bin has none. -/
def Fail (L N a c : ℝ) (U : Fin M → ℝ) : Prop :=
  (L < c-a ∧ ∀ j, ¬(a + reach L (c-a) ≤ place a c (U j) ∧ place a c (U j) ≤ c - reach L (c-a))) ∨
    (c-a ≤ 100*L ∧ ¬Dense N a c U)

/-- Both parts are at least L/100 long. -/
def Parts (L a c u : ℝ) : Prop := L/100 ≤ u-a ∧ L/100 ≤ c-u

open Classical in
/-- Total length of the first failing bins, as long as all cuts leave parts of length L/100. -/
def lost (L N : ℝ) (w : ℝ → ℝ) : ℕ → Tree (Fin M → ℝ) → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | d+1, V, a, c => if c-a < L/100 then 0 else if Fail L N a c (V []) then c-a else
      atBest (Loud w a c (V [])) (fun i => if Parts L a c (place a c (V [] i)) then
        lost L N w d (below false V) a (place a c (V [] i)) +
          lost L N w d (below true V) (place a c (V [] i)) c else 0) 0

/-- What the argument needs of the path near the places in Z. -/
structure GoodAt (L N l : ℝ) (w : ℝ → ℝ) (Z : Set ℝ) : Prop where
  still : ∀ x ∈ Z, ∀ s, 0 ≤ s → s ≤ l → |w s - w x| ≤ L/1600*(|s-x|+L)
  fine : ∀ x ∈ Z, ∀ k : ℕ, |k/N-x| ≤ 100*L → Fine N w k
  none : ∀ x ∈ Z, ∀ k : ℕ, |k/N-x| ≤ 100*L → ¬PeakAt N w k

theorem lost_nonneg (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c : ℝ}, Inside V → a < c → 0 ≤ lost L N w d V a c := by
  classical
  induction d with
  | zero => intro V a c _ _; exact le_rfl
  | succ d ih =>
    intro V a c hV h
    rw [lost]
    split_ifs
    · exact le_rfl
    · linarith
    · rcases atBest_cases (Loud w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
      have hp := place_mem h (hV [] i)
      split_ifs
      · exact add_nonneg (ih (hV.below _) hp.1) (ih (hV.below _) hp.2)
      · exact le_rfl

/-- The noise of the whole bin. -/
def inc (w : ℝ → ℝ) (a c : ℝ) : ℝ := (w c - w a)^2/(c-a)

theorem inc_split (u : ℝ) : inc w a u + inc w u c = inc w a c + bump w a c u := by unfold inc bump; ring

theorem inc_cost (h : a ≤ c) : inc w a c ≤ cost w a c := by
  have : 0 ≤ (c-a)^3 := pow_nonneg (by linarith) 3
  unfold inc cost; linarith

theorem inc_pruned (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c : ℝ}, Inside V → a < c → inc w a c ≤ pruned w d V a c := by
  induction d with
  | zero => intro V a c _ h; exact inc_cost h.le
  | succ d ih =>
    intro V a c hV h
    rw [pruned]
    refine le_min (inc_cost h.le) ?_
    rcases atBest_cases (Loud w a c (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> rw [e]
    · have hp := place_mem h (hV [] i)
      have := inc_split (w := w) (a := a) (c := c) (place a c (V [] i))
      linarith [ih (hV.below false) hp.1, ih (hV.below true) hp.2, bump_nonneg (w := w) hp.1 hp.2]
    · exact inc_cost h.le

/-- The length of Z in (a,c]. -/
def len (Z : Set ℝ) (a c : ℝ) : ℝ := volume.real (Z ∩ Ioc a c)

theorem len_le (Z : Set ℝ) (h : a ≤ c) : len Z a c ≤ c-a := by
  refine (measureReal_mono inter_subset_right (by simp)).trans (le_of_eq ?_)
  rw [Real.volume_real_Ioc_of_le h]

theorem len_add (Z : Set ℝ) (a u c : ℝ) : len Z a c ≤ len Z a u + len Z u c := by
  refine (measureReal_mono (s₂ := (Z ∩ Ioc a u) ∪ (Z ∩ Ioc u c)) (fun x hx => ?_) ?_).trans
    (measureReal_union_le _ _)
  · rcases le_or_gt x u with h | h
    · exact .inl ⟨hx.1, hx.2.1, h⟩
    · exact .inr ⟨hx.1, h, hx.2.2⟩
  · exact ne_of_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(measure_mono inter_subset_right).trans_lt (by simp),
        (measure_mono inter_subset_right).trans_lt (by simp)⟩))

theorem len_zero (h : ¬∃ z ∈ Z, a ≤ z ∧ z ≤ c) : len Z a c = 0 := by
  have : Z ∩ Ioc a c = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
    exact fun hx => h ⟨x, hx.1, hx.2.1.le, hx.2.2⟩
  simp [len, this]

/-- Near a good place the path is close to its chord. -/
theorem still_dev (hL : 0 < L) (hg : GoodAt L N l w Z) (ha : 0 ≤ a) (hc : c ≤ l) (hr : L ≤ c-a) {z : ℝ}
    (hz : z ∈ Z) (z1 : a ≤ z) (z2 : z ≤ c) {s t : ℝ} (s1 : a ≤ s) (s2 : s ≤ c) (t1 : a ≤ t) (t2 : t ≤ c) :
    |w s - w t| ≤ L*(c-a)/400 := by
  have one {s : ℝ} (s1 : a ≤ s) (s2 : s ≤ c) : |w s - w z| ≤ L/1600*(2*(c-a)) := by
    refine (hg.still z hz s (ha.trans s1) (s2.trans hc)).trans ?_
    have : |s-z| ≤ c-a := by rw [abs_le]; constructor <;> linarith
    gcongr; linarith
  have e : w s - w t = (w s - w z) - (w t - w z) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith [one s1 s2, one t1 t2]

theorem dev_le {K : ℝ} (h1 : a < u) (h2 : u < c) (ha : |w u - w a| ≤ K) (hc : |w u - w c| ≤ K) :
    |dev w a c u| ≤ K := by
  have p3 : 0 < c-a := by linarith
  have e : dev w a c u = ((w u - w a)*(c-u) + (w u - w c)*(u-a))/(c-a) := by
    unfold dev; field_simp; ring
  rw [e, abs_div, abs_of_pos p3, div_le_iff₀ p3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2)]
  nlinarith [mul_le_mul_of_nonneg_right ha (sub_pos.mpr h2).le, mul_le_mul_of_nonneg_right hc (sub_pos.mpr h1).le]

theorem leaf_pays (hL : 0 < L) (Z : Set ℝ) (h : a < c) (hr : L/100 ≤ c-a) :
    inc w a c + L^2/120000*len Z a c ≤ cost w a c := by
  have h0 : 0 < c-a := by linarith
  have h1 : L^2/120000*len Z a c ≤ (L/100)^2/12*(c-a) := by
    have := len_le Z h.le
    calc _ ≤ L^2/120000*(c-a) := by gcongr
      _ = _ := by ring
  have h2 : (L/100)^2/12*(c-a) ≤ (c-a)^2/12*(c-a) := by gcongr
  unfold inc cost
  linarith [show (c-a)^2/12*(c-a) = (c-a)^3/12 by ring]

/-- **Every pruning pays L²/120000 per unit of length of the good places, up to what is lost.** -/
theorem cart_cost (h : Big N L) (hg : GoodAt L N l w Z) (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c : ℝ},
    Inside V → 0 ≤ a → c ≤ l → L < c-a →
    inc w a c + L^2/120000*(len Z a c - lost L N w d V a c) ≤ pruned w d V a c := by
  classical
  have hL := h.L0
  have hN := h.N0
  set k₀ := L^2/120000 with hk
  have hk0 : 0 < k₀ := by positivity
  -- a leaf, and a bin without good places
  have leaf {d : ℕ} {V : Tree (Fin M → ℝ)} {a c : ℝ} (hV : Inside V) (hac : a < c) (hr : L/100 ≤ c-a) :
      inc w a c + k₀*(len Z a c - lost L N w d V a c) ≤ cost w a c := by
    have h1 := leaf_pays (w := w) hL Z hac hr
    rw [← hk] at h1
    have := mul_nonneg hk0.le (lost_nonneg (L := L) (N := N) (w := w) d hV hac)
    rw [mul_sub]; linarith
  have empty {d : ℕ} {V : Tree (Fin M → ℝ)} {a c x : ℝ} (hV : Inside V) (hac : a < c)
      (hx : inc w a c ≤ x) (hz : len Z a c ≤ lost L N w d V a c) :
      inc w a c + k₀*(len Z a c - lost L N w d V a c) ≤ x := by
    have := mul_le_mul_of_nonneg_left hz hk0.le
    linarith
  induction d with
  | zero => intro V a c hV _ _ hr; exact leaf hV (by linarith) (by linarith)
  | succ d ih =>
    intro V a c hV ha hc hr
    have hac : a < c := by linarith
    have hr0 : 0 < c-a := by linarith
    by_cases hz : ∃ z ∈ Z, a ≤ z ∧ z ≤ c
    swap
    · exact empty hV hac (inc_pruned _ hV hac) (by rw [len_zero hz]; exact lost_nonneg _ hV hac)
    by_cases hF : Fail L N a c (V [])
    · refine empty hV hac (inc_pruned _ hV hac) ?_
      rw [lost, ite_eq_right (by linarith), ite_eq_left hF]; exact len_le Z hac.le
    obtain ⟨z, hz, z1, z2⟩ := hz
    have hst {s t : ℝ} := still_dev hL hg ha hc hr.le hz z1 z2 (s := s) (t := t)
    simp only [Fail, not_or, not_and, not_forall, not_not] at hF
    obtain ⟨hF1, hF2⟩ := hF
    obtain ⟨j, j1, j2⟩ := hF1 hr
    have hlost : lost L N w (d+1) V a c = atBest (Loud w a c (V [])) (fun i =>
        if Parts L a c (place a c (V [] i)) then lost L N w d (below false V) a (place a c (V [] i)) +
          lost L N w d (below true V) (place a c (V [] i)) c else 0) 0 := by
      rw [lost, ite_eq_right (by linarith), ite_eq_right]
      simp only [Fail, not_or, not_and, not_forall, not_not]
      exact ⟨fun _ => ⟨j, j1, j2⟩, hF2⟩
    rw [pruned]
    refine le_min (leaf hV hac (by linarith)) ?_
    rcases atBest_cases (Loud w a c (V [])) with ⟨i, hi, e⟩ | ⟨_, e⟩
    swap
    · rw [e]; exact leaf hV hac (by linarith)
    rw [hlost, e, e]
    have hp := place_mem hac (hV [] i)
    set u := place a c (V [] i) with hu
    have hsplit := inc_split (w := w) (a := a) (c := c) u
    have i1 := inc_pruned (w := w) d (hV.below false) hp.1
    have i2 := inc_pruned (w := w) d (hV.below true) hp.2
    set D := reach L (c-a) with hD
    have D1 : D ≤ (c-a)/4 := min_le_left _ _
    have D2 : L/4 ≤ D := le_min (by linarith) (by linarith)
    have D0 : 0 ≤ D := by linarith
    have hv := place_mem hac (hV [] j)
    by_cases hend : u-a ≤ D/25 ∨ c-u ≤ D/25
    · -- a cut near an end is noisy
      have hb := loud_mid (w := w) (by linarith) D1 hp.1 hp.2 j1 j2 (hi j) (by
        refine (dev_le hv.1 hv.2 (hst hv.1.le hv.2.le le_rfl hac.le)
          (hst hv.1.le hv.2.le hac.le le_rfl)).trans ?_
        nlinarith) hend
      have h0 : 0 ≤ if Parts L a c u then lost L N w d (below false V) a u +
          lost L N w d (below true V) u c else 0 := by
        split_ifs
        · exact add_nonneg (lost_nonneg _ (hV.below _) hp.1) (lost_nonneg _ (hV.below _) hp.2)
        · exact le_rfl
      have h1 : k₀*len Z a c ≤ D*(c-a)^2/20 := by
        calc _ ≤ k₀*(c-a) := by gcongr; exact len_le Z hac.le
          _ ≤ L/4*(L*(c-a))/20 := by rw [hk]; nlinarith [mul_pos (mul_pos hL hL) hr0]
          _ ≤ D*((c-a)*(c-a))/20 := by gcongr
          _ = _ := by ring
      have := mul_nonneg hk0.le h0
      linarith
    push Not at hend
    obtain ⟨e1, e2⟩ := hend
    have hpar : Parts L a c u := ⟨by linarith, by linarith⟩
    rw [ite_eq_left hpar]
    have child {V' : Tree (Fin M → ℝ)} {a' c' : ℝ} (hV' : Inside V')
        (hside : a' = a ∧ c' = u ∨ a' = u ∧ c' = c) (hsize : D/25 < c'-a') :
        inc w a' c' + k₀*(len Z a' c' - lost L N w d V' a' c') ≤ pruned w d V' a' c' := by
      have hh : a ≤ a' ∧ c' ≤ c := by
        rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨le_rfl, hp.2.le⟩, ⟨hp.1.le, le_rfl⟩]
      have hac' : a' < c' := by linarith
      rcases lt_or_ge L (c'-a') with hbig | hsmall
      · exact ih hV' (ha.trans hh.1) (hh.2.trans hc) hbig
      have hr100 : c-a ≤ 100*L := by
        by_contra hn
        have : D = 25*L := min_eq_right (by linarith)
        linarith
      have hDr : D = (c-a)/4 := min_eq_left (by linarith)
      cases d with
      | zero => exact leaf hV' hac' (by linarith)
      | succ d =>
      by_cases hz' : ∃ z ∈ Z, a' ≤ z ∧ z ≤ c'
      swap
      · exact empty hV' hac' (inc_pruned _ hV' hac') (by rw [len_zero hz']; exact lost_nonneg _ hV' hac')
      by_cases hF' : Fail L N a' c' (V' [])
      · refine empty hV' hac' (inc_pruned _ hV' hac') ?_
        rw [lost, ite_eq_right (by linarith), ite_eq_left hF']; exact len_le Z hac'.le
      have hDn : Dense N a' c' (V' []) := by
        by_contra hn; exact hF' (.inr ⟨by linarith, hn⟩)
      have hl0 := lost_nonneg (L := L) (N := N) (w := w) (d+1) hV' hac'
      rw [pruned]
      refine le_min (leaf hV' hac' (by linarith)) ?_
      rcases atBest_cases (Loud w a' c' (V' [])) with ⟨i', hi', e'⟩ | ⟨_, e'⟩
      swap
      · rw [e']; exact leaf hV' hac' (by linarith)
      rw [e']
      have hp' := place_mem hac' (hV' [] i')
      have q1 := inc_pruned (w := w) d (hV'.below false) hp'.1
      have q2 := inc_pruned (w := w) d (hV'.below true) hp'.2
      have q3 := inc_split (w := w) (a := a') (c := c') (place a' c' (V' [] i'))
      have pay : L^3/8 ≤ bump w a' c' (place a' c' (V' [] i')) := by
        by_contra hcheap
        have cell {k : ℕ} (k1 : a ≤ k/N) (k2 : k/N ≤ c) : |k/N-z| ≤ 100*L := by
          rw [abs_le]; constructor <;> linarith
        have hs2 : |w c' - w a'| ≤ L*(c'-a') := by
          refine (hst (hh.1.trans hac'.le) hh.2 hh.1 (hac'.le.trans hh.2)).trans ?_
          have : (c-a) ≤ 100*(c'-a') := by linarith
          nlinarith
        have hpk := cheap_peak h (hV []) (hV' []) ha hac hr100 hu (by linarith) (by linarith) (by linarith)
          (by linarith) hi ((dev_le hp.1 hp.2 (hst hp.1.le hp.2.le le_rfl hac.le)
            (hst hp.1.le hp.2.le hac.le le_rfl)).trans (by nlinarith))
          ((hst hac.le le_rfl le_rfl hac.le).trans (by nlinarith)) (hF2 hr100) hside hsmall hs2 hDn hi'
          (not_le.mp hcheap).le fun k k1 k2 => hg.fine z hz k (cell k1 k2)
        refine hg.none z hz _ (cell ?_ ?_) hpk
        · have h1 : u < (⌊u*N⌋₊+1)/N := by rw [lt_div_iff₀ hN]; exact Nat.lt_floor_add_one _
          have h2 := h.fits
          have h3 : 1/N ≤ (steps N+2)/N := by gcongr; linarith [show (0:ℝ) ≤ steps N by positivity]
          rw [add_div] at h1; linarith
        · have h1 : (⌊u*N⌋₊:ℝ)/N ≤ u := by
            rw [div_le_iff₀ hN]; exact Nat.floor_le (mul_nonneg (ha.trans hp.1.le) hN.le)
          linarith [hp.2]
      have h1 : k₀*len Z a' c' ≤ L^3/8 := by
        calc _ ≤ k₀*L := by gcongr; exact (len_le Z hac'.le).trans hsmall
          _ ≤ _ := by rw [hk]; nlinarith [pow_pos hL 3]
      have := mul_nonneg hk0.le hl0
      linarith
    have c1 := child (hV.below false) (.inl ⟨rfl, rfl⟩) e1
    have c2 := child (hV.below true) (.inr ⟨rfl, rfl⟩) e2
    have c3 := mul_le_mul_of_nonneg_left (len_add Z a u c) hk0.le
    have c4 := bump_nonneg (w := w) hp.1 hp.2
    linarith

end OracleCount.RandomCuts
