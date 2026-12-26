module

public import OneFunction.Main
public import UniqueKnots.ObsMain
public import UniqueKnots.CutFree
public import UniqueKnots.CutTurn

/-!
# One best list of knots (Theorem 2)

Let `s` and `s'` be two best lists. They are the same function by `one_histogram_bins`. If a knot of
`s` is not in `s'`, it cuts a bin of `s'` into two bins of the same height (`knot_on_curve`). By
`balance_cut` the density has the same mean on both sides. So there is a turning point in this bin,
and `freePeak_null` applies, as `s'` has a knot at an observation by `shared_observation`. So each
knot of `s` is in `s'`, and conversely.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts Rigid OneFunction

variable {n : ℕ} {X : Fin n → ℝ} {f f' f'' g : ℝ → ℝ} {s s' : List Knot}

/-- **Two lists for one function.** A knot of `s` that is not in `s'` cuts a bin of `s'` into two
occupied bins of the same height. -/
theorem free_cut_of_ne (hn : 0 < n) (h : IsPartition X s) (h' : IsPartition X s')
    (e : histogram n s = histogram n s')
    (hp : ∀ u p q v, s' = u ++ p :: q :: v → 0 < height n p q) {t : Knot} (ht : t ∈ s)
    (ht' : t ∉ s') : ∃ u p q v, s' = u ++ p :: q :: v ∧ p.1 < t.1 ∧ t.1 < q.1 ∧
      height n p t = height n p q ∧ height n t q = height n p q ∧ p.2 < t.2 ∧ t.2 < q.2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have c1 := knot_on_curve h e t ht
  have hne : ∀ k ∈ s', k.1 ≠ t.1 := fun k hk hkt => ht' <| by
    have c2 := knot_on_curve h' rfl k hk
    rw [hkt, ← c1, div_left_inj₀ n0.ne'] at c2
    have : k = t := Prod.ext hkt (by exact_mod_cast c2)
    exact this ▸ hk
  have h01 := h.mem_Icc t ht
  obtain ⟨m0, m1⟩ := ends_mem h'
  obtain ⟨u, p, q, v, e', h1, h2⟩ := Notch.exists_bin h'
    (lt_of_le_of_ne h01.1 (hne _ m0)) (lt_of_le_of_ne h01.2 (hne _ m1).symm) hne
  have hH := hp u p q v e'
  have c2 := knot_on_curve h' rfl p (by rw [e']; simp)
  have ii := integrable_histogram n s'
  have c3 : ∫ x in p.1..t.1, histogram n s' x = height n p q * (t.1 - p.1) := by
    have : ∫ x in p.1..t.1, histogram n s' x = ∫ _ in p.1..t.1, height n p q := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h1.le] at hx
      rw [e']
      exact histogram_bin (e' ▸ h').chain hx.1 (hx.2.trans_lt h2)
    rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have c4 : ((t.2 : ℝ) - p.2) = height n p q * (n * (t.1 - p.1)) := by
    have : ((t.2 : ℝ) - p.2) / n = height n p q * (t.1 - p.1) := by
      rw [sub_div, c1, c2, intervalIntegral.integral_interval_sub_left ii.intervalIntegrable
        ii.intervalIntegrable, c3]
    rw [div_eq_iff n0.ne'] at this
    linarith
  have a1 := sub_pos.2 h1
  have a2 := sub_pos.2 h2
  have a3 := sub_pos.2 (h1.trans h2)
  have c5 : ((q.2 : ℝ) - p.2) = height n p q * (n * (q.1 - p.1)) := by
    rw [height]; field_simp
  have c6 : ((q.2 : ℝ) - t.2) = height n p q * (n * (q.1 - t.1)) := by linarith
  refine ⟨u, p, q, v, e', h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [height, c4, mul_div_cancel_right₀ _ (by positivity)]
  · rw [height, c6, mul_div_cancel_right₀ _ (by positivity)]
  · have : 0 < (t.2 : ℝ) - p.2 := by rw [c4]; positivity
    exact_mod_cast sub_pos.1 this
  · have : 0 < (q.2 : ℝ) - t.2 := by rw [c6]; positivity
    exact_mod_cast sub_pos.1 this

/-- Equal heights and equal means at a cut are a zero of the balance. -/
theorem bal_eq_zero (hn : 0 < n) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x) {p q t : Knot}
    (h0 : 0 ≤ p.1) (h1 : p.1 < t.1) (h2 : t.1 < q.1) (h3 : q.1 ≤ 1) (c1 : p.2 < t.2)
    (c2 : t.2 < q.2) (hh : height n p t = height n p q) (hm : mean f p t = mean f t q) :
    bal g (share p q t.2) p.1 q.1 = 0 := by
  have a1 := sub_pos.2 h1
  have a2 := sub_pos.2 h2
  have a3 := sub_pos.2 (h1.trans h2)
  have b1 : (0 : ℝ) < t.2 - p.2 := sub_pos.2 (by exact_mod_cast c1)
  have b3 : (0 : ℝ) < q.2 - p.2 := sub_pos.2 (by exact_mod_cast c1.trans c2)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have es : share p q t.2 = (t.1 - p.1) / (q.1 - p.1) := by
    rw [height, height, div_eq_div_iff (by positivity) (by positivity)] at hh
    rw [share, div_eq_div_iff b3.ne' a3.ne']
    have : (n : ℝ) * ((t.2 - p.2) * (q.1 - p.1)) = n * ((t.1 - p.1) * (q.2 - p.2)) := by linarith
    exact mul_left_cancel₀ n0.ne' this
  have et : (1 - share p q t.2) * p.1 + share p q t.2 * q.1 = t.1 := by
    rw [es]; field_simp; ring
  have cg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ∫ x in a..b, g x = ∫ x in a..b, f x := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le hab] at hx; exact hgf x ⟨ha.trans hx.1, hx.2.trans hb⟩
  rw [bal, et, cg h0 h1.le (h2.le.trans h3), cg (h0.trans h1.le) h2.le h3, es]
  rw [mean, mean, div_eq_div_iff a1.ne' a2.ne'] at hm
  field_simp
  linarith

/-- The conditions on the sample under which there is only one best list. -/
structure Good (f f' f'' g : ℝ → ℝ) (Z : Finset ℝ) (ε K : ℝ) (X : Fin n → ℝ) : Prop where
  one : ∀ s s', IsOptimal f X s → IsOptimal f X s' → histogram n s = histogram n s'
  bins : ∀ u p q v, IsOptimal f X (u ++ p :: q :: v) →
    K / 2 ≤ height n p q ∧ ∫ x in p.1..q.1, (|f' x| + |f'' x|) ≤ ε
  bal : ∀ u p q v z, IsOptimal f X (u ++ p :: q :: v) → p.1 < z.1 → z.1 < q.1 → p.2 < z.2 →
    z.2 < q.2 → below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1 → height n p z = height n z q →
      mean f p z = mean f z q
  peak : ∀ t ∈ Z, ∀ s, ¬ FreePeak f g ε t X s ∧ ¬ FreePeak f (fun x => -g x) ε t X s
  fixed : ∃ i, X i ∈ Ioo (0 : ℝ) 1 ∧ ∀ s, IsOptimal f X s → (X i, below X (X i)) ∈ s

/-- Then each knot of a best list is a knot of every other one. -/
theorem Good.subset {Z : Finset ℝ} {ε K : ℝ} (hf : Smooth2 f f' f'') (hn : 0 < n) (K0 : 0 < K)
    (hε : ε ≤ 1 / 1000 * K) (hg : Continuous g) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x)
    (hZ : Turns g Z) (hs : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ t in a..b, (|f' t| + |f'' t|) ≤ ε → ∀ x ∈ Z, ∀ y ∈ Z, x ∈ Ioo a b → y ∈ Ioo a b → x = y)
    (G : Good f f' f'' g Z ε K X) (h : IsOptimal f X s) (h' : IsOptimal f X s') {t : Knot}
    (ht : t ∈ s) : t ∈ s' := by
  by_contra ht'
  obtain ⟨u, p, q, v, e, h1, h2, k1, k2, c1, c2⟩ := free_cut_of_ne hn h.1 h'.1 (G.one s s' h h')
    (fun u p q v e => (half_pos K0).trans_le (G.bins u p q v (e ▸ h')).1) ht ht'
  obtain ⟨b0, b1, b2, -⟩ := (e ▸ h').1.bin
  have hb := bal_eq_zero hn hgf b0 h1 h2 b2 c1 c2 k1
    (G.bal u p q v t (e ▸ h') h1 h2 c1 c2 (h.1.count t ht) (k1.trans k2.symm))
  have q1 : (0 : ℝ) < t.2 - p.2 := sub_pos.2 (by exact_mod_cast c1)
  have q2 : (0 : ℝ) < q.2 - t.2 := sub_pos.2 (by exact_mod_cast c2)
  obtain ⟨z, hz, hz', hP⟩ := exists_peak hg hZ b0 b1 b2
    (hs _ _ b0 b1.le b2 (G.bins u p q v (e ▸ h')).2)
    (div_pos q1 (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) hb
  have high : ∀ u p q v, s' = u ++ p :: q :: v → High f n ε p q := fun u p q v e => by
    obtain ⟨a, b⟩ := G.bins u p q v (e ▸ h')
    obtain ⟨b0, b1, b2, -⟩ := (e ▸ h').1.bin
    exact ⟨fun x hx y hy => (change_le hf b0 b1.le b2 hx hy).trans b, by linarith⟩
  obtain ⟨i, i1, i2⟩ := G.fixed
  have fix : ∃ k ∈ s', k.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ i, X i = k.1 := ⟨_, i2 s' h', i1, i, rfl⟩
  rcases hP with hP | hP
  · exact (G.peak z hz s').1 ⟨h', high, fix, u, p, q, v, t.2, e, c1, c2, hP, hz', hb⟩
  · exact (G.peak z hz s').2 ⟨h', high, fix, u, p, q, v, t.2, e, c1, c2, hP, hz', by
      rw [bal_neg, hb, neg_zero]⟩

/-- **One list of knots.** -/
theorem one_list : OneList := by
  intro f f' f'' hf ⟨Z, hZ⟩
  obtain ⟨K, K0, hK⟩ := hf.lower
  obtain ⟨ε, ε0, hε, hs⟩ := exists_small hf hZ (show (0 : ℝ) < 1 / 1000 * K by positivity)
  have c0 : ContinuousOn f (Icc 0 1) := fun x hx => (hf.one x hx).continuousWithinAt
  -- a continuous function on the line that is `f` on [0,1]
  let g : ℝ → ℝ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict f)
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.1 c0).Icc_extend'
  have hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x := fun x hx => IccExtend_of_mem _ _ hx
  have hZ' : Turns g Z := fun a b ha hab hb h => by
    have e : EqOn f g (Icc a b) := fun x hx => (hgf x ⟨ha.trans hx.1, hx.2.trans hb⟩).symm
    exact (hZ a b ha hab hb h).imp (·.congr e) (·.congr e)
  -- a place where `f` is steep
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, f' x ≠ 0 := by
    by_contra! h
    exact (growth_pos hf hZ le_rfl one_pos le_rfl).ne'
      (integral_flat hf le_rfl zero_le_one le_rfl h)
  have h1 := one_histogram_bins hf K0 hK ε0 hε
  have h2 := shared_observation hf (u := x / 2) (v := (x + 1) / 2) (by linarith [hx.1])
    (by linarith [hx.2]) (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'
  have hP (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := sampleLaw_prob hf.density n
  refine (h1.add h2).of_eventually (fun n => measureReal_le_one) ?_
  filter_upwards [eventually_gt_atTop 0] with n n0
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hX : ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Icc (0 : ℝ) 1 :=
    ae_sample hf.density (by rw [ae_iff]; exact law_compl hf.density)
  have null {g : ℝ → ℝ} (hg : Continuous g) :
      ∀ᵐ X ∂sampleLaw f n, ∀ t ∈ Z, ∀ s, ¬ FreePeak f g ε t X s := by
    refine (ae_ball_iff Z.countable_toSet).2 fun t _ => (sampleLaw_ac f n).ae_le ?_
    have := freePeak_null (n := n) (ω := ε) (t₀ := t) hf.density (c0.mono Ioo_subset_Icc_self) hg
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with X hX s h using hX ⟨s, h⟩
  filter_upwards [hX, balance_cut hf.density n, null hg, null hg.neg] with X x1 x2 x3 x4 (x5 : ¬ _)
  by_contra hne
  simp only [Set.mem_union, not_or] at hne
  obtain ⟨⟨a1, a2⟩, i, i1, i2⟩ := And.intro (not_not.1 hne.1) (not_not.1 hne.2)
  have G : Good f f' f'' g Z ε K X := ⟨a1, a2, x2, fun t ht s => ⟨x3 t ht s, x4 t ht s⟩, i,
    ⟨by linarith [i1.1, hx.1], by linarith [i1.2, hx.2]⟩, i2⟩
  obtain ⟨s, h⟩ := exists_optimal hf.density n0 x1
  exact x5 ⟨s, h, fun s' h' => partition_ext h'.1 h.1 fun t =>
    ⟨G.subset hf n0 K0 hε hg hgf hZ' hs h' h, G.subset hf n0 K0 hε hg hgf hZ' hs h h'⟩⟩

end UniqueKnots
