module

public import RegularSecond.LineFormula.NearXi
public import RegularSecond.LineGap.Pairs

/-! # A grid and a nearby grid on a bounded region

Over a bounded region the noise lies below its mean by at most the statistic of the heavy bins of a
nearby grid, up to terms that are small for every sample. -/

open MeasureTheory Set Real Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Upper LineGap

variable {f : ℝ → ℝ} {n : ℕ} {h a h' a' : ℝ}

/-- One-sided stability, also in the masses. -/
theorem stab {J : Finset ℤ} {p p' y y' : ℤ → ℝ} {Δ θ c c' m l : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : 0 ≤ c) (hc' : 0 < c') (hcc : c ≤ (1 + θ) * c') (hl : 0 < l) (hy : ∀ j ∈ J, |y j - y' j| ≤ Δ)
    (hp : ∀ j ∈ J, n * (p j - p' j) ≤ 1) (hp0 : ∀ j ∈ J, 0 ≤ p' j) (hm : ∀ j ∈ J, p' j ≤ m)
    (hs : ∑ j ∈ J, p' j ≤ 1) (hlp : ∀ j ∈ J, l ≤ n * p' j) (hm0 : 0 ≤ m) :
    c * ∑ j ∈ J, (n * p j - y j ^ 2) ≤
      max (-∑ j ∈ J, c' * (y' j ^ 2 - n * p' j * (1 - p' j))) 0 +
        c * (θ * n + n * m + n / l * (1 + Δ ^ 2 / θ)) := by
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  have hcard : (J.card : ℝ) ≤ n / l := by
    rw [le_div_iff₀ hl, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ hlp).trans ?_
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hn hs
  set T := ∑ j ∈ J, (y' j ^ 2 - n * p' j * (1 - p' j))
  have h1 : ∑ j ∈ J, (n * p j - y j ^ 2) ≤ (1 - θ) * -T + (θ * n + n * m + n / l * (1 + Δ ^ 2 / θ)) := by
    have h2 : ∀ j ∈ J, n * p j - y j ^ 2 ≤ (1 - θ) * -(y' j ^ 2 - n * p' j * (1 - p' j)) +
        ((θ * n + n * m) * p' j + (1 + Δ ^ 2 / θ)) := by
      intro j hj
      have k1 := hp j hj; have k2 := hp0 j hj; have k3 := hm j hj
      have k4 : (y j - y' j) ^ 2 ≤ Δ ^ 2 := sq_le_sq' (by linarith [(abs_le.mp (hy j hj)).1]) (abs_le.mp (hy j hj)).2
      have k5 : (1 - θ) * y' j ^ 2 - (y j - y' j) ^ 2 / θ ≤ y j ^ 2 := by
        have : y j ^ 2 - ((1 - θ) * y' j ^ 2 - (y j - y' j) ^ 2 / θ) =
          (θ * y' j + (y j - y' j)) ^ 2 / θ + (y j - y' j) ^ 2 := by field_simp; ring
        have : 0 ≤ (θ * y' j + (y j - y' j)) ^ 2 / θ + (y j - y' j) ^ 2 := by positivity
        linarith
      have k6 : (y j - y' j) ^ 2 / θ ≤ Δ ^ 2 / θ := by gcongr
      have k7 : n * p' j * p' j ≤ n * m * p' j := by gcongr
      have k8 : 0 ≤ θ * (n * p' j * p' j) := by positivity
      nlinarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]
    have k1 : (θ * n + n * m) * ∑ j ∈ J, p' j ≤ θ * n + n * m := mul_le_of_le_one_right (by positivity) hs
    have k2 : J.card * (1 + Δ ^ 2 / θ) ≤ n / l * (1 + Δ ^ 2 / θ) := by gcongr
    linarith
  rw [← Finset.mul_sum]
  have h3 : c * ((1 - θ) * -T) ≤ max (-(c' * T)) 0 := by
    rcases le_total (-T) 0 with h | h
    · refine le_trans ?_ (le_max_right _ _)
      rw [← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (by linarith)) h
    · refine le_trans ?_ (le_max_left _ _)
      calc c * ((1 - θ) * -T) ≤ (1 + θ) * c' * ((1 - θ) * -T) := by
            have : 0 ≤ (1 - θ) * -T := mul_nonneg (by linarith) h
            gcongr
        _ = c' * -T - θ ^ 2 * (c' * -T) := by ring
        _ ≤ -(c' * T) := by
            have : 0 ≤ θ ^ 2 * (c' * -T) := by positivity
            linarith
  calc _ ≤ c * ((1 - θ) * -T + (θ * n + n * m + n / l * (1 + Δ ^ 2 / θ))) := by gcongr
    _ ≤ _ := by rw [mul_add]; gcongr

/-- Masses of short intervals. -/
theorem mass_short (hw : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) {s t : ℝ} (hst : s ≤ t) :
    (dlaw f).real (Ioc s t) ≤ F * (t - s) := by
  rw [dlaw_real_weak hw measurableSet_Ioc]
  have := setIntegral_mono (μ := volume) (s := Ioc s t) hw.integrable.integrableOn
    (integrableOn_const (C := F) measure_Ioc_lt_top.ne) hF
  refine this.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst]; ring

/-- **Nearby bins.** The masses are close, and when no two observations are close, so are the counts. -/
theorem dev_near (hw : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) {η l r l' r' : ℝ}
    (hl : |l - l'| ≤ η) (hr : |r - r'| ≤ η) :
    |(dlaw f).real (Ioc l r) - (dlaw f).real (Ioc l' r')| ≤ 2 * (F * η) ∧
    ∀ X : Fin n → ℝ, Apart η X →
      |dev (dlaw f) (Ioc l r) X - dev (dlaw f) (Ioc l' r') X| ≤ 2 + n * (2 * (F * η)) := by
  classical
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have hF0 : 0 ≤ F := (hw.nonneg 0).trans (hF 0)
  let S (s t : ℝ) := Ioc (min s t) (max s t)
  have hS {s t : ℝ} (h : |s - t| ≤ η) : (dlaw f).real (S s t) ≤ F * η := by
    refine (mass_short hw hF min_le_max).trans ?_
    rw [max_sub_min_eq_abs, abs_sub_comm]; gcongr
  have sub (l r l' r' : ℝ) : Ioc l r ⊆ Ioc l' r' ∪ (S l l' ∪ S r r') := by
    intro x hx
    simp only [S, mem_union, mem_Ioc, min_lt_iff, le_max_iff]
    by_cases h1 : l' < x
    · by_cases h2 : x ≤ r'
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr ⟨.inr (not_le.mp h2), .inl hx.2⟩)
    · exact .inr (.inl ⟨.inl hx.1, .inr (not_lt.mp h1)⟩)
  have h1 : |(dlaw f).real (Ioc l r) - (dlaw f).real (Ioc l' r')| ≤ 2 * (F * η) := by
    have a1 := (measureReal_mono (sub l r l' r') (measure_ne_top (dlaw f) _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    have a2 := (measureReal_mono (sub l' r' l r) (measure_ne_top (dlaw f) _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    have b1 := hS hl; have b2 := hS hr
    have b3 := hS (abs_sub_comm l l' ▸ hl); have b4 := hS (abs_sub_comm r r' ▸ hr)
    rw [abs_le]; constructor <;> linarith
  refine ⟨h1, fun X hX => ?_⟩
  let N (S : Set ℝ) : ℝ := ∑ i, if X i ∈ S then (1:ℝ) else 0
  have hN {s t : ℝ} (h : |s - t| ≤ η) : N (S s t) ≤ 1 := by
    have : (Finset.univ.filter fun i => X i ∈ S s t).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi k hk => ?_
      by_contra hik
      have k1 := (Finset.mem_filter.mp hi).2; have k2 := (Finset.mem_filter.mp hk).2
      refine absurd (hX i k hik) (not_lt.mpr (le_trans ?_ h))
      have := max_sub_min_eq_abs s t
      rw [abs_sub_comm s t, ← this, abs_le]
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    calc N (S s t) = ((Finset.univ.filter fun i => X i ∈ S s t).card : ℝ) := by
          simp only [N, Finset.card_filter]; push_cast; congr!
      _ ≤ 1 := by exact_mod_cast this
  have hNs (l r l' r' : ℝ) : N (Ioc l r) ≤ N (Ioc l' r') + (N (S l l') + N (S r r')) := by
    simp only [N, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have key := @sub l r l' r' (X i)
    have p (S : Set ℝ) : (0:ℝ) ≤ if X i ∈ S then (1:ℝ) else 0 := by split_ifs <;> norm_num
    by_cases h : X i ∈ Ioc l r
    · rcases key h with h2 | h2 | h2
      · rw [ite_eq_left h, ite_eq_left h2]; linarith [p (S l l'), p (S r r')]
      · rw [ite_eq_left h, ite_eq_left h2]; linarith [p (Ioc l' r'), p (S r r')]
      · rw [ite_eq_left h, ite_eq_left h2]; linarith [p (Ioc l' r'), p (S l l')]
    · rw [ite_eq_right h]; linarith [p (Ioc l' r'), p (S l l'), p (S r r')]
  have a1 := hNs l r l' r'; have a2 := hNs l' r' l r
  have b1 := hN hl; have b2 := hN hr
  have b3 := hN (abs_sub_comm l l' ▸ hl); have b4 := hN (abs_sub_comm r r' ▸ hr)
  have c1 : |N (Ioc l r) - N (Ioc l' r')| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have e : dev (dlaw f) (Ioc l r) X - dev (dlaw f) (Ioc l' r') X = (N (Ioc l r) - N (Ioc l' r')) -
      n * ((dlaw f).real (Ioc l r) - (dlaw f).real (Ioc l' r')) := by
    simp only [dev, N]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add c1 ?_)
  rw [abs_mul, abs_of_nonneg n.cast_nonneg]; gcongr

/-- On a bin the deficit is constant. -/
theorem dens_cell (hw : WeakDensity f) (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) (j : ℤ) :
    ∫ x in cell h a j, dens f h a X x = 1 / (n ^ 2 * h) *
      (n * (dlaw f).real (cell h a j) - dev (dlaw f) (cell h a j) X ^ 2) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e1 : (count h a X j : ℝ) = ∑ i, if X i ∈ cell h a j then (1:ℝ) else 0 := by
    rw [count, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => by simp only [bin_eq_iff hh]
  have e2 : (dlaw f).real (cell h a j) = mass f h a j := dlaw_real_weak hw (measurableSet_cell h a j)
  have e3 : dev (dlaw f) (cell h a j) X = count h a X j - n * mass f h a j := by rw [dev, e1, e2]
  have e4 : EqOn (dens f h a X) (fun _ => mass f h a j / h / (n * h) -
      (count h a X j / (n * h) - mass f h a j / h) ^ 2) (cell h a j) := fun x hx => by
    simp only [dens, avg, hist, (bin_eq_iff hh).mpr hx]
  rw [setIntegral_congr_fun (measurableSet_cell h a j) e4, setIntegral_const_cell hh, e2, e3]
  field_simp

/-- **A bounded region.** The bins in J lie in the region, and the points of the region in other bins
lie in Z or in bins with little mass. -/
theorem split_mid (hw : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) (hh : 0 < h) (hn : 0 < n)
    {R : ℕ} {J : Finset ℤ} {Z : Set ℝ} {μ v : ℝ} (hJ : ∀ j ∈ J, cell h a j ⊆ Ioc (-(R:ℝ)) R)
    (hZ : MeasurableSet Z) (hZt : volume Z ≠ ⊤) (hZv : volume.real Z ≤ v) (hμ : 0 ≤ μ)
    (hB : ∀ x ∈ Ioc (-(R:ℝ)) R, bin h a x ∉ J → x ∈ Z ∨ (dlaw f).real (cell h a (bin h a x)) ≤ μ)
    (X : Fin n → ℝ) : ∑ i ∈ mid R, ∫ x in piece i, dens f h a X x ≤
      1 / (n ^ 2 * h) * (∑ j ∈ J, (n * (dlaw f).real (cell h a j) - dev (dlaw f) (cell h a j) X ^ 2)) +
        (2 * R * (μ / h) + v * F) / (n * h) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF0 : 0 ≤ F := (hw.nonneg 0).trans (hF 0)
  have hi := dens_integrable_weak (a := a) hw hh X
  set B := Ioc (-(R:ℝ)) R
  set U := ⋃ j ∈ J, cell h a j
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ => measurableSet_cell h a j
  have hUB : U ⊆ B := iUnion₂_subset hJ
  have hreg : region (mid R) = B := by
    ext x
    simp only [region, mem_iUnion, exists_prop, piece, mid, Finset.mem_Ico, B, mem_Ioc]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩
      have h1 : (-R:ℝ) ≤ i := by exact_mod_cast h1
      have h2 : (i:ℝ) + 1 ≤ R := by exact_mod_cast h2
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h3 := Int.ceil_lt_add_one x; have h4 := Int.le_ceil x
      refine ⟨⌈x⌉ - 1, ⟨?_, ?_⟩, by push_cast; linarith, by push_cast; linarith⟩
      · have : (-R:ℤ) < ⌈x⌉ := Int.lt_ceil.mpr (by push_cast; exact h1)
        omega
      · have : ⌈x⌉ ≤ (R:ℤ) := Int.ceil_le.mpr (by exact_mod_cast h2)
        omega
  have e1 : ∑ i ∈ mid R, ∫ x in piece i, dens f h a X x = ∫ x in B, dens f h a X x := by
    rw [← hreg, region, integral_biUnion_finset _ (fun i _ => measurableSet_piece i)
      (fun i _ j _ hij => ?_) fun i _ => hi.integrableOn]
    refine Set.disjoint_left.mpr fun x hx hx' => hij ?_
    have a1 := hx.1.trans_le hx'.2
    have a2 := hx'.1.trans_le hx.2
    have a3 : i < j + 1 := by exact_mod_cast a1
    have a4 : j < i + 1 := by exact_mod_cast a2
    omega
  have e2 : ∫ x in B, dens f h a X x = (∫ x in U, dens f h a X x) + ∫ x in B \ U, dens f h a X x := by
    rw [← setIntegral_union disjoint_sdiff_right (measurableSet_Ioc.diff hU) hi.integrableOn
      hi.integrableOn, union_sdiff_cancel hUB]
  have e3 : ∫ x in U, dens f h a X x = 1 / (n ^ 2 * h) *
      ∑ j ∈ J, (n * (dlaw f).real (cell h a j) - dev (dlaw f) (cell h a j) X ^ 2) := by
    rw [integral_biUnion_finset _ (fun j _ => measurableSet_cell h a j)
      (fun i _ j _ hij => cell_disjoint hh hij) fun j _ => hi.integrableOn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => dens_cell hw hh hn X j
  have havg (x : ℝ) : avg f h a x = (dlaw f).real (cell h a (bin h a x)) / h := by
    rw [avg, mass, dlaw_real_weak hw (measurableSet_cell h a _)]
  have havF (x : ℝ) : avg f h a x ≤ F := by
    rw [havg, div_le_iff₀ hh]
    refine (mass_short hw hF (by nlinarith)).trans (le_of_eq (by ring))
  have iZ : IntegrableOn (Z.indicator fun _ => F) B :=
    ((integrableOn_const hZt).integrable_indicator hZ).integrableOn
  have iμ : IntegrableOn (fun _ : ℝ => μ / h) B := integrableOn_const measure_Ioc_lt_top.ne
  have e4 : ∫ x in B \ U, dens f h a X x ≤ (2 * R * (μ / h) + v * F) / (n * h) := by
    have k1 : ∫ x in B \ U, dens f h a X x ≤ ∫ x in B \ U, (μ / h + Z.indicator (fun _ => F) x) / (n * h) := by
      refine setIntegral_mono_on hi.integrableOn (((iμ.add iZ).mono_set sdiff_subset).div_const _)
        (measurableSet_Ioc.diff hU) fun x hx => ?_
      refine (sub_le_self _ (sq_nonneg _)).trans ?_
      gcongr
      have hx2 : bin h a x ∉ J := fun h1 => hx.2 (mem_biUnion h1 ((bin_eq_iff hh).mp rfl))
      rcases hB x hx.1 hx2 with h1 | h1
      · rw [indicator_of_mem h1]; have := havF x; have : 0 ≤ μ / h := by positivity
        linarith
      · rw [havg]
        have : 0 ≤ Z.indicator (fun _ => F) x := indicator_nonneg (fun _ _ => hF0) x
        have : (dlaw f).real (cell h a (bin h a x)) / h ≤ μ / h := by gcongr
        linarith
    refine k1.trans ?_
    rw [integral_div]
    gcongr
    have k2 : ∫ x in B \ U, (μ / h + Z.indicator (fun _ => F) x) ≤
        ∫ x in B, (μ / h + Z.indicator (fun _ => F) x) :=
      setIntegral_mono_set (iμ.add iZ) (.of_forall fun x =>
        add_nonneg (by positivity) (indicator_nonneg (fun _ _ => hF0) x)) sdiff_subset.eventuallySubset
    refine k2.trans ?_
    rw [integral_add iμ iZ, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [R.cast_nonneg (α := ℝ)])]
    refine add_le_add (le_of_eq (by rw [smul_eq_mul]; ring)) ?_
    calc _ ≤ ∫ x, Z.indicator (fun _ => F) x := setIntegral_le_integral
          ((integrableOn_const hZt).integrable_indicator hZ)
          (.of_forall fun x => indicator_nonneg (fun _ _ => hF0) x)
      _ = volume.real Z * F := by rw [integral_indicator hZ, setIntegral_const, smul_eq_mul]
      _ ≤ _ := by gcongr
  rw [e1, e2, e3]
  gcongr

end OracleCount.RegularSecond.LineFormula
