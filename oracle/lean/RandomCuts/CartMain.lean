import RandomCuts.CartSize

/-! # More random candidates make CART worse, however it is pruned

In the Brownian model with slope one, let CART cut every bin at the best of M fresh random candidates.
`cart_low`: with probability tending to one as M → ∞, the best pruning costs at least
10⁻⁷ (log log M)^(2/3) per unit of length. `cart_mean` is the bound for the mean. Greedy splitting
with known slope stays bounded (`random_cuts_constant`). The proof on paper is in
oracle/notes/why-cart-fails.md. -/

open MeasureTheory ProbabilityTheory Set Filter GrownNoise
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)

variable {M : ℕ} {w : ℝ → ℝ} {a c l L N : ℝ}

/-! ### All prunings -/

/-- x is the true cost of a pruning of the CART tree on (a,c): stop, or cut at the chosen candidate and
prune the two parts. -/
inductive Pruning (w : ℝ → ℝ) : Tree (Fin M → ℝ) → ℝ → ℝ → ℝ → Prop
  | stop (V : Tree (Fin M → ℝ)) (a c : ℝ) : Pruning w V a c (cost w a c)
  | cut {V : Tree (Fin M → ℝ)} {a c x y : ℝ} (h : ∃ i, Loud w a c (V []) i)
      (hx : Pruning w (below false V) a (place a c (V [] h.choose)) x)
      (hy : Pruning w (below true V) (place a c (V [] h.choose)) c y) : Pruning w V a c (x+y)

theorem pruned_succ (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c, pruned w (d+1) V a c ≤ pruned w d V a c := by
  induction d with
  | zero => intro V a c; exact min_le_left _ _
  | succ d ih =>
    intro V a c
    rw [pruned, pruned]
    refine min_le_min_left _ ?_
    rcases atBest_cases (Loud w a c (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩
    · rw [h, h]; exact add_le_add (ih _ _ _) (ih _ _ _)
    · rw [h, h]

theorem pruned_anti (V : Tree (Fin M → ℝ)) (a c : ℝ) : Antitone fun d => pruned w d V a c :=
  antitone_nat_of_succ_le fun d => pruned_succ d V a c

theorem pruned_nonneg (d : ℕ) {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) : 0 ≤ pruned w d V a c :=
  (div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le)).trans (inc_pruned d hV h)

theorem bestPruned_le_pruned {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) (d : ℕ) :
    bestPruned w V a c ≤ pruned w d V a c :=
  ciInf_le (f := fun d => pruned w d V a c) ⟨0, by rintro _ ⟨d, rfl⟩; exact pruned_nonneg d hV h⟩ d

theorem bestPruned_nonneg {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) : 0 ≤ bestPruned w V a c :=
  Real.iInf_nonneg fun d => pruned_nonneg d hV h

/-- `bestPruned` is below the cost of every pruning. -/
theorem bestPruned_le {V : Tree (Fin M → ℝ)} (hV : Inside V) (h : a < c) {x : ℝ} (hx : Pruning w V a c x) :
    bestPruned w V a c ≤ x := by
  obtain ⟨d, hd⟩ : ∃ d, pruned w d V a c ≤ x := by
    induction hx with
    | stop V a c => exact ⟨0, le_rfl⟩
    | @cut V a c x y hi _ _ ihx ihy =>
      have hp := place_mem h (hV [] hi.choose)
      obtain ⟨d, hd⟩ := ihx (hV.below _) hp.1
      obtain ⟨e, he⟩ := ihy (hV.below _) hp.2
      refine ⟨max d e + 1, (min_le_right _ _).trans ?_⟩
      rw [atBest, dite_eq_left hi]
      exact add_le_add ((pruned_anti _ _ _ (le_max_left d e)).trans hd) ((pruned_anti _ _ _ (le_max_right d e)).trans he)
  exact (bestPruned_le_pruned hV h d).trans hd

/-- Every `pruned w d V a c` is the cost of a pruning, so `bestPruned` is the infimum over all prunings. -/
theorem pruned_pruning (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c, Pruning w V a c (pruned w d V a c) := by
  induction d with
  | zero => intro V a c; exact .stop V a c
  | succ d ih =>
    intro V a c
    rw [pruned]
    rcases min_choice (cost w a c) (atBest (Loud w a c (V []))
      (fun i => pruned w d (below false V) a (place a c (V [] i)) +
        pruned w d (below true V) (place a c (V [] i)) c) (cost w a c)) with e | e <;> rw [e]
    · exact .stop V a c
    · by_cases h : ∃ i, Loud w a c (V []) i
      · rw [atBest, dite_eq_left h]; exact .cut h (ih _ _ _) (ih _ _ _)
      · rw [atBest, dite_eq_right h]; exact .stop V a c

theorem bestPruned_meas {Ω : Type} [MeasurableSpace Ω] {W : Ω → Path} {V : Ω → Tree (Fin M → ℝ)}
    {f g : Ω → ℝ} (hW : Measurable W) (hV : Measurable V) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun o => bestPruned (W o) (V o) (f o) (g o) :=
  Measurable.iInf fun d => pruned_meas d hW hV hf hg

/-! ### Most of the interval is good -/

theorem good_length (hL : 0 < L) (hl : 0 < l) (w : ℝ → ℝ) {B : ℕ → Prop} [DecidablePred B]
    (hB : ∀ j, BadBlock L N l j w → B j) :
    l - L * ∑ j ∈ Finset.range (⌊l/L⌋₊+1), (if B j then 1 else 0) ≤
      len {x | 0 ≤ x ∧ x ≤ l ∧ ¬BadBlock L N l ⌊x/L⌋₊ w} 0 l := by
  set Z := {x | 0 ≤ x ∧ x ≤ l ∧ ¬BadBlock L N l ⌊x/L⌋₊ w}
  let J := (Finset.range (⌊l/L⌋₊+1)).filter B
  have hsub : Ioc 0 l ⊆ (Z ∩ Ioc 0 l) ∪ ⋃ j ∈ J, Icc ((j:ℝ)*L) (j*L+L) := by
    intro x hx
    by_cases hb : BadBlock L N l ⌊x/L⌋₊ w
    · refine .inr ?_
      simp only [mem_iUnion]
      have h1 := Nat.floor_le (div_nonneg hx.1.le hL.le)
      have h2 := Nat.lt_floor_add_one (x/L)
      rw [le_div_iff₀ hL] at h1
      rw [div_lt_iff₀ hL] at h2
      refine ⟨⌊x/L⌋₊, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hB _ hb⟩, h1, by linarith⟩
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by have := hx.2; gcongr))
    · exact .inl ⟨⟨hx.1.le, hx.2, hb⟩, hx⟩
  have fin : volume (⋃ j ∈ J, Icc ((j:ℝ)*L) (j*L+L)) ≠ ∞ :=
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ => by simp)).ne
  have fin' : volume (Z ∩ Ioc 0 l) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt (by simp)).ne
  have h1 := (measureReal_mono hsub ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨fin'.lt_top, fin.lt_top⟩)).ne).trans (measureReal_union_le _ _)
  have h2 : volume.real (⋃ j ∈ J, Icc ((j:ℝ)*L) (j*L+L)) ≤ J.card*L := by
    refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
    have e (j : ℕ) : volume.real (Icc ((j:ℝ)*L) (j*L+L)) = L := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    simp [e]
  have h3 : L * ∑ j ∈ Finset.range (⌊l/L⌋₊+1), (if B j then (1:ℝ) else 0) = J.card*L := by
    rw [Finset.sum_boole]; ring
  rw [Real.volume_real_Ioc_of_le hl.le] at h1
  rw [h3, len]; linarith

/-- For cells of length 1/N: the best pruning to depth d is cheap only with small probability. -/
theorem depth_low {ε δ : ℝ} (hε : 0 < ε) (hB : Big N L) (hM : 2 ≤ M) (hl : L < l) (hδ : 0 ≤ δ)
    (hgap : gapBound M L N ≤ δ)
    (hbad : ∀ j, wiener.real {W : Path | BadBlock L N l j W} ≤ ε) (d : ℕ) :
    (wiener.prod (cutLaw M)) {p : Path × Tree (Fin M → ℝ) | pruned p.1 d p.2 0 l < L^2/240000*l} ≤
      ENNReal.ofReal (8*ε + 160004*δ) := by
  classical
  have hL := hB.L0
  have hl0 : 0 < l := hL.trans hl
  let B (j : ℕ) : Set Path := toMeasurable wiener {W : Path | BadBlock L N l j W}
  have mB (j : ℕ) : MeasurableSet (B j) := measurableSet_toMeasurable _ _
  let g (W : Path) : ℝ≥0∞ := ENNReal.ofReal L * ∑ j ∈ Finset.range (⌊l/L⌋₊+1), (B j).indicator 1 W
  have mg : Measurable g := measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_one.indicator (mB j))
  have ig : ∫⁻ W, g W ∂wiener ≤ ENNReal.ofReal (2*l*ε) := by
    simp only [g]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => measurable_one.indicator (mB j)),
      lintegral_finsetSum _ fun j _ => measurable_one.indicator (mB j)]
    have h1 (j : ℕ) : ∫⁻ W, (B j).indicator 1 W ∂wiener ≤ ENNReal.ofReal ε := by
      rw [lintegral_indicator_one (mB j), measure_toMeasurable, ← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hbad j)
    refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => h1 j) _).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hL.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Nat.floor_le (div_nonneg hl0.le hL.le)
    rw [le_div_iff₀ hL] at this
    push_cast
    nlinarith [mul_nonneg hε.le hL.le]
  let P := wiener.prod (cutLaw M)
  let E₁ : Set (Path × Tree (Fin M → ℝ)) := {p | ENNReal.ofReal (l/4) ≤ g p.1}
  let E₂ : Set (Path × Tree (Fin M → ℝ)) := {p | ENNReal.ofReal (l/4) ≤ ENNReal.ofReal (lost L N p.1 d p.2 0 l)}
  have q0 : ENNReal.ofReal (l/4) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have p1 : P E₁ ≤ ENNReal.ofReal (8*ε) := by
    refine (meas_ge_le_lintegral_div (mg.comp measurable_fst).aemeasurable q0 ENNReal.ofReal_ne_top).trans ?_
    have e : ∫⁻ p, (g ∘ Prod.fst) p ∂P = ∫⁻ W, g W ∂wiener := measurePreserving_fst.lintegral_comp mg
    rw [e]
    refine (ENNReal.div_le_div_right ig _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1; field_simp; norm_num
  have ml : Measurable fun p : Path × Tree (Fin M → ℝ) => ENNReal.ofReal (lost L N p.1 d p.2 0 l) :=
    (lost_meas d measurable_fst measurable_snd measurable_const measurable_const).ennreal_ofReal
  have p2 : P E₂ ≤ ENNReal.ofReal (160004*δ) := by
    refine (meas_ge_le_lintegral_div ml.aemeasurable q0 ENNReal.ofReal_ne_top).trans ?_
    have e : ∫⁻ p, ENNReal.ofReal (lost L N p.1 d p.2 0 l) ∂P ≤ ENNReal.ofReal (l*(δ*40001)) := by
      rw [lintegral_prod _ ml.aemeasurable]
      refine (lintegral_mono fun W => lost_mean hB.N0 hL hM W d le_rfl hl0).trans ?_
      rw [lintegral_const, measure_univ, mul_one, sub_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := branch_nonneg hL hl0.le
      have h2 : branch L l ≤ 40001 := by
        have : 0 ≤ 4000000*L/(l+100*L) := by positivity
        unfold branch; linarith
      gcongr
    refine (ENNReal.div_le_div_right e _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1; field_simp; ring
  have hsub : {p : Path × Tree (Fin M → ℝ) | pruned p.1 d p.2 0 l < L^2/240000*l} ≤ᵐ[P] (E₁ ∪ E₂ : Set _) := by
    have good : ∀ᵐ p : Path × Tree (Fin M → ℝ) ∂P, Inside p.2 := Measure.quasiMeasurePreserving_snd.ae inside_ae
    filter_upwards [good] with p hp hlow
    by_contra hn
    have hn' : ¬(ENNReal.ofReal (l/4) ≤ g p.1) ∧ ¬(ENNReal.ofReal (l/4) ≤ ENNReal.ofReal (lost L N p.1 d p.2 0 l)) := not_or.mp hn
    obtain ⟨n1, n2⟩ := hn'
    have n2 : lost L N p.1 d p.2 0 l < l/4 := by
      have := not_le.mp n2
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp this
    have n1 : L * ∑ j ∈ Finset.range (⌊l/L⌋₊+1), (if p.1 ∈ B j then (1:ℝ) else 0) < l/4 := by
      have h0 := not_le.mp n1
      have e : g p.1 = ENNReal.ofReal (L * ∑ j ∈ Finset.range (⌊l/L⌋₊+1), (if p.1 ∈ B j then (1:ℝ) else 0)) := by
        rw [ENNReal.ofReal_mul hL.le, ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs <;> norm_num]
        simp only [g]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : p.1 ∈ B j <;> simp [h]
      rw [e] at h0
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h0
    have h1 := good_length (N := N) hL hl0 p.1 (B := fun j => p.1 ∈ B j) fun j hj => subset_toMeasurable _ _ hj
    have h2 := cart_cost hB (places_good hL (N := N) (l := l) (w := p.1)) d hp le_rfl le_rfl (by linarith)
    have h3 : 0 ≤ inc p.1 0 l := div_nonneg (sq_nonneg _) (by linarith)
    have h4 : L^2/120000*(l/2) ≤ L^2/120000*(len {x | 0 ≤ x ∧ x ≤ l ∧ ¬BadBlock L N l ⌊x/L⌋₊ p.1} 0 l -
        lost L N p.1 d p.2 0 l) := by gcongr; linarith
    have h5 : pruned p.1 d p.2 0 l < L^2/240000*l := hlow
    linarith
  calc _ ≤ P (E₁ ∪ E₂) := measure_mono_ae hsub
    _ ≤ P E₁ + P E₂ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (8*ε) + ENNReal.ofReal (160004*δ) := add_le_add p1 p2
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- **More candidates make CART worse, for every pruning.** Let every bin get M independent uniform
candidate cuts, and cut it at the one with the largest gain in the data. For all large M and all
l ≥ (log log M)^(1/3) the best pruning on [0,l] costs at least 10⁻⁷ (log log M)^(2/3) l, with
probability at least 1-ε. -/
theorem cart_low {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ l : ℝ, Real.log (Real.log M)^(1/3:ℝ) ≤ l →
    (wiener.prod (cutLaw M)).real {p | bestPruned p.1 p.2 0 l < 1/10^7 * Real.log (Real.log M)^(2/3:ℝ) * l} ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := block_prob (show 0 < ε/16 by positivity)
  obtain ⟨M₀, h⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and ((root_top.eventually big_short).and
    ((root_top.eventually_ge_atTop N₀).and ((gap_small (show 0 < ε/320008 by positivity)).and short_size))))
  refine ⟨M₀, fun M hM l hl => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h M hM
  set L := short √M
  set X := Real.log (Real.log M)^(2/3:ℝ)
  have hX : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  have hl0 : 0 < l := h2.L0.trans (h7.trans_le hl)
  have depth (d : ℕ) := depth_low (M := M) (show 0 < ε/16 by positivity) h2 h1 (h7.trans_le hl)
    (show 0 ≤ ε/320008 by positivity) h4 (hN₀ _ _ h3 h2 l) d
  have hsub : {p : Path × Tree (Fin M → ℝ) | bestPruned p.1 p.2 0 l < 1/10^7*X*l} ⊆
      ⋃ d, {p | pruned p.1 d p.2 0 l < L^2/240000*l} := by
    intro p hp
    have hp' : (⨅ d, pruned p.1 d p.2 0 l) < 1/10^7*X*l := hp
    obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt hp'
    have hc : 1/10^7*X ≤ L^2/240000 := by linarith
    exact mem_iUnion.mpr ⟨d, lt_of_lt_of_le hd (mul_le_mul_of_nonneg_right hc hl0.le)⟩
  have hmono : Monotone fun d => {p : Path × Tree (Fin M → ℝ) | pruned p.1 d p.2 0 l < L^2/240000*l} :=
    fun d e hde p hp => (pruned_anti p.2 0 l hde).trans_lt hp
  have hall : (wiener.prod (cutLaw M)) {p | bestPruned p.1 p.2 0 l < 1/10^7*X*l} ≤ ENNReal.ofReal ε := by
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun d => (depth d).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  exact ENNReal.toReal_le_of_le_ofReal hε.le hall

/-- The mean cost of the best pruning on [0,l]. -/
def meanPruned (M : ℕ) (l : ℝ) : ℝ := ∫ p : Path × Tree (Fin M → ℝ), bestPruned p.1 p.2 0 l ∂wiener.prod (cutLaw M)

theorem bestPruned_int (hl : 0 < l) :
    Integrable (fun p : Path × Tree (Fin M → ℝ) => bestPruned p.1 p.2 0 l) (wiener.prod (cutLaw M)) := by
  have good : ∀ᵐ p : Path × Tree (Fin M → ℝ) ∂wiener.prod (cutLaw M), Inside p.2 :=
    Measure.quasiMeasurePreserving_snd.ae inside_ae
  have i1 : Integrable (fun W : Path => cost W 0 l) wiener := (integrable_const _).add (inc_sq le_rfl hl).1
  refine (i1.comp_fst (cutLaw M)).mono' (bestPruned_meas measurable_fst measurable_snd measurable_const
    measurable_const).aestronglyMeasurable (good.mono fun p hp => ?_)
  rw [Real.norm_of_nonneg (bestPruned_nonneg hp hl)]
  exact bestPruned_le_pruned hp hl 0

/-- **The mean cost per unit of length grows at least like (log log M)^(2/3).** -/
theorem cart_mean : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ l : ℝ, Real.log (Real.log M)^(1/3:ℝ) ≤ l →
    1/10^8 * Real.log (Real.log M)^(2/3:ℝ) * l ≤ meanPruned M l := by
  obtain ⟨M₀, h⟩ := cart_low (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨M₁, h'⟩ := eventually_atTop.mp short_size
  refine ⟨max M₀ M₁, fun M hM l hl => ?_⟩
  have h2 := (h' M ((le_max_right _ _).trans hM)).1
  set X := Real.log (Real.log M)^(2/3:ℝ)
  have hX : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  have hl0 : 0 < l := (Real.rpow_pos_of_pos (by linarith) _).trans_le hl
  set P := wiener.prod (cutLaw M)
  set K := 1/10^7*X*l with hK
  have hK0 : 0 < K := by positivity
  have mb : Measurable fun p : Path × Tree (Fin M → ℝ) => bestPruned p.1 p.2 0 l :=
    bestPruned_meas measurable_fst measurable_snd measurable_const measurable_const
  have good : ∀ᵐ p : Path × Tree (Fin M → ℝ) ∂P, Inside p.2 := Measure.quasiMeasurePreserving_snd.ae inside_ae
  have h3 := mul_meas_ge_le_integral_of_nonneg (good.mono fun p hp => bestPruned_nonneg hp hl0) (bestPruned_int hl0) K
  have h4 := probReal_compl_eq_one_sub (μ := P) (measurableSet_lt mb (measurable_const (a := K)))
  have h5 : P.real {p | bestPruned p.1 p.2 0 l < K} ≤ 1/2 := h M ((le_max_left _ _).trans hM) l hl
  have e : {p : Path × Tree (Fin M → ℝ) | bestPruned p.1 p.2 0 l < K}ᶜ = {p | K ≤ bestPruned p.1 p.2 0 l} := by
    ext p; simp
  rw [e] at h4
  have h6 : (1:ℝ)/2 ≤ P.real {p | K ≤ bestPruned p.1 p.2 0 l} := by rw [h4]; linarith
  have h7 : K*(1/2) ≤ meanPruned M l := (mul_le_mul_of_nonneg_left h6 hK0.le).trans h3
  have : 0 < X*l := by positivity
  linarith

/-- Greedy splitting with known slope stays bounded on long intervals, for each M, while the best
pruning of CART passes every bound as M grows. -/
theorem cart_unbounded (K : ℝ) : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ᶠ l in atTop, K ≤ meanPruned M l / l := by
  obtain ⟨M₀, h⟩ := cart_mean
  have t : Tendsto (fun M : ℕ => 1/10^8 * Real.log (Real.log M)^(2/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num)
  obtain ⟨M₁, h'⟩ := eventually_atTop.mp (t.eventually_ge_atTop K)
  refine ⟨max M₀ M₁, fun M hM => ?_⟩
  filter_upwards [eventually_ge_atTop (Real.log (Real.log M)^(1/3:ℝ)), eventually_gt_atTop 0] with l h1 h2
  exact (h' M ((le_max_right _ _).trans hM)).trans ((le_div_iff₀ h2).mpr (h M ((le_max_left _ _).trans hM) l h1))

end OracleCount.RandomCuts
