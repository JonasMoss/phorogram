module

public import RegularSecond.Formula.Upper
public import RegularSecond.Maxima.LowerRate

/-! # Section 5, lower bound: every set of many numbers of bins near m₀ has one that gains

One residue class modulo T contains at least the share 1/T of the set, and its members have
distances at least T. So the shape of the set does not matter. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula
open Noise

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem exists_spaced (S : Finset ℕ) {T : ℕ} (hT : 0 < T) : ∃ S' ⊆ S, S.card ≤ T * S'.card ∧
    ∀ m ∈ S', ∀ m' ∈ S', m ≠ m' → (T:ℝ) ≤ |(m:ℝ) - m'| := by
  classical
  obtain ⟨r, -, hr⟩ : ∃ r ∈ Finset.range T, S.card ≤ T * (S.filter fun m => m % T = r).card := by
    by_contra h
    push Not at h
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun m => m % T) (s := S) (t := Finset.range T)
      fun m _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hT))
    have h2 : ∑ r ∈ Finset.range T, T * (S.filter fun m => m % T = r).card <
        ∑ r ∈ Finset.range T, S.card :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hT⟩ h
    rw [← Finset.mul_sum, ← h1] at h2
    simp at h2
  refine ⟨S.filter fun m => m % T = r, Finset.filter_subset _ _, hr, fun m hm m' hm' hne => ?_⟩
  have h1 := (Finset.mem_filter.mp hm).2
  have h2 := (Finset.mem_filter.mp hm').2
  have h3 : (T:ℤ) ∣ (m:ℤ) - m' := (Nat.modEq_iff_dvd.mp (h2.trans h1.symm : m' ≡ m [MOD T]))
  have h4 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne)))
    ((dvd_abs _ _).mpr h3)
  exact_mod_cast h4

/-- The Gaussian maximum over a set S in the window with at least $m_0^d$ elements. -/
theorem unit_gauss_lower_rate (hf : UnitH1 f f') {ε d : ℝ} (hε : 0 < ε) (hd0 : 0 < d) : ∃ T : ℕ, 2 ≤ T ∧
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → n ≤ M → (∀ m ∈ menuF n, m ∣ M) → ∀ S ⊆ win f' T n,
    bestCount f' n ^ d ≤ S.card →
    (normalLaw (Fin M)).real {w | ∀ m ∈ S, -cen (win f' T n) (gNoise f n M w) m <
      (lev (bestCount f' n) S.card - ε) * unitScale f f' n} ≤ (n:ℝ)^(-α) := by
  set x := min (1 / 2) (ε / 8)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := min_le_left _ _
  have hx2 : x ≤ ε / 8 := min_le_right _ _
  obtain ⟨δ, hδ, N₀, hmax⟩ := maximaLowerRate x ⟨hx0, by linarith⟩
  obtain ⟨T, hT, hcov⟩ := cen_cov hf (show 0 < δ / 3 by positivity)
  obtain ⟨q, hq, hop⟩ := cenL_op hf
  let k := x^2 / 720
  have hk : 0 < k := by unfold k; positivity
  have hp := best_rate hf (mul_pos hd0 hk)
  have ha := absorb_rate (show d*k/8 < d*k/4 from by nlinarith) (8 * (T:ℝ)^k)
  refine ⟨T,hT,d*k/8,by positivity,?_⟩
  have hT0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hpow := (tendsto_rpow_atTop hd0).comp (best_tendsto hf)
  filter_upwards [hp, ha, hcov, hop T hT, win_facts hf hT,
    scale_facts hf (max (max (2 * T) 6) (log T / (3 / 4 * x ^ 2))),
    op_small hf (q := q) hδ, hpow.eventually_ge_atTop (T * max 1 N₀)]
    with n hp ha h1 h2 ⟨_, h3⟩ ⟨hn, hb1, hbT, hlb, hγ, hV⟩ h5 h6 M hM hnM hd S hS hSc
  have hbT' := (le_max_left _ _).trans ((le_max_left _ _).trans hbT)
  have hlb' := (le_max_right _ _).trans ((le_max_left _ _).trans hlb)
  have hlT := (le_max_right _ _).trans hlb
  have hcW : (S.card : ℝ) ≤ 3 * bestCount f' n :=
    (by exact_mod_cast Finset.card_le_card hS : (S.card:ℝ) ≤ (win f' T n).card).trans
      (win_card hT hbT').2
  simp only [Function.comp] at h6
  set b := bestCount f' n
  set γ := unitScale f f' n
  set V := vol f f' n
  have hb0 : 0 < b := by linarith
  have hlb0 : 0 < log b := by linarith
  obtain ⟨S', hS', hc, hdist⟩ := exists_spaced S (show 0 < T by omega)
  have hc' : (S.card:ℝ) ≤ T * S'.card := by exact_mod_cast hc
  have hN : max 1 N₀ ≤ S'.card := by
    have := (h6.trans hSc).trans hc'
    exact le_of_mul_le_mul_left this hT0
  have hN1 := (le_max_left _ _).trans hN
  have hSpos : (0:ℝ) < S.card := (by positivity : 0 < b ^ d).trans_le hSc
  have hNb : (S'.card:ℝ) ≤ 3 * b :=
    (by exact_mod_cast Finset.card_le_card hS' : (S'.card:ℝ) ≤ S.card).trans hcW
  have hσ : 0 < √(V / 3) := sqrt_pos.mpr (by positivity)
  have hσ2 : √(V / 3) ^ 2 = V / 3 := sq_sqrt (by positivity)
  have hSW {m} (hm : m ∈ S') : m ∈ win f' T n := hS (hS' hm)
  set t := (√(V / 3))⁻¹
  have ht : 0 < t := inv_pos.mpr hσ
  have ht2 : t * t = 3 / V := by
    simp only [t]; rw [← mul_inv, ← pow_two, hσ2, inv_div]
  have key := hmax (Fin M) {m // m ∈ S'} (fun i => t • -cenL f' f T n M i) (fun _ => t • 0)
    (t * (q / n)) (by rw [Fintype.card_coe]; exact (le_max_right _ _).trans hN)
    (fun i => by rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_neg,
      (h2 M hM hd i (hSW i.2)).1])
    (fun i => by
      have := Maxima.opBound_smul (opBound_neg (h2 M hM hd i (hSW i.2)).2) t
      rwa [abs_of_pos ht] at this)
    (by
      rw [Fintype.card_coe]
      calc _ ≤ t * (q / n * gLevel (3 * b)) := by
            rw [mul_assoc]
            have : gLevel (S'.card : ℝ) ≤ gLevel (3 * b) := sqrt_le_sqrt (by gcongr)
            gcongr
        _ ≤ t * (δ * √(V / 3)) := by gcongr
        _ = δ := by simp only [t]; field_simp)
    (fun i => by
      rw [gVar, Maxima.gCov_smul, ht2]
      change |3 / V * gVar (-cenL f' f T n M i) 0 - 1| ≤ δ
      rw [gVar_neg]
      have := (h1 M hM hnM hd i (hSW i.2)).1
      rw [show 3 / V * gVar (cenL f' f T n M i) 0 - 1 =
        3 / V * (gVar (cenL f' f T n M i) 0 - V / 3) by field_simp, abs_mul,
        abs_of_pos (by positivity)]
      calc _ ≤ 3 / V * (δ / 3 * V) := by gcongr
        _ = δ := by field_simp)
    (fun i j hij => by
      rw [Maxima.gCov_smul, ht2]
      have hne : (i:ℕ) ≠ j := fun h => hij (Subtype.ext h)
      have := (h1 M hM hnM hd i (hSW i.2)).2 j (hSW j.2) (hdist i i.2 j j.2 hne)
      have e : gCov (-cenL f' f T n M i) 0 (-cenL f' f T n M j) 0 =
          gCov (cenL f' f T n M i) 0 (cenL f' f T n M j) 0 := by
        simpa using Maxima.gCov_smul (-1) (-1) (cenL f' f T n M i) (cenL f' f T n M j) 0 0
      rw [e]
      calc _ ≤ 3 / V * (δ / 3 * V) := by gcongr; exact (le_abs_self _).trans this
        _ = δ := by field_simp)
  have hk' : 8 * (S'.card:ℝ)^(-k) ≤ (n:ℝ)^(-(d*k/8)) := by
    have hs : b^d / T ≤ S'.card := (div_le_iff₀ hT0).mpr (by rw [mul_comm];exact hSc.trans hc')
    calc _ ≤ 8 * (b^d / T)^(-k) := by
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hs
            (neg_nonpos.mpr hk.le)) (by norm_num)
      _ = (8 * (T:ℝ)^k) * b^(-(d*k)) := by
          rw [div_rpow (by positivity) (by positivity),← rpow_mul hb0.le, mul_neg,
            rpow_neg hT0.le,div_inv_eq_mul]
          ring
      _ ≤ (8 * (T:ℝ)^k) * (n:ℝ)^(-(d*k/4)) := by gcongr
      _ ≤ _ := ha.trans (by linarith [show 0 ≤ (n:ℝ)^(-(d*k/8)) by positivity])
  rw [Fintype.card_coe] at key
  refine le_trans (measureReal_mono fun w hw => ?_) (key.trans hk')
  rw [mem_ofPred_eq] at hw ⊢
  intro i
  have h7 := hw i (hS' i.2)
  rw [cen_gNoise (fun k hk => (h3 k hk).2.2.1) (hSW i.2)] at h7
  rw [Maxima.gForm_smul, gForm_neg, inv_mul_lt_iff₀ hσ,
    show √(V / 3) * ((1 - x) * gLevel S'.card) = (1 - x) * (√(V / 3) * gLevel S'.card) by ring,
    lev_scale hn hb1 hN1, ← mul_assoc]
  refine h7.trans_le ?_
  gcongr
  have k1 : lev b S.card ≤ lev b S'.card + x := by
    refine lev_add hlb0 hx0.le (log_nonneg hN1) ?_
    have := log_le_log hSpos hc'
    rw [log_mul hT0.ne' (by linarith)] at this
    rw [div_le_iff₀ (by positivity)] at hlT
    linarith
  have k2 : lev b S'.card ≤ 2 := by
    refine lev_le hlb0 (by norm_num) ?_
    have : log (S'.card:ℝ) ≤ log 3 + log b := by
      rw [← log_mul (by norm_num) hb0.ne']; exact log_le_log (by linarith) hNb
    have h3 : log 3 ≤ 2 := by
      have := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
    linarith
  nlinarith

theorem gauss_lower (hf : UnitH1 f f') {ε d : ℝ} (hε : 0 < ε) (hd0 : 0 < d) : ∃ T : ℕ, 2 ≤ T ∧
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → n ≤ M → (∀ m ∈ menuF n, m ∣ M) → ∀ S ⊆ win f' T n,
    bestCount f' n ^ d ≤ S.card →
    (normalLaw (Fin M)).real {w | ∀ m ∈ S, -cen (win f' T n) (gNoise f n M w) m <
      (lev (bestCount f' n) S.card - ε) * unitScale f f' n} ≤ ε := by
  obtain ⟨T,hT,α,hα,h⟩ := unit_gauss_lower_rate hf hε hd0
  have h0 := (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨T,hT,?_⟩
  filter_upwards [h,h0.eventually_le_const hε] with n hn hs M hM hnM hd S hS hSc
  exact (hn M hM hnM hd S hS hSc).trans hs

/-- **Lower bound.** -/
theorem unit_noise_lower_rate (hf : UnitH1 f f') {ε d : ℝ} (hε : 0 < ε) (hd0 : 0 < d) : ∃ T : ℕ, 2 ≤ T ∧ ∃ c > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ S ⊆ win f' T n, bestCount f' n ^ d ≤ S.card →
    sampleLaw f n {X | ∀ m ∈ S, -noise f m X < (lev (bestCount f' n) S.card - ε) *
      unitScale f f' n} ≤ ENNReal.ofReal ((n:ℝ)^(-c)) := by
  obtain ⟨T, hT, a, ha, hG⟩ := unit_gauss_lower_rate hf (show 0 < ε / 4 by positivity) hd0
  obtain ⟨C, hC, M, htr⟩ := cen_transfer hf
  obtain ⟨b,hb,havg⟩ := average_rate hf (show 0 < ε / 4 by positivity) hT
  obtain ⟨c,hc,hcombine⟩ := combine_rates ha hb C
  refine ⟨T,hT,c,hc,?_⟩
  filter_upwards [hG, htr, win_facts hf hT, log_le_scale hf 5 (show 0 < ε / 8 by positivity),
    havg,hcombine] with n h1 ⟨hM, hnM, hd, h2⟩ ⟨_, h3⟩ h4 h5 h6 S hS hSc
  set γ := unitScale f f' n
  set l := lev (bestCount f' n) S.card
  let P (c : ℝ) : Set (ℕ → ℝ) := {z | ∀ m ∈ S, -z m < c * γ}
  have hPm (c : ℝ) : MeasurableSet (P c) := by
    have : P c = ⋂ m ∈ S, {z | -z m < c * γ} := by ext; simp [P]
    rw [this]
    exact Finset.measurableSet_biInter _ fun m _ =>
      measurableSet_lt (measurable_pi_apply m).neg measurable_const
  have h7 := h2 (win f' T n) (fun m hm => (h3 m hm).2.2.1) (P (l - ε / 2)) (P (l - ε / 4)) (hPm _)
    (hPm _) fun x y hxy h m hm => by linarith [(abs_le.mp (hxy m (hS hm))).2, h m hm]
  have h8 : normalLaw (Fin (M n)) {w | cen (win f' T n) (gNoise f n (M n) w) ∈ P (l - ε / 4)} ≤
      ENNReal.ofReal ((n:ℝ)^(-a)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (h1 (M n) hM hnM hd S hS hSc)
  calc _ ≤ sampleLaw f n ({X | cen (win f' T n) (fun m => noise f m X) ∈ P (l - ε / 2)} ∪
        {X | ε / 4 * γ < |(∑ m ∈ win f' T n, noise f m X) / (win f' T n).card|}) := by
        refine measure_mono fun X hX => ?_
        by_contra hc
        simp only [mem_union, not_or] at hc
        obtain ⟨c1, c2⟩ := hc
        rw [mem_ofPred_eq, not_lt] at c2
        refine c1 fun m hm => ?_
        have h := hX m hm
        have c3 := (abs_le.mp c2).2
        have hγ : 0 ≤ γ := by
          have : (0:ℝ) ≤ log n ^ 5 / n := by
            have := log_natCast_nonneg n; positivity
          nlinarith
        rw [cen]; nlinarith
    _ ≤ (ENNReal.ofReal (C / n) + ENNReal.ofReal ((n:ℝ)^(-a))) + ENNReal.ofReal ((n:ℝ)^(-b)) :=
        (measure_union_le _ _).trans (add_le_add (h7.trans (by gcongr)) h5)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal h6

theorem noise_lower (hf : UnitH1 f f') {ε d : ℝ} (hε : 0 < ε) (hd0 : 0 < d) : ∃ T : ℕ, 2 ≤ T ∧
    ∀ᶠ n : ℕ in atTop, ∀ S ⊆ win f' T n, bestCount f' n ^ d ≤ S.card →
    sampleLaw f n {X | ∀ m ∈ S, -noise f m X < (lev (bestCount f' n) S.card - ε) *
      unitScale f f' n} ≤ ENNReal.ofReal ε := by
  obtain ⟨T,hT,α,hα,h⟩ := unit_noise_lower_rate hf hε hd0
  have h0 := (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨T,hT,?_⟩
  filter_upwards [h,h0.eventually_le_const hε] with n hn hs S hS hSc
  exact (hn S hS hSc).trans (ENNReal.ofReal_le_ofReal hs)

end OracleCount.RegularSecond.Formula
