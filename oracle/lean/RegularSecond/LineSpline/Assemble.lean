module

public import RegularSecond.LineSpline.Locate
public import RegularSecond.LineSpline.Exception

/-! # On a good sample the criterion finds the hindsight choice

The least loss is attained at one m₁ near m₀, outside the exceptional grids. Any minimizer of the
criterion has a loss within $o(\gamma_n)$ of the least, so it is not exceptional either, so its loss is
within the gap of the least, so it is m₁. Only lower bounds for the loss are needed. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (five_sixths drift_small)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v : ℝ → ℝ} {C c τ η : ℝ} {m n : ℕ}

/-- m is best among the integers ≥ 1 and k has at most θ more loss. -/
def Tie (f : ℝ → ℝ) (θ : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop := ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ m ≠ k ∧
  (∀ j, 0 < j → lossAt f m X ≤ lossAt f j X) ∧ lossAt f k X ≤ lossAt f m X + θ

/-- What is used about the loss. -/
structure Good (f v : ℝ → ℝ) (C c : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop where
  low : ∃ m : ℕ, 0 < m ∧ lossAt f m X ≤ floorRisk (pr v) n - 99 / 100 * lineScale f v n
  all : LowA f X
  near : LowB f v X
  bad : ∀ m ∈ bad v C c n, riskAt f n m - 96 / 100 * lineScale f v n ≤ lossAt f m X

/-- The criterion is the loss, an error and a term without m. -/
def Splits (U : Set ℝ) (f v : ℝ → ℝ) (c τ : ℝ) {n : ℕ} (X : Fin n → ℝ) (crit : ℕ → ℝ) : Prop :=
  ∃ (g d : ℝ → ℝ) (r : ℕ → ℝ) (com : ℝ), Fine U f v c τ n g d r ∧
    ∀ m ∈ menu n, crit m = lossAt f m X + exc f v d c (fun x => g x - f x) r n m + com

theorem sq_pos (D : Dens U f v C) : 0 < ∫ x, f x ^ 2 := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) D.h1.sq.integrable_sq).mp h0.symm
  have h2 : f =ᵐ[volume] 0 := h1.mono fun x hx => pow_eq_zero_iff two_ne_zero |>.mp hx
  have h3 := D.mass
  rw [integral_congr_ae h2] at h3
  simp at h3

theorem line_small (D : Dens U f v C) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (√(bestCount (pr v) n) / n) ≤ ε * lineScale f v n := by
  have hq : 0 < ∫ x, f x ^ 2 := sq_pos D
  filter_upwards [(tendsto_log_atTop.comp (tendsto_bestCount D.energy_pos)).eventually_ge_atTop
    ((C / (ε * √(∫ x, f x ^ 2))) ^ 2), eventually_ge_atTop 1] with n h1 h2
  simp only [Function.comp] at h1
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  have hM := bestCount_pos D.energy_pos h2
  rw [lineScale, ← pr_count]
  set M := bestCount (pr v) n
  have hs : 0 < √(∫ x, f x ^ 2) := sqrt_pos.mpr hq
  have h3 := le_sqrt_of_sq_le h1
  rw [div_le_iff₀ (by positivity)] at h3
  rw [sqrt_mul hM.le]
  calc _ ≤ √(log M) * (ε * √(∫ x, f x ^ 2)) * (√M / n) := by gcongr
    _ = _ := by ring

theorem line_pos (D : Dens U f v C) : ∀ᶠ n : ℕ in atTop, 0 < lineScale f v n := by
  filter_upwards [line_small D 1 one_pos, eventually_ge_atTop 1] with n h1 h2
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  have hM := bestCount_pos D.energy_pos h2
  have : 0 < √(bestCount (pr v) n) / n := by positivity
  linarith

/-- **The conclusion for one sample.** -/
theorem good_enough (D : Dens U f v C) (hc : 0 < c) (hτ : τ ∈ Icc (0:ℝ) 1)
    (hL : ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      CloseTo (pr v) n m → τ * spread f (1 / m) ≤ η / √(log n)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (crit : ℕ → ℝ), Good f v C c X → Splits U f v c τ X crit →
      ¬ Tie f (η * Gap.gapScale (pr v) n) X → ∃ m ∈ menu n, 0 < m ∧
      (∀ k ∈ menu n, k ≠ m → crit m < crit k) ∧
      ∀ k, 0 < k → k ≠ m → lossAt f m X < lossAt f k X := by
  have hA := D.energy_pos
  set Cr := bc v C + (∫ x, f x ^ 2) + 1 with hCrd
  have hR0 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hCr : 0 < Cr := by have := bc_nonneg (v := v) (C := C); positivity
  obtain ⟨B, hB, hE⟩ := near_error hA hCr
  obtain ⟨K, hK, hnear⟩ := exc_near D hc hτ
  set a := (√((slopeEnergy (pr v) / 6) ^ (1/3 : ℝ)))⁻¹ with had
  have ha : 0 < a := by positivity
  filter_upwards [far_big D, hE, hnear, menu_error hA hCr (show (0:ℝ) < 1 / 240 by norm_num),
    exc_menu D hc hτ (show (0:ℝ) < 1 / 120 by norm_num), exc_off D hc hτ (thr C c) hL hη,
    loc_low hA hK, drift_small hA K, near_menu hA, Noise.menu_facts, line_pos D,
    line_small D (B + K * a + 1) (show (0:ℝ) < 1 / 200 by norm_num),
    window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop 1,
    (tendsto_bestCount_rpow hA (by norm_num : (0:ℝ) < 1 / 25)).eventually_ge_atTop (B + K * a),
    menu_ge (by norm_num : (1 / 4 : ℝ) < 1 / 3) 1]
    with n hfar hE hnear hme hexm hoff hloc hdr hcl hmf hγ hsc hwn h1 hM1 hM2 hmg X crit G HS hT
  obtain ⟨g, d, r, com, F, hcrit⟩ := HS
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have hgs : 0 ≤ Gap.gapScale (pr v) n := by unfold Gap.gapScale; positivity
  set M := bestCount (pr v) n
  have hM : 0 < M := by linarith
  set γ := lineScale f v n
  set s := √M / n with hs
  have hs0 : 0 ≤ s := by positivity
  have hrp : 0 ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have h56 : K * (n:ℝ) ^ (-(5 / 6) : ℝ) = K * a * s := by rw [five_sixths hA h1]; ring
  have hKa : 0 ≤ K * a := by positivity
  set L : ℕ → ℝ := fun m => lossAt f m X
  set S : ℕ → ℝ := fun m => smoothRisk (pr v) n m
  set E : ℕ → ℝ := fun m => exc f v d c (fun x => g x - f x) r n m
  have pos (m : ℕ) (hm : m ∈ menu n) : 0 < m := (hmf.2 m hm).1
  have eC (m : ℕ) (hm : m ∈ menu n) : crit m = L m + E m + com := hcrit m hm
  have hS (m : ℕ) : (m:ℝ) / n ≤ S m := by
    simp only [S, smoothRisk]
    have : 0 ≤ slopeEnergy (pr v) / (12 * (m:ℝ) ^ 2) := by positivity
    linarith
  have hSg (m : ℕ) (hm : m ∈ menu n) : floorRisk (pr v) n ≤ S m := by
    have := gap_nonneg hA h1 (x := (m:ℝ)) (by exact_mod_cast pos m hm)
    rw [gap] at this; exact sub_nonneg.mp this
  -- the risk
  have hrisk (m : ℕ) (hm : 0 < m) : riskAt f n m ≤ bias f (1 / m) 0 + m / n := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    refine (risk_le_weak D.weak (by positivity) h1).trans_eq ?_
    field_simp
  have bR (m : ℕ) (hm : CloseTo (pr v) n m) : |riskAt f n m - S m| ≤ B * s :=
    (risk_near D (pos m (hcl m hm)) h1).trans (by have := hE m hm; linarith)
  have bRm (m : ℕ) (hm : m ∈ menu n) : |riskAt f n m - S m| ≤ 1 / 240 * S m :=
    (risk_near D (pos m hm) h1).trans (by have := hme m hm; linarith)
  have bE (m : ℕ) (hm : CloseTo (pr v) n m) : |E m| ≤ K * a * s +
      K * (n:ℝ) ^ (-(112 / 100) : ℝ) * |(m:ℝ) - M| := by
    have := hnear g d r F m hm; rwa [h56] at this
  -- lower bounds for the loss
  have lm (m : ℕ) (hm : m ∈ menu n) : S m - 1 / 120 * S m ≤ L m := by
    have k1 := G.all m (by simpa using hmg m hm)
      ((hmf.2 m hm).2.trans (Nat.le_self_pow two_ne_zero n))
    have k2 := hrisk m (pos m hm)
    have k3 := (abs_le.mp (bRm m hm)).1
    have k4 := hS m
    simp only [L]; linarith
  have ln (m : ℕ) (hm : CloseTo (pr v) n m) : S m - B * s - M ^ (1 / 2 + 1 / 100 : ℝ) / n ≤ L m := by
    have k1 := G.near m hm
    have k2 := hrisk m (pos m (hcl m hm))
    have k3 := (abs_le.mp (bR m hm)).1
    simp only [L]; linarith
  have b55 : s * (B + K * a) + M ^ (1 / 2 + 1 / 100 : ℝ) / n ≤ 2 * M ^ (11 / 20 : ℝ) / n := by
    have k1 : √M * M ^ (1 / 25 : ℝ) ≤ M ^ (11 / 20 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_add hM]; exact rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have k2 : M ^ (1 / 2 + 1 / 100 : ℝ) ≤ M ^ (11 / 20 : ℝ) :=
      rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have k3 := mul_le_mul_of_nonneg_left hM2 (sqrt_nonneg M)
    rw [hs, div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  -- both localizations
  have loc (z : ℝ) (m : ℕ) (hm : m ∈ menu n) (hz : |z| ≤ |E m|) (hle : L m + z ≤ floorRisk (pr v) n) :
      m ∈ window (pr v) (1 / 20) n := by
    have hz1 := (abs_le.mp hz).1
    refine hloc (L m - S m + z) m hm ?_ (fun hmc => ?_) ?_
    · have k1 := hexm g d r F m hm
      have := lm m hm
      change |E m| ≤ 1 / 120 * S m at k1
      change -(1 / 60 * S m) ≤ _
      linarith
    · have := ln m hmc
      have := bE m hmc
      linarith
    · change S m + _ ≤ _; linarith
  have bEw (m : ℕ) (hm : m ∈ window (pr v) (1 / 20) n) : |E m| ≤ 1 / 200 * γ := by
    have k1 := bE m (hwn m hm)
    have k2 : K * (n:ℝ) ^ (-(112 / 100) : ℝ) * |(m:ℝ) - M| ≤ s := by
      set b := K * (n:ℝ) ^ (-(112 / 100) : ℝ)
      have hb : 0 ≤ b := by positivity
      calc _ ≤ b * M ^ (3 / 4 + 1 / 20 : ℝ) := mul_le_mul_of_nonneg_left (mem_window.mp hm) hb
        _ = M * b * M ^ (-(1 / 5) : ℝ) := by
          have : M ^ (3 / 4 + 1 / 20 : ℝ) = M * M ^ (-(1 / 5) : ℝ) := by
            rw [← rpow_one_add' hM.le (by norm_num)]; norm_num
          rw [this]; ring
        _ ≤ M ^ (7 / 10 : ℝ) / n * M ^ (-(1 / 5) : ℝ) := by gcongr
        _ = s := by
          rw [hs, sqrt_eq_rpow, div_mul_eq_mul_div, ← rpow_add hM]; norm_num
    have k3 : (B + K * a + 1) * s ≤ 1 / 200 * γ := hsc
    have : 0 ≤ B * s := by positivity
    linarith
  -- not exceptional
  have notbad (m : ℕ) (hm : m ∈ window (pr v) (1 / 20) n) (hl : L m ≤ floorRisk (pr v) n - 98 / 100 * γ) :
      2 * |E m| ≤ η * Gap.gapScale (pr v) n := by
    have hcm := hwn m hm
    refine hoff g d r F m hm (not_lt.mp fun hlt => ?_)
    have k1 : riskAt f n m - 96 / 100 * γ ≤ L m := G.bad m (mem_bad.mpr ⟨hm, hlt⟩)
    have k2 := (abs_le.mp (bR m hcm)).1
    have k3 := hSg m (hcl m hcm)
    have k4 : (B + K * a + 1) * s ≤ 1 / 200 * γ := hsc
    have k5 : 0 ≤ K * a * s := by positivity
    linarith
  -- the least loss
  obtain ⟨m₂, hm₂, hlow⟩ := G.low
  change L m₂ ≤ floorRisk (pr v) n - 99 / 100 * γ at hlow
  have hc₂ : CloseTo (pr v) n m₂ := by
    by_contra hcon
    have : _ ≤ L m₂ := hfar X G.all m₂ hm₂ hcon
    linarith
  have hw₂ : m₂ ∈ window (pr v) (1 / 20) n :=
    loc 0 m₂ (hcl m₂ hc₂) (by rw [abs_zero]; exact abs_nonneg _) (by linarith)
  have hE₂ := abs_le.mp (bEw m₂ hw₂)
  have memF (m : ℕ) : m ∈ Noise.menuF n ↔ m ∈ menu n :=
    Noise.mem_menuF.trans ⟨fun h => h.2, fun h => ⟨hmf.2 m h, h⟩⟩
  have hne : (Noise.menuF n).Nonempty := ⟨m₂, (memF m₂).mpr (hcl m₂ hc₂)⟩
  obtain ⟨m₁, hm₁F, hmin₁⟩ := Finset.exists_min_image (Noise.menuF n) L hne
  have hm₁ := (memF m₁).mp hm₁F
  have hl₁ : L m₁ ≤ floorRisk (pr v) n - 99 / 100 * γ :=
    (hmin₁ m₂ ((memF m₂).mpr (hcl m₂ hc₂))).trans hlow
  have hglob (j : ℕ) (hj : 0 < j) : L m₁ ≤ L j := by
    by_cases hjm : j ∈ menu n
    · exact hmin₁ j ((memF j).mpr hjm)
    · have : _ ≤ L j := hfar X G.all j hj fun h => hjm (hcl j h)
      linarith
  have hw₁ := loc 0 m₁ hm₁ (by rw [abs_zero]; exact abs_nonneg _) (by linarith)
  have hE₁ := notbad m₁ hw₁ (by linarith)
  -- any minimizer of the criterion is the same
  have same (m : ℕ) (hm : m ∈ menu n) (hmin : ∀ k ∈ menu n, crit m ≤ crit k) : m = m₁ := by
    have k0 := hmin m₂ (hcl m₂ hc₂)
    rw [eC m hm, eC m₂ (hcl m₂ hc₂)] at k0
    have hw := loc (E m) m hm le_rfl (by linarith)
    have k1 := abs_le.mp (bEw m hw)
    have hEm := notbad m hw (by linarith)
    have k2 := hmin m₁ hm₁
    rw [eC m hm, eC m₁ hm₁] at k2
    have k3 := abs_le.mp (le_refl |E m|)
    have k4 := abs_le.mp (le_refl |E m₁|)
    by_contra hne
    exact hT ⟨m₁, m, pos m₁ hm₁, pos m hm, Ne.symm hne, hglob, by change L m ≤ L m₁ + _; linarith⟩
  obtain ⟨m₃, hm₃F, hmin₃⟩ := Finset.exists_min_image (Noise.menuF n) crit hne
  have hm₃ := (memF m₃).mp hm₃F
  have hmin₃' (k : ℕ) (hk : k ∈ menu n) : crit m₃ ≤ crit k := hmin₃ k ((memF k).mpr hk)
  obtain rfl := same m₃ hm₃ hmin₃'
  refine ⟨m₃, hm₃, pos _ hm₃, fun k hk hkm => lt_of_le_of_ne (hmin₃' k hk) fun heq => hkm ?_,
    fun k hk hkm => lt_of_le_of_ne (hglob k hk) fun heq => ?_⟩
  · exact same k hk fun j hj => heq ▸ hmin₃' j hj
  · refine hT ⟨m₃, k, pos _ hm₃, hk, Ne.symm hkm, hglob, ?_⟩
    change L k ≤ L m₃ + _
    have heq : L m₃ = L k := heq
    rw [← heq]; exact le_add_of_nonneg_right (by positivity)

end OracleCount.RegularSecond.LineSpline
