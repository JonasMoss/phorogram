module

public import RegularSecond.Spline.Local

/-! # The spline finds the hindsight choice

On a sample with the listed properties, the least loss is attained at one m₁ near m₀, outside the
exceptional grids. Any near-minimizer of the criterion has a loss within $o(\gamma_n)$ of the least, so it
is not exceptional either, so its loss is within $3n^{-5/6-q}$ of the least, so it is m₁. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {C c : ℝ} {m n : ℕ}

/-- The properties of the sample that are used. -/
structure Good (f f' v : ℝ → ℝ) (C : ℝ) (res : Resolution) (q c₁ B₁ C₁ : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop where
  inside : Inside X
  tame : Tame f c₁ B₁ C₁ X
  fine : Fine f res X
  bad : ∀ m ∈ bad f' v C res n, -quadPart 0 lossWeights f m X ≤ 96 / 100 * unitScale f f' n
  low : ∃ m : ℕ, 0 < m ∧ lossAt f m X ≤ floorRisk f' n - (1 - 1 / 100) * unitScale f f' n
  small : ∀ m ∈ menu n, |quadPart 0 lossWeights f m X| ≤ 1 / 240 * smoothRisk f' n m
  near : ∀ m, CloseTo f' n m →
    |quadPart 0 lossWeights f m X| ≤ bestCount f' n ^ (1 / 2 + 1 / 100 : ℝ) / n
  gap : ¬ ∃ m k, Gap.Second f (4 * (n:ℝ) ^ (-(5 / 6 + q) : ℝ)) X m k

theorem good_likely (hf : UnitDensity f f') (h : Slope v (slopeEnergy f') C) (hc : 0 < c)
    {c₁ B₁ C₁ : ℝ} (hT : ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ¬ Tame f c₁ B₁ C₁ X} ≤ ENNReal.ofReal (C₁ / n)) :
    Likely f fun _ X => Good f f' v C (standard hc) (1/200) c₁ B₁ C₁ X := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have FD := (noise_facts f f' hf).2 0 lossWeights 0 lossWeights_zero
  have e (n m : ℕ) (X : Fin n → ℝ) : form 0 lossWeights 0 f m X = quadPart 0 lossWeights f m X := by
    simp [form]
  have p1 : Likely f fun _ X => Tame f c₁ B₁ C₁ X :=
    tendsto_measure_of_le (tendsto_const_div_atTop_nhds_zero_nat C₁) hT
  have p2 := FD.menu.likely hA (show (0:ℝ) < 1 / 240 by norm_num)
  have p3 := near_likely FD.near (show (0:ℝ) < 1 / 100 by norm_num)
  simp only [e] at p2 p3
  have p4 : Likely f fun n X =>
      ¬ ∃ m k, Gap.Second f (4 * (n:ℝ) ^ (-(5 / 6 + 1 / 200) : ℝ)) X m k := by
    simp only [Likely, not_not]
    apply Gap.gap_tendsto hf.toUnitH1
    intro ε hε
    filter_upwards [below_gap hA (half_pos hε)] with n hn
    linarith
  have p5 := loss_lower noise_facts hf (show (0:ℝ) < 1 / 100 by norm_num)
  refine (((((((likely_inside hf.toUnitH1).and p1).and (fine_likely hf hc)).and
    (bad_likely hf.toUnitH1 h (standard hc))).and p5).and p2).and p3 |>.and p4).mono
    (.of_forall fun n X hX => ?_)
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hX
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- A margin small enough to absorb into the localization estimates. -/
def margin (n : ℕ) : ℝ := (1 / 240 : ℝ) / n

/-- The score and loss separation needed for a polynomial error rate. -/
def slack (q : ℝ) (n : ℕ) := (n:ℝ) ^ (-(5/6 + q))

theorem slack_bounds (hA : 0 < slopeEnergy f') {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/200) :
    ∀ᶠ n : ℕ in atTop, 0 < slack q n ∧ slack q n ≤ √(bestCount f' n) / n ∧
      (n:ℝ)^(-(5/6+1/200):ℝ) ≤ slack q n ∧
      ∀ k : ℕ, 0 < k → slack q n ≤ 1 / 240 * smoothRisk f' n k := by
  let a := √((slopeEnergy f' / 6) ^ (1/3 : ℝ))
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [ord_small 1 (a := -(5/6+q)) (b := -(5/6)) (by linarith) ha,
      (tendsto_bestCount hA).eventually_ge_atTop (240^2),eventually_ge_atTop 1] with n h hm hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := h _ (Ord.self (by positivity : (0:ℝ) < n) _)
  rw [five_sixths hA hn,← mul_assoc,show a * a⁻¹ = 1 by field_simp,one_mul] at hs
  refine ⟨by unfold slack; positivity,hs,rpow_le_rpow_of_exponent_le h1 (by linarith),?_⟩
  intro k hk
  have hg := gap_nonneg hA hn (x := (k:ℝ)) (by positivity)
  rw [gap,floorRisk] at hg
  have hb : 240 * √(bestCount f' n) ≤ bestCount f' n := by
    calc
      _ ≤ √(bestCount f' n) * √(bestCount f' n) :=
        mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hm) (sqrt_nonneg _)
      _ = _ := mul_self_sqrt (by linarith)
  refine hs.trans ?_
  have hh := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_div_assoc] at hg hh
  linarith [show (0:ℝ) ≤ √(bestCount f' n) / n by positivity]

/-- Simultaneous loss and spline margins for one sample. -/
theorem good_margin (hf : UnitDensity f f') (h : Slope v (slopeEnergy f') C) (hp : Prim f v)
    (res : Resolution) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/200) {c₁ B₁ C₁ D : ℝ}
    (hL : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X → Tame f c₁ B₁ C₁ X → ∀ m : ℕ, 0 < m →
      (¬ CloseTo f' n m → floorRisk f' n ≤ lossAt f m X) ∧
      floorRisk f' n - D * unitScale f f' n ≤ lossAt f m X) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Good f f' v C res q c₁ B₁ C₁ X → ∃ m ∈ menu n, 0 < m ∧
      (∀ k ∈ menu n, k ≠ m → splineCrit (res.count n) m X + slack q n < splineCrit (res.count n) k X) ∧
      ∀ k, 0 < k → k ≠ m → lossAt f m X + slack q n < lossAt f k X := by
  have hf1 := hf.toUnitH1
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨Cr, hCr, hR⟩ := hf.risk_expansion
  obtain ⟨B, hB, hE⟩ := near_error hA hCr
  obtain ⟨K, hK, hnear⟩ := exc_near hA h hp res
  set a := (√((slopeEnergy f' / 6) ^ (1/3 : ℝ)))⁻¹ with had
  have ha : 0 < a := by positivity
  filter_upwards [slack_bounds hA hq hq1, hL, hE, hnear, menu_error hA hCr (show (0:ℝ) < 1 / 240 by norm_num),
    exc_menu hA h hp res (show (0:ℝ) < 1 / 240 by norm_num), exc_off hA h hp res (thr C res.lo),
    local_window hA hK, drift_small hA K, near_menu hA, Noise.menu_facts, unitScale_pos hf1,
    small_scale hf1 (B + K * a + 1) (show (0:ℝ) < 1 / 400 by norm_num),
    window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop 1,
    (tendsto_bestCount_rpow hA (by norm_num : (0:ℝ) < 1 / 25)).eventually_ge_atTop (B + K * a + 1)]
    with n ⟨hd,hds,hdg,hdmenu⟩ hL hE hnear hme hexm hoff hloc hdr hcl hmf hγ hsc hwn h1 hM1 hM2 X G
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  set γ := unitScale f f' n
  set J := res.count n
  set s := √M / n with hs
  have hs0 : 0 ≤ s := by positivity
  have hrp : 0 ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have h56 : K * (n:ℝ) ^ (-(5 / 6) : ℝ) = K * a * s := by rw [five_sixths hA h1]; ring
  have hKa : 0 ≤ K * a := by positivity
  set N : ℕ → ℝ := fun m => quadPart 0 lossWeights f m X
  set E : ℕ → ℝ := fun m => exc f f' v J m X
  set R : ℕ → ℝ := fun m => riskAt f n m - smoothRisk f' n m
  have pos (m : ℕ) (hm : m ∈ menu n) : 0 < m := (hmf.2 m hm).1
  have eL (m : ℕ) (hm : m ∈ menu n) : lossAt f m X = smoothRisk f' n m + (R m + N m) := by
    rw [lossAt_split hf1 (pos m hm) h1 G.inside]; simp only [R, N]; ring
  have eS (m : ℕ) (hm : m ∈ menu n) :
      splineCrit J m X = smoothRisk f' n m + (R m + N m + E m) + com f f' v J X := by
    rw [crit_split hf1 v (pos m hm) G.inside, eL m hm]; simp only [E]; ring
  -- sizes
  have bR (m : ℕ) (hm : CloseTo f' n m) : |R m| ≤ B * s :=
    (hR n m h1 (pos m (hcl m hm))).trans (by have := hE m hm; linarith)
  have bRm (m : ℕ) (hm : m ∈ menu n) : |R m| ≤ 1 / 240 * smoothRisk f' n m :=
    (hR n m h1 (pos m hm)).trans (by have := hme m hm; linarith)
  have bE (m : ℕ) (hm : CloseTo f' n m) : |E m| ≤ K * a * s +
      K * (n:ℝ) ^ (-(112 / 100) : ℝ) * |(m:ℝ) - M| := by
    have := hnear X G.fine m hm; rwa [h56] at this
  have b55 : s * (B + K * a + 1) + M ^ (1 / 2 + 1 / 100 : ℝ) / n ≤ 2 * M ^ (11 / 20 : ℝ) / n := by
    have k1 : √M * M ^ (1 / 25 : ℝ) ≤ M ^ (11 / 20 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_add hM]; exact rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have k2 : M ^ (1 / 2 + 1 / 100 : ℝ) ≤ M ^ (11 / 20 : ℝ) :=
      rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have k3 := mul_le_mul_of_nonneg_left hM2 (sqrt_nonneg M)
    rw [hs, div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  -- both localizations
  have loc (Z : ℕ → ℝ) (hZ : ∀ m, |Z m| ≤ |E m| + slack q n) (m : ℕ) (hm : m ∈ menu n)
      (hmin : ∀ k ∈ menu n, smoothRisk f' n m + (R m + N m + Z m) ≤
        smoothRisk f' n k + (R k + N k + Z k)) : m ∈ window f' (1 / 20) n := by
    refine hloc (fun m => R m + N m + Z m) (fun k hk => ?_) (fun k hk => ?_) m hm hmin
    · have hdmenu := hdmenu k (pos k hk)
      have := hexm X G.fine k hk
      have t := abs_add_three (R k) (N k) (Z k)
      have := bRm k hk
      have := G.small k hk
      have := hZ k
      dsimp only [E, N] at *
      linarith
    · have t := abs_add_three (R k) (N k) (Z k)
      have := bR k hk
      have := G.near k hk
      have := hZ k
      have := bE k hk
      dsimp only [N] at *
      linarith
  have bEw (m : ℕ) (hm : m ∈ window f' (1 / 20) n) : |E m| ≤ 1 / 400 * γ := by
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
    have k3 : (B + K * a + 1) * s ≤ 1 / 400 * γ := hsc
    have : 0 ≤ B * s := by positivity
    linarith
  -- not exceptional
  have notbad (m : ℕ) (hm : m ∈ window f' (1 / 20) n) (hl : lossAt f m X ≤ floorRisk f' n - 98 / 100 * γ) :
      |E m| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 200) : ℝ) := by
    have hcm := hwn m hm
    have hmm := hcl m hcm
    refine hoff X G.fine m hm (not_lt.mp fun hlt => ?_)
    have k1 := G.bad m (mem_bad.mpr ⟨hm, hlt⟩)
    have k2 := (abs_le.mp (bR m hcm)).1
    have k3 := gap_nonneg hA h1 (x := (m:ℝ)) (by exact_mod_cast pos m hmm)
    rw [eL m hmm] at hl
    rw [gap] at k3
    have k4 : (B + K * a + 1) * s ≤ 1 / 400 * γ := hsc
    have k5 : 0 ≤ K * a * s := by positivity
    dsimp only [N] at hl
    linarith
  -- the least loss
  obtain ⟨m₂, hm₂, hlow⟩ := G.low
  have hc₂ : CloseTo f' n m₂ := by
    by_contra hcon
    have := (hL X G.inside G.tame m₂ hm₂).1 hcon
    change lossAt f m₂ X ≤ floorRisk f' n - (1 - 1 / 100) * γ at hlow
    linarith
  have memF (m : ℕ) : m ∈ Noise.menuF n ↔ m ∈ menu n :=
    Noise.mem_menuF.trans ⟨fun h => h.2, fun h => ⟨hmf.2 m h, h⟩⟩
  have hne : (Noise.menuF n).Nonempty := ⟨m₂, (memF m₂).mpr (hcl m₂ hc₂)⟩
  obtain ⟨m₁, hm₁F, hmin₁⟩ := Finset.exists_min_image (Noise.menuF n) (fun m => lossAt f m X) hne
  have hm₁ := (memF m₁).mp hm₁F
  have hl₁ : lossAt f m₁ X ≤ floorRisk f' n - 99 / 100 * γ := by
    have := (hmin₁ m₂ ((memF m₂).mpr (hcl m₂ hc₂))).trans hlow
    change _ ≤ floorRisk f' n - (1 - 1 / 100) * γ at this
    linarith
  have hglob (j : ℕ) (hj : 0 < j) : lossAt f m₁ X ≤ lossAt f j X := by
    by_cases hjm : j ∈ menu n
    · exact hmin₁ j ((memF j).mpr hjm)
    · have := (hL X G.inside G.tame j hj).1 fun h => hjm (hcl j h)
      linarith
  have hw₁ : m₁ ∈ window f' (1 / 20) n := by
    refine loc (fun _ => 0) (fun m => by simpa using add_nonneg (abs_nonneg (E m)) hd.le) m₁ hm₁ fun k hk => ?_
    have := hglob k (pos k hk)
    rw [eL m₁ hm₁, eL k hk] at this
    linarith
  have hE₁ := notbad m₁ hw₁ (by linarith)
  have hdγ : slack q n ≤ 1 / 400 * γ := by
    have hsγ : (B + K * a + 1) * s ≤ 1 / 400 * γ := hsc
    have : 0 ≤ (B + K * a) * s := by positivity
    linarith
  -- any near-minimizer of the criterion is the same
  have same (m : ℕ) (hm : m ∈ menu n) (hmin : ∀ k ∈ menu n, splineCrit J m X ≤ splineCrit J k X + slack q n) :
      m = m₁ := by
    have hw : m ∈ window f' (1 / 20) n := by
      let Z := fun k => if k = m then E k - slack q n else E k
      have hz (k : ℕ) : |Z k| ≤ |E k| + slack q n := by
        unfold Z
        split
        · simpa only [abs_of_pos hd] using abs_sub (E k) (slack q n)
        · linarith
      refine loc Z hz m hm fun k hk => ?_
      by_cases he : k = m
      · subst k; exact le_rfl
      simp [Z, he]
      have := hmin k hk
      rw [eS m hm, eS k hk] at this
      linarith
    have hcmp : lossAt f m X + E m ≤ lossAt f m₁ X + E m₁ + slack q n := by
      have := hmin m₁ hm₁
      rw [eS m hm, eS m₁ hm₁] at this
      rw [eL m hm, eL m₁ hm₁]
      linarith
    have k1 := abs_le.mp (bEw m hw)
    have k2 := abs_le.mp (bEw m₁ hw₁)
    have hEm := notbad m hw (by linarith [k1.1, k2.2])
    have k3 := abs_le.mp hEm
    have k4 := abs_le.mp hE₁
    by_contra hne
    unfold slack at hcmp hdg
    exact G.gap ⟨m₁, m, pos m₁ hm₁, pos m hm, Ne.symm hne, hglob, by linarith [k3.1, k4.2]⟩
  obtain ⟨m₃, hm₃F, hmin₃⟩ := Finset.exists_min_image (Noise.menuF n) (fun m => splineCrit J m X) hne
  have hm₃ := (memF m₃).mp hm₃F
  have hmin₃' (k : ℕ) (hk : k ∈ menu n) : splineCrit J m₃ X ≤ splineCrit J k X :=
    hmin₃ k ((memF k).mpr hk)
  obtain rfl := same m₃ hm₃ (fun k hk => (hmin₃' k hk).trans (le_add_of_nonneg_right hd.le))
  refine ⟨m₃, hm₃, pos _ hm₃, ?_, ?_⟩
  · intro k hk hkm
    by_contra! he
    exact hkm (same k hk fun j hj => he.trans (by linarith [hmin₃' j hj]))
  · intro k hk hkm
    by_contra! he
    exact G.gap ⟨m₃, k, pos _ hm₃, hk, Ne.symm hkm, hglob, by unfold slack at he hd; linarith⟩

/-- Simultaneous loss and spline margins for one sample. -/
theorem good_enough (hf : UnitDensity f f') (h : Slope v (slopeEnergy f') C) (hp : Prim f v)
    (hc : 0 < c) {c₁ B₁ C₁ D : ℝ}
    (hL : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X → Tame f c₁ B₁ C₁ X → ∀ m : ℕ, 0 < m →
      (¬ CloseTo f' n m → floorRisk f' n ≤ lossAt f m X) ∧
      floorRisk f' n - D * unitScale f f' n ≤ lossAt f m X) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Good f f' v C (standard hc) (1/200) c₁ B₁ C₁ X → ∃ m ∈ menu n, 0 < m ∧
      (∀ k ∈ menu n, k ≠ m → splineCrit (cells c n) m X + margin n < splineCrit (cells c n) k X) ∧
      ∀ k, 0 < k → k ≠ m → lossAt f m X + margin n < lossAt f k X := by
  filter_upwards [good_margin hf h hp (standard hc) (by norm_num : (0:ℝ) < 1/200)
    le_rfl hL,eventually_ge_atTop 1] with n hG hn X G
  obtain ⟨m,hm,h0,hS,hM⟩ := hG X G
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : margin n ≤ slack (1/200) n := by
    calc margin n ≤ 1 / (n:ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
         _ = (n:ℝ) ^ (-1:ℝ) := by rw [rpow_neg_one,one_div]
         _ ≤ _ := rpow_le_rpow_of_exponent_le h1 (by norm_num)
  exact ⟨m,hm,h0,fun k hk hne => (add_le_add le_rfl hd).trans_lt (hS k hk hne),
    fun k hk hne => (add_le_add le_rfl hd).trans_lt (hM k hk hne)⟩

end Spline

/-- **Goal 6.** The histogram closest to the least squares spline with $\lceil cn^{1/4}\rceil$ cells
is, with probability tending to 1, the one with the least loss. -/
theorem exact_choice_unit : ExactChoiceUnit := by
  intro f f' c hf hc
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  obtain ⟨c₁, B₁, C₁, D, _, _, _, hT, hL⟩ := loss_everywhere (noise_facts f f' hf).1 hf
  refine (Spline.good_likely hf h hc hT).mono ?_
  filter_upwards [Spline.good_enough hf h hp hc hL] with n hn X hX
  obtain ⟨m, hm, hm0, hs, hl⟩ := hn X hX
  have hd : 0 ≤ Spline.margin n := by unfold Spline.margin; positivity
  exact ⟨m, hm, hm0, fun k hk he => lt_of_le_of_lt (le_add_of_nonneg_right hd) (hs k hk he),
    fun k hk he => lt_of_le_of_lt (le_add_of_nonneg_right hd) (hl k hk he)⟩

end OracleCount.RegularSecond
