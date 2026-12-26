module

public import RegularSecond.Noise.Transfer

/-! # The transfer theorem -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

/-- The Gaussian version of the family of local forms on the menu. -/
def gFam (K : ℕ) (a : ℕ → ℝ) (v : ℝ) (f : ℝ → ℝ) (n M : ℕ) (w : Fin M → ℝ) (m : ℕ) : ℝ :=
  if m ∈ menuF n then gForm (frA K a f n M m) (frB v f n M m) w else 0

theorem measurable_Phi (K : ℕ) (a : ℕ → ℝ) (v : ℝ) (f : ℝ → ℝ) (n M m : ℕ) :
    Measurable (Phi K a v f n M m) := by
  unfold Phi bandForm linPart inc; fun_prop

theorem log_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ log (n:ℝ) :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop c

/-- **Transfer.** Events about the local forms on the menu have at most the probability of slightly
larger events about one normal vector, up to O(1/n). -/
theorem menu_transfer (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, 0 < M ∧ n ≤ M ∧ (∀ m ∈ menuF n, m ∣ M) ∧
      ∀ E S : Set (ℕ → ℝ), MeasurableSet E → MeasurableSet S →
      (∀ z z' : ℕ → ℝ, (∀ m ∈ menuF n, |z m - z' m| ≤ log n ^ 5 / n) → z ∈ E → z' ∈ S) →
      sampleLaw f n {X | (fun m => form K a v f m X) ∈ E} ≤
        ENNReal.ofReal (C / n) + normalLaw (Fin M) {w | gFam K a v f n M w ∈ S} := by
  obtain ⟨C0, c, hC0, hc, hcouple⟩ := couple hf
  obtain ⟨C1, hC1, hphi⟩ := phi_diff hf ha v
  have hl : ∀ l, 0 < l → lossWeights l = 0 := fun l h => ite_eq_right h.ne'
  obtain ⟨C2, hC2, htail⟩ := frame_tail hf hl 0
  set D := C0 + 1 / c
  have hD : 0 < D := by positivity
  refine ⟨C0 + 2 * exp 1, by positivity, ?_⟩
  filter_upwards [menu_facts, log_ge (C1 * (3 * D + D ^ 2) + 2 * |v|),
    log_pow_le 7 (36 * C2 ^ 2) (p := 1/3) (by norm_num), eventually_ge_atTop 1]
    with n ⟨hL2, hmenu⟩ hLbig hL7 hn
  set L := log (n:ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨N, hN⟩ := slope_small hf (ε := 1 / n) (by positivity)
  set M := n.factorial * (N + n)
  have hfac : 1 ≤ n.factorial := n.factorial_pos
  have hM : 0 < M := by positivity
  have hNM : N + n ≤ M := Nat.le_mul_of_pos_left _ hfac
  have hmem {m : ℕ} (h : m ∈ menuF n) : m ∈ menu n ∧ 0 < m := by
    obtain ⟨h1, h2⟩ := mem_menuF.mp h
    exact ⟨h2, h1.1⟩
  have hdvd : ∀ m ∈ menuF n, m ∣ M := fun m h =>
    (Nat.dvd_factorial (hmem h).2 (hmenu m (hmem h).1).2).mul_right _
  refine ⟨M, hM, by omega, hdvd, fun E S hE hS hES => ?_⟩
  let R (H : ℕ → ℝ) (m : ℕ) : ℝ := if m ∈ menuF n then Phi K a v f n M m H else 0
  have hRm : Measurable R := Measurable.of_eval fun m => by
    simp only [R]
    split_ifs
    · exact measurable_Phi K a v f n M m
    · exact measurable_const
  let B : Set (ℕ → ℝ) := ⋃ m ∈ menuF n, {H | (m / n : ℝ) < |Phi 0 lossWeights 0 f n M m H|}
  have hB : MeasurableSet B := Finset.measurableSet_biUnion _ fun m _ =>
    measurableSet_lt measurable_const (measurable_Phi _ _ _ _ _ _ _).abs
  have hfm : Measurable fun X : Fin n → ℝ => fun m => form K a v f m X :=
    Measurable.of_eval fun m => measurable_form hf K a v n m
  have h := hcouple (M := M) (by omega : 0 < n) hM (L / c) (by positivity)
    ((fun X : Fin n → ℝ => fun m => form K a v f m X) ⁻¹' E) (R ⁻¹' S ∪ B) (hfm hE)
    ((hRm hS).union hB) (by
      intro X hXE hX H hH
      by_cases hb : H ∈ B
      · exact .inr hb
      refine .inl (hES _ _ (fun m hm => ?_) hXE)
      obtain ⟨hm1, hm0⟩ := hmem hm
      have hm' : (0:ℝ) < m := by exact_mod_cast hm0
      have hb' : |Phi 0 lossWeights 0 f n M m H| ≤ m / n := by
        by_contra hlt
        exact hb (mem_iUnion₂.mpr ⟨m, hm, not_le.mp hlt⟩)
      have hd : ∀ k, |ecum f M X k - H k| ≤ D * L := fun k =>
        (hH k).trans_eq (by simp only [D]; ring)
      have h1 := hphi (M := M) (by omega : 0 < n) hm0 hM (by positivity) hd
      have h2 := hN M (by omega) hM (by omega : 0 < n) hX
      obtain ⟨-, s2, s3⟩ := menu_size hn hL1 hm1
      simp only [R, hm, ite_true]
      rw [form_eq_Phi hf ha hm0 (by omega) hM (hdvd m hm) hX]
      have h3 : √(m / n + |Phi 0 lossWeights 0 f n M m H|) ≤ √(2 * (m / n)) :=
        sqrt_le_sqrt (by linarith)
      have h4 : |v * slopePart f M X| ≤ 2 * |v| / n := by
        rw [abs_mul]
        calc _ ≤ |v| * (2 * (1 / n)) := by gcongr
          _ = _ := by ring
      have h5 : D * L / n + D * L * (m / n) * √(m / n + |Phi 0 lossWeights 0 f n M m H|) +
          (D * L) ^ 2 * (m / n) ^ 2 ≤ (3 * D + D ^ 2) * L ^ 4 / n := by
        have p1 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
        have p2 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        have q : D * L * (m / n) * √(m / n + |Phi 0 lossWeights 0 f n M m H|) ≤
            D * L * (2 * L ^ 2 / n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans s2) (by positivity)
        calc _ ≤ D * L / n + D * L * (2 * L ^ 2 / n) + (D * L) ^ 2 * (L ^ 2 / n) := by gcongr
          _ = (D * L + 2 * D * L ^ 3 + D ^ 2 * L ^ 4) / n := by ring
          _ ≤ (D * L ^ 4 + 2 * D * L ^ 4 + D ^ 2 * L ^ 4) / n := by gcongr
          _ = _ := by ring
      have h6 : 2 * |v| / n ≤ 2 * |v| * L ^ 4 / n := by
        have := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1 (n := 4))
          (by positivity : 0 ≤ 2 * |v| / n)
        calc _ = 2 * |v| / n * 1 := (mul_one _).symm
          _ ≤ _ := this
          _ = _ := by ring
      have e : Phi K a v f n M m (ecum f M X) + v * slopePart f M X - Phi K a v f n M m H =
          (Phi K a v f n M m (ecum f M X) - Phi K a v f n M m H) + v * slopePart f M X := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (h1.trans
        (mul_le_mul_of_nonneg_left h5 hC1.le)) (h4.trans h6)).trans ?_)
      calc _ = (C1 * (3 * D + D ^ 2) + 2 * |v|) * L ^ 4 / n := by ring
        _ ≤ L * L ^ 4 / n := by gcongr
        _ = _ := by ring)
  refine h.trans ?_
  have hexp : exp (-c * (L / c)) = 1 / n := by
    rw [show -c * (L / c) = -L by field_simp, exp_neg, exp_log hn0, one_div]
  have hR : gcum f n M ⁻¹' (R ⁻¹' S) = {w | gFam K a v f n M w ∈ S} := by
    ext w
    have : R (gcum f n M w) = gFam K a v f n M w := by
      ext m
      simp only [R, gFam]
      split_ifs with hm
      · rw [gForm_eq_Phi hf (hmem hm).2 (by omega) hM (hdvd m hm)]
      · rfl
    simp only [mem_preimage, this, mem_ofPred_eq]
  have hbad : normalLaw (Fin M) (gcum f n M ⁻¹' B) ≤ ENNReal.ofReal (2 * exp 1 / n) := by
    have h1 : ∀ m ∈ menuF n, normalLaw (Fin M) (gcum f n M ⁻¹'
        {H | (m / n : ℝ) < |Phi 0 lossWeights 0 f n M m H|}) ≤
        ENNReal.ofReal (2 * exp 1 / (n:ℝ) ^ 3) := by
      intro m hm
      obtain ⟨hm1, hm0⟩ := hmem hm
      have hm' : (0:ℝ) < m := by exact_mod_cast hm0
      have h2 := htail (n := n) (by omega) hm0 hM (hdvd m hm) (3 * L)
      have h3 : 3 * L * (C2 * √(vSize n m)) ≤ m / n := by
        have h4 : 6 * C2 * L ^ 3 ≤ √m := by
          refine le_sqrt_of_sq_le ?_
          have h5 := hm1.1
          rw [div_le_iff₀ (by positivity)] at h5
          have h6 : (36 * C2 ^ 2 * L ^ 6) * L ≤ m * L := by
            calc _ = 36 * C2 ^ 2 * L ^ 7 := by ring
              _ ≤ _ := hL7.trans h5
          calc _ = 36 * C2 ^ 2 * L ^ 6 := by ring
            _ ≤ m := le_of_mul_le_mul_right h6 (by positivity)
        calc _ ≤ 3 * L * (C2 * (2 * L ^ 2 * (√m / n))) := by
              gcongr; exact (menu_size hn hL1 hm1).1
          _ = 6 * C2 * L ^ 3 * √m / n := by ring
          _ ≤ √m * √m / n := by gcongr
          _ = _ := by rw [mul_self_sqrt hm'.le]
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun w hw => ?_).trans (h2.trans_eq ?_))
      · rw [mem_ofPred_eq, gForm_eq_Phi hf hm0 (by omega) hM (hdvd m hm)]
        exact h3.trans (le_of_lt hw)
      · rw [exp_sub, show 3 * L = log ((n:ℝ) ^ 3) by rw [log_pow]; norm_num [L],
          exp_log (by positivity)]; ring
    simp only [B, preimage_iUnion]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((menuF n).card : ℝ) ≤ n := by
      exact_mod_cast card_menuF n
    calc _ ≤ n * (2 * exp 1 / (n:ℝ) ^ 3) := by gcongr
      _ = 2 * exp 1 / (n * n) := by field_simp
      _ ≤ 2 * exp 1 / (n * 1) := by gcongr
      _ = _ := by rw [mul_one]
  rw [preimage_union, hexp]
  refine (add_le_add_right (measure_union_le _ _) _).trans ?_
  rw [hR, show (C0 + 2 * exp 1) / (n:ℝ) = C0 * (1 / n) + 2 * exp 1 / n by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  calc _ ≤ ENNReal.ofReal (C0 * (1 / n)) + (normalLaw (Fin M) {w | gFam K a v f n M w ∈ S} +
        ENNReal.ofReal (2 * exp 1 / n)) := by gcongr
    _ = _ := by ring

end OracleCount.RegularSecond.Noise
