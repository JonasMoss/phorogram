module

public import RegularSecond.Noise.WinCov

/-! # The centred family in the window -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

/-- A family minus its window average. -/
def cen (W : Finset ℕ) (z : ℕ → ℝ) (m : ℕ) : ℝ := z m - (∑ k ∈ W, z k) / W.card

theorem measurable_cen (W : Finset ℕ) (m : ℕ) : Measurable fun z : ℕ → ℝ => cen W z m := by
  unfold cen; fun_prop

theorem cen_close {W : Finset ℕ} {z z' : ℕ → ℝ} {e : ℝ} (h : ∀ k ∈ W, |z k - z' k| ≤ e) {m : ℕ}
    (hm : m ∈ W) : |cen W z m - cen W z' m| ≤ 2 * e := by
  have hc : (0:ℝ) < W.card := by exact_mod_cast Finset.card_pos.mpr ⟨m, hm⟩
  have h1 : |(∑ k ∈ W, z k) / W.card - (∑ k ∈ W, z' k) / W.card| ≤ e := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq
      (nsmul_eq_mul _ _))
  have h2 := abs_le.mp h1
  have h3 := abs_le.mp (h m hm)
  rw [abs_le]; unfold cen
  constructor <;> linarith

/-- The Gaussian version of the centred family. -/
def cA (f' : ℝ → ℝ) (η : ℝ) (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (n M m : ℕ) :
    Matrix (Fin M) (Fin M) ℝ := cenA (window f' η n) (frA K a f n M) m
def cB (f' : ℝ → ℝ) (η v : ℝ) (f : ℝ → ℝ) (n M m : ℕ) : Fin M → ℝ :=
  cenB (window f' η n) (frB v f n M) m

theorem cen_gFam {η : ℝ} {n M m : ℕ} (hW : ∀ k ∈ window f' η n, k ∈ menuF n)
    (hm : m ∈ window f' η n) (w : Fin M → ℝ) : cen (window f' η n) (gFam K a v f n M w) m =
      gForm (cA f' η K a f n M m) (cB f' η v f n M m) w := by
  rw [cA, cB, gForm_cen, cen]
  congr 1
  · simp only [gFam, hW m hm, ite_true]
  · congr 1
    exact Finset.sum_congr rfl fun k hk => by simp only [gFam, hW k hk, ite_true]

theorem cA_facts (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) {η : ℝ} (hη : η < 1/4)
    (h0 : -(3/4) < η) : ∃ q : ℝ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M →
    (∀ m ∈ menuF n, m ∣ M) → ∀ m ∈ window f' η n, (cA f' η K a f n M m).IsSymm ∧
      OpBound (cA f' η K a f n M m) (q / n) := by
  obtain ⟨q, hq, hop⟩ := frA_op hf ha
  refine ⟨2 * q, by positivity, ?_⟩
  filter_upwards [near_menu hf, window_half hf hη h0, eventually_ge_atTop 1]
    with n hmenu ⟨_, hhalf⟩ hn M hM hd m hm
  refine ⟨cenA_symm (fun k _ => frA_symm K a f n M k) hm, ?_⟩
  have := opBound_cen (I := window f' η n) (A := frA K a f n M) (q := q / n) (fun k hk =>
    (hop hn (mem_menuF.mp (hmenu k (hhalf k hk))).1.1 hM (hd k (hmenu k (hhalf k hk)))).2) hm
  rwa [← mul_div_assoc] at this

/-- **Transfer for the window.** -/
theorem window_transfer (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) {η : ℝ}
    (hη : η < 1/4) (h0 : -(3/4) < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ → ℕ, (∀ᶠ n in atTop, 0 < M n ∧ n ≤ M n ∧ ∀ m ∈ menuF n, m ∣ M n) ∧
      ∀ (P : ℕ → Set (ℕ → ℝ)) (Q : ℕ → Set (ℕ → ℝ)), (∀ n, MeasurableSet (P n)) →
      (∀ n, MeasurableSet (Q n)) → (∀ n, ∀ x y : ℕ → ℝ,
        (∀ m ∈ window f' η n, |x m - y m| ≤ ε * unitScale f f' n) → x ∈ P n → y ∈ Q n) →
      Tendsto (fun n => (normalLaw (Fin (M n))).real
        {w | cen (window f' η n) (gFam K a v f n (M n) w) ∈ Q n}) atTop (𝓝 0) →
      Tendsto (fun n => sampleLaw f n
        {X | cen (window f' η n) (fun m => form K a v f m X) ∈ P n}) atTop (𝓝 0) := by
  obtain ⟨C, hC, M, htr⟩ := exists_transfer hf ha v
  refine ⟨M, htr.mono fun n h => ⟨h.1, h.2.1, h.2.2.1⟩, fun P Q hP hQ hPQ hT => ?_⟩
  refine ennreal_add_zero (C := C) (w := fun n => normalLaw (Fin (M n))
    {w | cen (window f' η n) (gFam K a v f n (M n) w) ∈ Q n}) ?_
    (.of_forall fun n => (ofReal_measureReal).ge) hT
  filter_upwards [htr, near_menu hf, window_half hf hη h0, log_le_scale hf 5 (half_pos hε)]
    with n ⟨_, _, _, h⟩ hmenu ⟨_, hhalf⟩ herr
  have hc : Measurable (cen (window f' η n)) := Measurable.of_eval fun m => measurable_cen _ m
  refine h (cen (window f' η n) ⁻¹' P n) (cen (window f' η n) ⁻¹' Q n) (hc (hP n)) (hc (hQ n))
    fun z z' hz hE => hPQ n _ _ (fun m hm => ?_) hE
  exact (cen_close (fun k hk => hz k (hmenu k (hhalf k hk))) hm).trans (by linarith)

theorem scale_pos (hf : UnitDensity f f') : ∀ᶠ n : ℕ in atTop, 0 < bestCount f' n / (n:ℝ) ^ 2 := by
  filter_upwards [(best_tendsto hf).eventually_gt_atTop 0, eventually_ge_atTop 1] with n h hn
  have : (0:ℝ) < n := by exact_mod_cast hn
  positivity

/-- Operator norms are small on the scale of the standard deviations. -/
theorem op_scaled (hf : UnitDensity f f') {q t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, t / √(bestCount f' n / (n:ℝ) ^ 2) * (q / n) ≤
      (3 * bestCount f' n) ^ (-(1/4) : ℝ) := by
  filter_upwards [log_le_best hf 0 (t * |q| * 3 ^ (1/4 : ℝ)) (p := 1/4) (by norm_num),
    (best_tendsto hf).eventually_gt_atTop 0, eventually_ge_atTop 1] with n h hb hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := bestCount f' n
  rw [pow_zero, mul_one] at h
  have hsq : √b = b ^ (1/4 : ℝ) * b ^ (1/4 : ℝ) := by rw [← rpow_add hb, sqrt_eq_rpow]; norm_num
  have hp : 0 < b ^ (1/4 : ℝ) := by positivity
  have h3 : (0:ℝ) < 3 ^ (1/4 : ℝ) := by positivity
  rw [sqrt_div hb.le, sqrt_sq hn'.le, rpow_neg (by positivity), mul_rpow (by norm_num) hb.le, hsq]
  calc _ = t * q / (b ^ (1/4 : ℝ) * b ^ (1/4 : ℝ)) := by field_simp
    _ ≤ t * |q| / (b ^ (1/4 : ℝ) * b ^ (1/4 : ℝ)) := by gcongr; exact le_abs_self q
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      calc _ = (t * |q| * 3 ^ (1/4 : ℝ)) * b ^ (1/4 : ℝ) := by ring
        _ ≤ _ := by gcongr

end OracleCount.RegularSecond.Noise
