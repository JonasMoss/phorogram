module

public import RegularSecond.Half.Windows

/-! # The log-moment and the shells

A piece at distance at least $b^{1/2}$ has mass at most $(\log b)^{-1/6}$ times its share of the
log-moment. Every piece lies in at most three shells. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The share of a piece in the log-moment. -/
def pLog (f : ℝ → ℝ) (i : ℤ) : ℝ := ∫ x in wide i, posLog |x| ^ (1/6 : ℝ) * f x

/-- Mass, energy and share in the log-moment. -/
def total (f f' : ℝ → ℝ) (i : ℤ) : ℝ := 2 * pLog f i + pEnergy f f' i + pMass f i

theorem logWeight_nonneg (hf : Density f f') (x : ℝ) : 0 ≤ posLog |x| ^ (1/6 : ℝ) * f x :=
  mul_nonneg (rpow_nonneg posLog_nonneg _) (hf.nonneg x)

theorem pLog_nonneg (hf : Density f f') (i : ℤ) : 0 ≤ pLog f i :=
  integral_nonneg fun x => logWeight_nonneg hf x

theorem total_nonneg (hf : Density f f') (i : ℤ) : 0 ≤ total f f' i := by
  have := pLog_nonneg hf i
  have := pEnergy_nonneg f f' i
  have := pMass_nonneg hf i
  unfold total; linarith

theorem summable_total (hf : DensityHalf f f') (hlog : LogMoment f (1/6)) :
    Summable (total f f') :=
  ((((summable_wide (ν := volume) (pr := id) measurable_id hlog
    (logWeight_nonneg hf.toDensity))).mul_left 2).add (summable_energy hf)).add
    (summable_wide (ν := volume) (pr := id) measurable_id hf.integrable hf.nonneg)

/-- Markov's inequality for the log-moment. -/
theorem mass_far (hf : Density f f') (hlog : LogMoment f (1/6)) {U : Set ℝ}
    (hU : MeasurableSet U) {b : ℝ} (hb : 1 < b) (h : ∀ x ∈ U, b ≤ |x| ^ 4) :
    ∫ x in U, f x ≤ 2 * (∫ x in U, posLog |x| ^ (1/6 : ℝ) * f x) * log b ^ (-(1/6) : ℝ) := by
  have hs : 0 < log b := log_pos hb
  have h1 : ∀ x ∈ U, f x ≤ 2 * log b ^ (-(1/6) : ℝ) * (posLog |x| ^ (1/6 : ℝ) * f x) := by
    intro x hx
    have h2 : log b / 4 ≤ posLog |x| := by
      have h3 := log_le_log (by linarith) (h x hx)
      rw [log_pow] at h3
      push_cast at h3
      have : log |x| ≤ posLog |x| := le_max_right _ _
      linarith
    have h4 : log b ^ (1/6 : ℝ) ≤ 2 * posLog |x| ^ (1/6 : ℝ) := by
      have h5 := rpow_le_rpow (by positivity) h2 (show (0:ℝ) ≤ 1/6 by norm_num)
      rw [div_rpow hs.le (by norm_num)] at h5
      have h6 : (4:ℝ) ^ (1/6 : ℝ) ≤ 2 := by
        calc (4:ℝ) ^ (1/6 : ℝ) ≤ 4 ^ (1/2 : ℝ) :=
              rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := by
              rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      rw [div_le_iff₀ (by positivity)] at h5
      have := rpow_nonneg (posLog_nonneg (x := |x|)) (1/6)
      nlinarith
    have h7 : log b ^ (-(1/6) : ℝ) * log b ^ (1/6 : ℝ) = 1 := by
      rw [← rpow_add hs]; norm_num
    have h8 : 0 < log b ^ (-(1/6) : ℝ) := by positivity
    calc f x = log b ^ (-(1/6) : ℝ) * log b ^ (1/6 : ℝ) * f x := by rw [h7, one_mul]
      _ ≤ log b ^ (-(1/6) : ℝ) * (2 * posLog |x| ^ (1/6 : ℝ)) * f x := by
          have := hf.nonneg x
          gcongr
      _ = _ := by ring
  refine (setIntegral_mono_on hf.integrable.integrableOn
    (Integrable.integrableOn (Integrable.const_mul hlog _)) hU h1).trans (le_of_eq ?_)
  rw [integral_const_mul]; ring

theorem far_of_mem {i : ℤ} {b x : ℝ} (hb : 81 ≤ b) (hi : b ≤ (i:ℝ) ^ 2) (hx : x ∈ wide i) :
    b ≤ |x| ^ 4 := by
  have h1 : 9 ≤ |(i:ℝ)| := by
    refine abs_le_of_sq_le_sq' (a := 9) ?_ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith
  have h2 : |(i:ℝ)| - 5 ≤ |x| := by
    have h3 : |(i:ℝ) - x| ≤ 5 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := abs_sub_abs_le_abs_sub (i:ℝ) x
    linarith
  have h4 : |(i:ℝ)| ≤ |x| ^ 2 := by nlinarith
  calc b ≤ |(i:ℝ)| ^ 2 := by rwa [sq_abs]
    _ ≤ (|x| ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

theorem pMass_far (hf : Density f f') (hlog : LogMoment f (1/6)) {i : ℤ} {b : ℝ} (hb : 81 ≤ b)
    (hi : b ≤ (i:ℝ) ^ 2) : pMass f i ≤ total f f' i * log b ^ (-(1/6) : ℝ) := by
  refine (mass_far hf hlog measurableSet_Icc (by linarith) fun x hx => far_of_mem hb hi hx).trans ?_
  have h1 : 0 < log b := log_pos (by linarith)
  have := pEnergy_nonneg f f' i
  have := pMass_nonneg hf i
  gcongr
  change 2 * pLog f i ≤ total f f' i
  unfold total; linarith

/-- The pieces that can own a bin with index between b and b² in absolute value. -/
def shellPieces (b : ℕ) : Finset ℤ :=
  (Finset.Icc (-((b:ℤ) ^ 2 + 4)) ((b:ℤ) ^ 2 + 4)).filter fun i => (b:ℤ) ≤ i ^ 2

theorem mem_shellPieces {b : ℕ} {i : ℤ} :
    i ∈ shellPieces b ↔ |i| ≤ (b:ℤ) ^ 2 + 4 ∧ (b:ℤ) ≤ i ^ 2 := by
  simp [shellPieces, abs_le]

theorem shell_apart {n k l : ℕ} (hn : 3 ≤ n) (hkl : k + 3 ≤ l) {i : ℤ}
    (hk : i ∈ shellPieces (n ^ 2 ^ k)) : i ∉ shellPieces (n ^ 2 ^ l) := by
  intro hl
  have hb' : 3 ≤ n ^ 2 ^ k := hn.trans (Nat.le_self_pow (by positivity) n)
  have h3' : (n ^ 2 ^ k) ^ 8 ≤ n ^ 2 ^ l := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    calc 2 ^ k * 8 = 2 ^ (k + 3) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hkl
  have h1 := (mem_shellPieces.mp hk).1
  have h2 := (mem_shellPieces.mp hl).2
  generalize n ^ 2 ^ k = m at hb' h3' h1
  generalize n ^ 2 ^ l = m' at h3' h2
  have hb : (3:ℤ) ≤ m := by exact_mod_cast hb'
  have h3 : (m:ℤ) ^ 8 ≤ m' := by exact_mod_cast h3'
  set b : ℤ := (m:ℤ)
  have h4 : i ^ 2 ≤ (b ^ 2 + 4) ^ 2 := by
    rw [← sq_abs]; gcongr
  have h5 : 9 ≤ b ^ 2 := by nlinarith
  have h6 : (b ^ 2 + 4) ^ 2 < b ^ 8 := by
    have h7 : b ^ 2 + 4 < b ^ 2 * b ^ 2 := by nlinarith
    calc (b ^ 2 + 4) ^ 2 < (b ^ 2 * b ^ 2) ^ 2 := by gcongr
      _ = b ^ 8 := by ring
  linarith

/-- The shells overlap at most three times. -/
theorem sum_shells {t : ℤ → ℝ} (ht : Summable t) (h0 : ∀ i, 0 ≤ t i) {n : ℕ} (hn : 3 ≤ n) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ i ∈ shellPieces (n ^ 2 ^ k), t i ≤ 3 * ∑' i, t i := by
  classical
  let U := (Finset.range K).biUnion fun k => shellPieces (n ^ 2 ^ k)
  have h1 : ∀ k ∈ Finset.range K, ∑ i ∈ shellPieces (n ^ 2 ^ k), t i =
      ∑ i ∈ U, if i ∈ shellPieces (n ^ 2 ^ k) then t i else 0 := by
    intro k hk
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, U, Finset.mem_biUnion]
    exact ⟨fun h => ⟨⟨k, hk, h⟩, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ i ∈ U, ∑ k ∈ Finset.range K, (if i ∈ shellPieces (n ^ 2 ^ k) then t i else 0) ≤
      3 * t i := by
    intro i hi
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 i)
    set S := (Finset.range K).filter fun k => i ∈ shellPieces (n ^ 2 ^ k)
    have hS : S.Nonempty := by
      obtain ⟨k, hk, hk'⟩ := Finset.mem_biUnion.mp hi
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hk'⟩⟩
    have h3 : S ⊆ Finset.Ico (S.min' hS) (S.min' hS + 3) := fun k hk => by
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hk, ?_⟩
      by_contra h4
      exact shell_apart hn (not_lt.mp h4) (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        (Finset.mem_filter.mp hk).2
    have h4 := Finset.card_le_card h3
    rw [Nat.card_Ico] at h4
    have : S.card ≤ 3 := by omega
    exact_mod_cast this
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ fun i _ => h0 i) (by norm_num)

end OracleCount.RegularSecond
