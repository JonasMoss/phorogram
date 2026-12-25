module

public import RegularSecond.Half.Shell
public import RegularSecond.Half.Levels
public import RegularSecond.Half.Weights

/-! # One shell

The bins with index between b and b² in absolute value, where b is n to the power 2^k. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The budget of a shell. -/
def budget (f f' : ℝ → ℝ) (n b : ℕ) : ℝ := ∑ i ∈ shellPieces b, total f f' i + 1 / log n

/-- Every bin of the shell is owned by one of its pieces. -/
theorem owner_mem {n b : ℕ} {H h a : ℝ} (hn : 1 ≤ n) (hnb : n ≤ b) (hH : 0 < H)
    (hnH : 16 ≤ n * H ^ 2) (h1 : H ≤ h) (h2 : h ≤ 1) (h3 : 0 ≤ a) (h4 : a ≤ 3) {j : ℤ}
    (hj : (b:ℤ) ≤ |j|) (hj' : |j| ≤ (b:ℤ) ^ 2) : ⌊a + j * h⌋ ∈ shellPieces b := by
  have hh : 0 < h := hH.trans_le h1
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hn.trans hnb
  have hnb' : (n:ℝ) ≤ b := by exact_mod_cast hnb
  have g1 : (b:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hj
  have g2 : |(j:ℝ)| ≤ (b:ℝ) ^ 2 := by exact_mod_cast hj'
  have k1 := Int.floor_le (a + j * h)
  have k2 := Int.lt_floor_add_one (a + j * h)
  have hs1 : 1 ≤ √(b:ℝ) := one_le_sqrt.mpr hb1
  have hsq := sq_sqrt (show (0:ℝ) ≤ b by linarith)
  have hbh : 4 * √(b:ℝ) ≤ b * h := by
    have : 4 ≤ √(b:ℝ) * h := by
      refine abs_le_of_sq_le_sq' (a := 4) ?_ (by positivity) |>.2
      rw [mul_pow, hsq]
      calc (4:ℝ) ^ 2 ≤ n * H ^ 2 := by linarith
        _ ≤ b * h ^ 2 := by gcongr
    nlinarith
  have hjh : b * h ≤ |(j:ℝ)| * h := by gcongr
  have hjh' : |(j:ℝ)| * h ≤ b ^ 2 := (mul_le_of_le_one_right (abs_nonneg _) h2).trans g2
  set i := ⌊a + j * h⌋
  have key : √(b:ℝ) ≤ |(i:ℝ)| ∧ |(i:ℝ)| ≤ b ^ 2 + 4 := by
    rcases le_total 0 (j:ℝ) with h0 | h0
    · rw [abs_of_nonneg h0] at hjh hjh'
      have : 0 ≤ (i:ℝ) := by linarith
      rw [abs_of_nonneg this]
      constructor <;> linarith
    · rw [abs_of_nonpos h0] at hjh hjh'
      have : (i:ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos this]
      constructor <;> linarith
  refine mem_shellPieces.mpr ⟨?_, ?_⟩
  · have := key.2
    exact_mod_cast this
  · have : (b:ℝ) ≤ (i:ℝ) ^ 2 := by
      rw [← sq_abs, ← hsq]; gcongr; exact key.1
    exact_mod_cast this

theorem budget_props (hf : Density f f') {n : ℕ} (hn : 3 ≤ n) (b : ℕ) :
    0 < budget f f' n b ∧ 1 ≤ budget f f' n b * log n ∧
      ∑ i ∈ shellPieces b, total f f' i ≤ budget f f' n b := by
  have hL : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ shellPieces b) => total_nonneg hf i
  have h1 : 0 < 1 / log n := by positivity
  unfold budget
  refine ⟨by linarith, ?_, by linarith⟩
  rw [add_mul, one_div_mul_cancel hL.ne']
  have := mul_nonneg h0 hL.le
  linarith

/-- **One shell**, on either side. -/
theorem shell_step (hf : DensityHalf f f') (hlog : LogMoment f (1/6)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n k : ℕ} {H : ℝ} {u v : ℤ}, 81 ≤ n → 1 / (n:ℝ) ≤ H → 16 ≤ n * H ^ 2 →
    (∀ j ∈ Finset.Ico u v, ((n ^ 2 ^ k : ℕ) : ℤ) ≤ |j| ∧ |j| ≤ ((n ^ 2 ^ k : ℕ) : ℤ) ^ 2) →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ K * 2 ^ k / n ^ 4 ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → 0 ≤ a → a ≤ 1 →
        gainOn f h a X (Finset.Ico u v) ≤
          160 * (budget f f' n (n ^ 2 ^ k) * √(log n)) / (n * √h) +
          672 * (budget f f' n (n ^ 2 ^ k) * log n * (2 ^ k * log n) ^ (1/6 : ℝ)) / n +
          6 * 2 ^ k / (n ^ 3 * h) := by
  obtain ⟨K, hK, H₁⟩ := shell_bound hf
  refine ⟨18 * K, by positivity, ?_⟩
  intro n k H u v hn hnH hnH2 hj
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0:ℝ) < n := by linarith
  have hL : 0 < log n := log_pos hn1
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  have hk : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hnb : n ≤ n ^ 2 ^ k := Nat.le_self_pow (by positivity) n
  obtain ⟨β0, βL, βsum⟩ := budget_props hf.toDensity (by omega : 3 ≤ n) (n ^ 2 ^ k)
  have hlb : log ((n ^ 2 ^ k : ℕ) : ℝ) = 2 ^ k * log n := by push_cast; rw [log_pow]; push_cast; rfl
  have hexp : exp (2 ^ k * log n) = ((n ^ 2 ^ k : ℕ) : ℝ) := by
    rw [← hlb, exp_log (by positivity)]
  set β := budget f f' n (n ^ 2 ^ k)
  set s := 2 ^ k * log n
  have hs : 0 < s := by positivity
  have hsr : s / log n = 2 ^ k := by simp only [s]; field_simp
  generalize n ^ 2 ^ k = b at hj hnb hlb hexp βsum
  have hb1 : (81:ℝ) ≤ b := by exact_mod_cast hn.trans hnb
  have hnb' : (n:ℝ) ≤ b := by exact_mod_cast hnb
  obtain ⟨E, e1, e2⟩ := H₁ (n := n) (u := u) (v := v) (I := shellPieces b) (M := b ^ 2 + 1)
    (H := H) (s := 10 * s) (s₁ := 8 * log n) (r := s / log n) (Q := β * s ^ (-(1/6) : ℝ)) (A := β)
    (by omega) hnH (by nlinarith) (by positivity) (by positivity) (by positivity) (by positivity) β0
    (fun j hj0 => by
      have : |(j:ℝ)| ≤ (b:ℝ) ^ 2 := by exact_mod_cast (hj j hj0).2
      refine ⟨by linarith, (abs_add_le _ _).trans ?_⟩
      rw [abs_one]; linarith)
    (fun j hj0 h a h1 h2 h3 h4 => owner_mem (by omega) hnb hH hnH2 h1 h2 h3 h4
      (hj j hj0).1 (hj j hj0).2)
    (by
      refine le_trans (Finset.sum_le_sum fun i hi => pMass_far hf.toDensity hlog hb1 ?_) ?_
      · exact_mod_cast (mem_shellPieces.mp hi).2
      · rw [hlb, ← Finset.sum_mul]; gcongr)
    (le_trans (Finset.sum_le_sum fun i _ => by
      have := pLog_nonneg hf.toDensity i
      have := pMass_nonneg hf.toDensity i
      unfold total; linarith) βsum)
  refine ⟨E, e1.trans ?_, ?_⟩
  · have x1 : exp (-2 * (10 * s)) = 1 / (b:ℝ) ^ 20 := by
      rw [← hexp, ← exp_natCast_mul, one_div, ← exp_neg]
      congr 1; push_cast; ring
    have x2 : exp (-2 * (8 * log n)) = 1 / (n:ℝ) ^ 16 := by
      conv_rhs => rw [← exp_log hn0]
      rw [← exp_natCast_mul, one_div, ← exp_neg]
      congr 1; push_cast; ring
    rw [x1, x2, hsr]
    have y1 : (b:ℝ) ^ 2 + 1 ≤ 2 * b ^ 2 := by nlinarith
    have y2 : K * n ^ 7 * (b ^ 2 + 1) ^ 4 * (1 / (b:ℝ) ^ 20) ≤ 16 * K / n ^ 4 := by
      calc _ ≤ K * n ^ 7 * (2 * b ^ 2) ^ 4 * (1 / (b:ℝ) ^ 20) := by gcongr
        _ = 16 * K * n ^ 7 / b ^ 12 := by field_simp; ring
        _ ≤ 16 * K * n ^ 7 / n ^ 12 := by gcongr
        _ = 16 * K / n ^ 5 := by field_simp
        _ ≤ _ := by gcongr <;> linarith
    have y3 : 2 * (2:ℝ) ^ k * (K * n ^ 12 * (1 / (n:ℝ) ^ 16)) = 2 * 2 ^ k * K / n ^ 4 := by
      field_simp
    rw [y3]
    refine (add_le_add_left y2 _).trans ?_
    rw [← add_div]
    gcongr
    nlinarith
  · intro X hX h a h1 h2 h3 h4
    have hh : 0 < h := hH.trans_le h1
    refine (e2 X hX h a h1 h2 h3 h4).trans ?_
    change (4 * √(2 * (10 * s * (lev (log n) β s * (β * s ^ (-(1/6) : ℝ))))) +
      16 * √(2 * (8 * log n * (s / log n) * (lev (log n) β s * (β * s ^ (-(1/6) : ℝ)))))) /
        (n * √h) + (8 * (10 * s) + 32 * (8 * log n * (s / log n))) * lev (log n) β s / n +
        (2 + 4 * (s / log n)) / (n ^ 3 * h) ≤ _
    have l0 := lev_nonneg (log n) β s
    have l1 := sqrt_lev (c := 4) (by norm_num) hL hs β0 βL
    have l2 := lev_top hL hs β0 βL
    have r1 : √(2 * (10 * s * (lev (log n) β s * (β * s ^ (-(1/6) : ℝ))))) ≤
        2 * 4 * (β * √(log n)) := by
      refine (sqrt_le_sqrt ?_).trans l1
      gcongr; norm_num
    have r2 : √(2 * (8 * log n * (s / log n) * (lev (log n) β s * (β * s ^ (-(1/6) : ℝ))))) ≤
        2 * 4 * (β * √(log n)) := by
      refine (sqrt_le_sqrt ?_).trans l1
      rw [show 8 * log n * (s / log n) = 8 * s by field_simp]
      gcongr; norm_num
    refine add_le_add (add_le_add ?_ ?_) ?_
    · gcongr; linarith
    · refine div_le_div_of_nonneg_right ?_ hn0.le
      rw [show 8 * (10 * s) + 32 * (8 * log n * (s / log n)) = 336 * s by field_simp; norm_num]
      linarith
    · rw [hsr]; gcongr; linarith

end OracleCount.RegularSecond
