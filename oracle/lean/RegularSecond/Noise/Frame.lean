module

public import RegularSecond.Noise.Size

/-! # Bounds for the forms with projection, and their tails -/

open MeasureTheory Set Filter Real Matrix
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K n m m' M : ℕ} {a : ℕ → ℝ} {v : ℝ}

theorem frA_symm (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (n M m : ℕ) : (frA K a f n M m).IsSymm :=
  projA_symm (gridA_symm K a f n M m)

theorem frA_op (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) : ∃ C : ℝ, 0 < C ∧
    ∀ {n m M : ℕ}, 0 < n → 0 < m → 0 < M → m ∣ M → OpBound (gridA K a f n M m) (C / n) ∧
      OpBound (frA K a f n M m) (C / n) := by
  obtain ⟨F, hF, hb⟩ := flat hf
  have hB := coefB_nonneg K a
  refine ⟨coefB K a * (2 * K + 1) * F + 1, by positivity, fun {n m M} hn hm hM hd => ?_⟩
  have h := gridA_op ha hb hf.nonneg hm hM hd hn
  have h1 : OpBound (gridA K a f n M m) ((coefB K a * (2 * K + 1) * F + 1) / n) := by
    refine ⟨by positivity, fun w => (h.2 w).trans ?_⟩
    have := h.1
    gcongr
    linarith
  exact ⟨h1, projA_op (rootPr_unit hf hM) (gridA_symm K a f n M m) h1⟩

/-- **Covariances of the forms for two numbers of bins.** -/
theorem frame_cov (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n m m' M : ℕ}, 0 < n → 0 < m → 0 < m' → 0 < M → m ∣ M → m' ∣ M → ∀ b : ℕ, 0 < b → b ≤ m →
    b ≤ m' → |gCov (frA K a f n M m) (frB v f n M m) (frA K a f n M m') (frB v f n M m') -
      (2 * m' / n ^ 2 * quadJ K a f m m' + v ^ 2 / (n * m * m') * linJ f m m')| ≤
      C * (1 / n ^ 2 + 1 / (n * M * b) + 1 / (n * b ^ 4)) := by
  obtain ⟨q, hq, hop⟩ := frA_op hf ha
  obtain ⟨L, hL, hlin⟩ := linJ_bound hf
  obtain ⟨B, hB, hbias⟩ := bias_bound hf
  refine ⟨6 * q ^ 2 + 3 * v ^ 2 * L + v ^ 2 * B ^ 2, by positivity,
    fun {n m m' M} hn hm hm' hM hd hd' b hb hbm hbm' => ?_⟩
  have a0 : (0:ℝ) < n := by exact_mod_cast hn
  have a1 : (0:ℝ) < m := by exact_mod_cast hm
  have a2 : (0:ℝ) < m' := by exact_mod_cast hm'
  have a3 : (0:ℝ) < M := by exact_mod_cast hM
  have a4 : (0:ℝ) < b := by exact_mod_cast hb
  have b1 : (b:ℝ) ≤ m := by exact_mod_cast hbm
  have b2 : (b:ℝ) ≤ m' := by exact_mod_cast hbm'
  have b3 : (b:ℝ) ≤ M := by exact_mod_cast hbm.trans (Nat.le_of_dvd hM hd)
  have hdot (m : ℕ) (hm : 0 < m) (hd : m ∣ M) (hbm : (b:ℝ) ≤ m) :
      |rootPr f M ⬝ᵥ (gridB v f n M m - gridB v f n M M)| ≤ |v| / √n * (B / b ^ 2) := by
    rw [root_dot hf hm hM hd, abs_mul, abs_div, abs_of_nonneg (sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨c1, c2⟩ := hbias m hm
    obtain ⟨c3, c4⟩ := hbias M hM
    have c5 : B / (m:ℝ) ^ 2 ≤ B / b ^ 2 := by gcongr
    have c6 : B / (M:ℝ) ^ 2 ≤ B / b ^ 2 := by gcongr
    rw [abs_le]; constructor <;> linarith
  have h1 := gCov_proj_close (rootPr_unit hf hM) (gridA_symm K a f n M m) (gridA_symm K a f n M m')
    (hop hn hm hM hd).1 (hop hn hm' hM hd').1 (hdot m hm hd b1) (hdot m' hm' hd' b2)
  rw [gCov_diff hf hn hm hm' hM hd hd'] at h1
  have h2 : |v ^ 2 / (n * M) * (linJ f M M / M - linJ f m M / m - linJ f M m' / m')| ≤
      3 * v ^ 2 * L * (1 / (n * M * b)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have d (x y m : ℝ) (hx : |x| ≤ L) (hm : (b:ℝ) ≤ m) : |x / m| ≤ L / b := by
      rw [abs_div, abs_of_pos (a4.trans_le hm)]; gcongr
    have d1 := d _ 0 _ (hlin M M hM hM) b3
    have d2 := d _ 0 _ (hlin m M hm hM) b1
    have d3 := d _ 0 _ (hlin M m' hM hm') b2
    have : |linJ f M M / M - linJ f m M / m - linJ f M m' / m'| ≤ 3 * (L / b) := by
      refine (abs_sub _ _).trans ?_
      linarith [abs_sub (linJ f M M / M) (linJ f m M / m)]
    calc _ ≤ v ^ 2 / (n * M) * (3 * (L / b)) := by gcongr
      _ = _ := by field_simp
  have h3 : 6 * (q / n) ^ 2 + (|v| / √n * (B / b ^ 2)) ^ 2 =
      6 * q ^ 2 * (1 / n ^ 2) + v ^ 2 * B ^ 2 * (1 / (n * b ^ 4)) := by
    rw [mul_pow, div_pow |v|, sq_sqrt a0.le, sq_abs]; field_simp
  rw [h3] at h1
  have t1 : (0:ℝ) ≤ 1 / n ^ 2 := by positivity
  have t2 : (0:ℝ) ≤ 1 / (n * M * b) := by positivity
  have t3 : (0:ℝ) ≤ 1 / (n * b ^ 4) := by positivity
  have p1 : 0 ≤ 6 * q ^ 2 := by positivity
  have p2 : 0 ≤ 3 * v ^ 2 * L := by positivity
  have p3 : 0 ≤ v ^ 2 * B ^ 2 := by positivity
  have h4 : 6 * q ^ 2 * (1 / n ^ 2) + 3 * v ^ 2 * L * (1 / (n * M * b)) +
      v ^ 2 * B ^ 2 * (1 / (n * b ^ 4)) ≤ (6 * q ^ 2 + 3 * v ^ 2 * L + v ^ 2 * B ^ 2) *
      (1 / n ^ 2 + 1 / (n * M * b) + 1 / (n * b ^ 4)) := by
    nlinarith [mul_nonneg p1 t2, mul_nonneg p1 t3, mul_nonneg p2 t1, mul_nonneg p2 t3,
      mul_nonneg p3 t1, mul_nonneg p3 t2]
  refine le_trans ?_ h4
  change |gCov (projA _ _) (projV _ _) (projA _ _) (projV _ _) - _| ≤ _
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem quadJ_diag (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) : ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, 0 < m → |quadJ K a f m m| ≤ C := by
  obtain ⟨F, hF, hb⟩ := flat hf
  have hB := coefB_nonneg K a
  refine ⟨coefB K a * (coefB K a * (2 * K + 1) * F) + 1, by positivity, fun m hm => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [quadJ_sum hb hm hm hm dvd_rfl dvd_rfl, abs_mul, abs_of_pos hm']
  have h1 : ∀ k ∈ Finset.range m, |∑ k' ∈ Finset.range m, coef K a m (k / (m / m)) (k' / (m / m)) *
      coef K a m (k / (m / m)) (k' / (m / m)) * pr f m k * pr f m k'| ≤
      pr f m k * (coefB K a * (coefB K a * (2 * K + 1) * F / m)) := by
    intro k _
    have hk := hf.pr_nonneg m k
    have h2 := band_sum ha hb hf.nonneg hm hm dvd_rfl (k / (m / m))
    rw [Fin.sum_univ_eq_sum_range fun k' =>
      |coef K a m (k / (m / m)) (k' / (m / m))| * pr f m k'] at h2
    calc _ ≤ ∑ k' ∈ Finset.range m, pr f m k * (coefB K a *
          (|coef K a m (k / (m / m)) (k' / (m / m))| * pr f m k')) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          have hk' := hf.pr_nonneg m k'
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hk']
          have := coef_le ha m (k / (m / m)) (k' / (m / m))
          calc _ ≤ coefB K a * |coef K a m (k / (m / m)) (k' / (m / m))| * pr f m k * pr f m k' := by
                gcongr
            _ = _ := by ring
      _ ≤ _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; gcongr
  have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  rw [← Finset.sum_mul, hf.sum_pr hm, one_mul] at h3
  calc _ ≤ m * (coefB K a * (coefB K a * (2 * K + 1) * F / m)) := by gcongr
    _ = coefB K a * (coefB K a * (2 * K + 1) * F) := by field_simp
    _ ≤ _ := by linarith

/-- The size of the variance. -/
def vSize (n m : ℕ) : ℝ := m / n ^ 2 + 1 / (n * m ^ 2)

theorem frame_var (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n m M : ℕ}, 0 < n → 0 < m → 0 < M → m ∣ M →
    gVar (frA K a f n M m) (frB v f n M m) ≤ C * vSize n m := by
  obtain ⟨C, hC, h⟩ := frame_cov hf ha v
  obtain ⟨L, hL, hlin⟩ := linJ_bound hf
  obtain ⟨Q, hQ, hq⟩ := quadJ_diag hf ha
  refine ⟨2 * Q + v ^ 2 * L + 2 * C, by positivity, fun {n m M} hn hm hM hd => ?_⟩
  have a0 : (0:ℝ) < n := by exact_mod_cast hn
  have a1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a3 : (0:ℝ) < M := by exact_mod_cast hM
  have hmM : (m:ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hd
  have h1 := (abs_le.mp (h hn hm hm hM hd hd m hm le_rfl le_rfl)).2
  have h2 : 2 * m / n ^ 2 * quadJ K a f m m ≤ 2 * Q * (m / n ^ 2) := by
    calc _ ≤ 2 * m / (n:ℝ) ^ 2 * Q := by gcongr; exact (le_abs_self _).trans (hq m hm)
      _ = _ := by ring
  have h3 : v ^ 2 / (n * m * m) * linJ f m m ≤ v ^ 2 * L * (1 / (n * m ^ 2)) := by
    calc _ ≤ v ^ 2 / ((n:ℝ) * m * m) * L := by gcongr; exact (le_abs_self _).trans (hlin m m hm hm)
      _ = _ := by field_simp
  have h4 : 1 / (n:ℝ) ^ 2 ≤ m / n ^ 2 := by gcongr
  have h5 : 1 / ((n:ℝ) * M * m) ≤ 1 / (n * m ^ 2) := by
    rw [mul_assoc]; gcongr; nlinarith
  have h6 : 1 / ((n:ℝ) * m ^ 4) ≤ 1 / (n * m ^ 2) := by
    gcongr
    norm_num
  have t1 : (0:ℝ) ≤ m / n ^ 2 := by positivity
  have t2 : (0:ℝ) ≤ 1 / (n * m ^ 2) := by positivity
  have h7 : C * (1 / (n:ℝ) ^ 2 + 1 / (n * M * m) + 1 / (n * m ^ 4)) ≤
      C * (m / n ^ 2 + 1 / (n * m ^ 2) + 1 / (n * m ^ 2)) := by gcongr
  have p : 0 ≤ v ^ 2 * L := by positivity
  rw [gVar, vSize]
  nlinarith [mul_nonneg hQ.le t2, mul_nonneg p t1, mul_nonneg hC.le t1, mul_nonneg hC.le t2]

/-- Exponential tail for one form. -/
theorem gauss_tail {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ} (hA : A.IsSymm) {q V : ℝ}
    (hq : OpBound A q) (b : κ → ℝ) (hV : 0 < V) (h8 : 8 * q ≤ √V) (hv : gVar A b ≤ V) (s : ℝ) :
    (normalLaw κ).real {w | s * √V ≤ |gForm A b w|} ≤ 2 * exp (1 - s) := by
  have hs : 0 < √V := sqrt_pos.mpr hV
  have one {A : Matrix κ κ ℝ} (hA : A.IsSymm) (hq : OpBound A q) (b : κ → ℝ) (hv : gVar A b ≤ V) :
      (normalLaw κ).real {w | s * √V ≤ gForm A b w} ≤ exp (1 - s) := by
    have h0 : 0 ≤ (√V)⁻¹ := by positivity
    have hθ : (√V)⁻¹ * q ≤ 1 / 8 := by rw [inv_mul_le_iff₀ hs]; linarith
    have h1 := (Maxima.mgf_form hA hq b h0 hθ).2
    have h2 : (√V)⁻¹ ^ 2 / 2 * gVar A b * (1 + 8 * ((√V)⁻¹ * q)) ≤ 1 := by
      rw [inv_pow, sq_sqrt hV.le]
      have a1 : 0 ≤ (√V)⁻¹ * q := mul_nonneg h0 hq.1
      calc _ ≤ V⁻¹ / 2 * V * 2 := by gcongr; linarith
        _ = 1 := by field_simp
    refine (Maxima.upper_tail h0 (Maxima.mgf_form_integrable hA hq b h0 hθ)
      (h1.trans (exp_le_exp.mpr h2))).trans_eq ?_
    congr 1; field_simp
  have hn : gVar (-A) (-b) = gVar A b := by simp [gVar, gCov]
  have h1 := one hA hq b hv
  have h2 := one (A := -A) hA.neg (by simpa using Maxima.opBound_smul hq (-1)) (-b) (hn.trans_le hv)
  have h3 (w : κ → ℝ) : gForm (-A) (-b) w = -gForm A b w := by
    have := Maxima.gForm_smul (-1) A b w; simpa using this
  refine (measureReal_mono (s₂ := {w | s * √V ≤ gForm A b w} ∪ {w | s * √V ≤ gForm (-A) (-b) w})
    fun w hw => ?_).trans ((measureReal_union_le _ _).trans (by linarith))
  rcases le_abs.mp hw.out with h | h
  · exact .inl h
  · exact .inr (by rw [mem_ofPred_eq, h3]; exact h)

/-- Tail of a local form in the Gaussian model. -/
theorem frame_tail (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n m M : ℕ}, 0 < n → 0 < m → 0 < M → m ∣ M → ∀ s : ℝ, (normalLaw (Fin M)).real
      {w | s * (C * √(vSize n m)) ≤ |gForm (frA K a f n M m) (frB v f n M m) w|} ≤
        2 * exp (1 - s) := by
  obtain ⟨C, hC, h⟩ := frame_var hf ha v
  obtain ⟨q, hq, hop⟩ := frA_op hf ha
  refine ⟨√C + 8 * q, by positivity, fun {n m M} hn hm hM hd s => ?_⟩
  have a0 : (0:ℝ) < n := by exact_mod_cast hn
  have a1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < vSize n m := by unfold vSize; positivity
  have e : (√C + 8 * q) * √(vSize n m) = √((√C + 8 * q) ^ 2 * vSize n m) := by
    rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have h1 : 1 / n ≤ √(vSize n m) := by
    refine le_sqrt_of_sq_le ?_
    rw [vSize, div_pow, one_pow]
    have : (1:ℝ) / n ^ 2 ≤ m / n ^ 2 := by gcongr
    linarith [(by positivity : (0:ℝ) ≤ 1 / (n * m ^ 2))]
  rw [e]
  refine gauss_tail (frA_symm K a f n M m) (hop hn hm hM hd).2 _ (by positivity) ?_ ?_ s
  · rw [← e]
    calc 8 * (q / n) = 8 * q * (1 / n) := by ring
      _ ≤ (√C + 8 * q) * √(vSize n m) := by gcongr; linarith [sqrt_nonneg C]
  · refine (h hn hm hM hd).trans ?_
    gcongr
    calc C = √C ^ 2 := (sq_sqrt hC.le).symm
      _ ≤ _ := by gcongr; linarith

end OracleCount.RegularSecond.Noise
