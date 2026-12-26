module

public import RegularSecond.Noise.GridCov

/-! # Limits of the covariances near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' s : ℝ → ℝ} {F A C v : ℝ} {K : ℕ} {a : ℕ → ℝ} {M : ℕ → ℝ}

/-- Large n and two numbers of bins near M(n), far from each other. -/
def farSet (M : ℕ → ℝ) (T : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | T ≤ p.1 ∧ T * |(p.2.1:ℝ) - M p.1| ≤ M p.1 ∧ T * |(p.2.2:ℝ) - M p.1| ≤ M p.1 ∧
    (T:ℝ) ≤ |(p.2.1:ℝ) - p.2.2|}
def farF (M : ℕ → ℝ) : Filter (ℕ × ℕ × ℕ) := ⨅ T : ℕ, 𝓟 (farSet M T)

/-- Large n and one number of bins near M(n). -/
def nearSet (M : ℕ → ℝ) (T : ℕ) : Set (ℕ × ℕ) := {p | T ≤ p.1 ∧ T * |(p.2:ℝ) - M p.1| ≤ M p.1}
def nearF (M : ℕ → ℝ) : Filter (ℕ × ℕ) := ⨅ T : ℕ, 𝓟 (nearSet M T)

instance : (farF M).IsCountablyGenerated := by unfold farF; infer_instance
instance : (nearF M).IsCountablyGenerated := by unfold nearF; infer_instance

theorem farF_basis (M : ℕ → ℝ) : (farF M).HasBasis (fun _ : ℕ => True) (farSet M) := by
  refine hasBasis_iInf_principal (directed_of_isDirected_le fun T T' h p hp => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have h' : (T:ℝ) ≤ T' := by exact_mod_cast h
  exact ⟨h.trans h1, (by gcongr : (T:ℝ) * _ ≤ T' * _).trans h2,
    (by gcongr : (T:ℝ) * _ ≤ T' * _).trans h3, h'.trans h4⟩

theorem nearF_basis (M : ℕ → ℝ) : (nearF M).HasBasis (fun _ : ℕ => True) (nearSet M) := by
  refine hasBasis_iInf_principal (directed_of_isDirected_le fun T T' h p hp => ?_)
  obtain ⟨h1, h2⟩ := hp
  exact ⟨h.trans h1, (by gcongr : (T:ℝ) * _ ≤ T' * _).trans h2⟩

theorem nearF_n (M : ℕ → ℝ) : Tendsto (fun p : ℕ × ℕ => p.1) (nearF M) atTop :=
  tendsto_atTop.mpr fun T =>
    mem_of_superset ((nearF_basis M).mem_of_mem (i := T) trivial) fun _ hp => hp.1

/-- In the limit m/M(n) is 1. -/
theorem nearF_ratio (hM : ∀ᶠ n in atTop, 0 < M n) :
    Tendsto (fun p : ℕ × ℕ => (p.2:ℝ) / M p.1) (nearF M) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (1 / ε)
  have hT0 : (0:ℝ) < T := (by positivity : (0:ℝ) < 1 / ε).trans hT
  filter_upwards [(nearF_basis M).mem_of_mem (i := T) trivial, (nearF_n M).eventually hM] with p hp h0
  rw [Real.dist_eq, div_sub_one h0.ne', abs_div, abs_of_pos h0, div_lt_iff₀ h0]
  have h1 : 1 < ε * T := by rwa [div_lt_iff₀ hε, mul_comm] at hT
  have h2 := hp.2
  have h3 : T * |(p.2:ℝ) - M p.1| < T * (ε * M p.1) := by nlinarith
  exact lt_of_mul_lt_mul_left h3 hT0.le

theorem farF_fst (M : ℕ → ℝ) : Tendsto (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)) (farF M) (nearF M) :=
  (nearF_basis M).tendsto_right_iff.mpr fun T _ =>
    mem_of_superset ((farF_basis M).mem_of_mem (i := T) trivial) fun _ hp => ⟨hp.1, hp.2.1⟩

theorem farF_snd (M : ℕ → ℝ) : Tendsto (fun p : ℕ × ℕ × ℕ => (p.1, p.2.2)) (farF M) (nearF M) :=
  (nearF_basis M).tendsto_right_iff.mpr fun T _ =>
    mem_of_superset ((farF_basis M).mem_of_mem (i := T) trivial) fun _ hp => ⟨hp.1, hp.2.2.1⟩

theorem nearF_m (hM : Tendsto M atTop atTop) : Tendsto (fun p : ℕ × ℕ => p.2) (nearF M) atTop := by
  have h1 := (nearF_ratio (hM.eventually_gt_atTop 0)).pos_mul_atTop one_pos (hM.comp (nearF_n M))
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine h1.congr' ?_
  filter_upwards [(nearF_n M).eventually (hM.eventually_gt_atTop 0)] with p hp
  exact div_mul_cancel₀ _ hp.ne'

theorem farF_free (hM : Tendsto M atTop atTop) :
    Free (farF M) (fun p => (p.2.1 : ℤ)) (fun p => (p.2.2 : ℤ)) := by
  have hm := (nearF_m hM).comp (farF_fst M)
  have hm' := (nearF_m hM).comp (farF_snd M)
  refine ⟨?_, ?_, fun c d hcd e => ?_⟩
  · filter_upwards [hm.eventually_ge_atTop 1] with p hp
    simp only [Function.comp] at hp; omega
  · filter_upwards [hm'.eventually_ge_atTop 1] with p hp
    simp only [Function.comp] at hp; omega
  by_cases h : c + d = 0
  · obtain rfl : c = -d := by omega
    have hd : d ≠ 0 := by rcases hcd with h | h <;> omega
    filter_upwards [(farF_basis M).mem_of_mem (i := e.natAbs + 1) trivial] with p hp he
    have h1 := hp.2.2.2
    have h2 : ((e.natAbs + 1 : ℕ) : ℤ) ≤ |(p.2.1:ℤ) - p.2.2| :=
      (Int.cast_le (R := ℝ)).mp (by push_cast [Nat.cast_natAbs] at h1 ⊢; exact h1)
    have h3 : |d| * |(p.2.1:ℤ) - p.2.2| = |e| := by
      rw [← abs_mul, ← he, ← abs_neg]; congr 1; ring
    push_cast at h2
    nlinarith [Int.one_le_abs hd, abs_nonneg ((p.2.1:ℤ) - p.2.2)]
  · have hpos := hM.eventually_gt_atTop 0
    have h1 : Tendsto (fun p : ℕ × ℕ × ℕ => |c * ((p.2.1:ℝ) / M p.1) + d * ((p.2.2:ℝ) / M p.1)|)
        (farF M) (𝓝 |(c:ℝ) * 1 + d * 1|) :=
      ((((nearF_ratio hpos).comp (farF_fst M)).const_mul (c:ℝ)).add
        (((nearF_ratio hpos).comp (farF_snd M)).const_mul (d:ℝ))).abs
    have h2 : 0 < |(c:ℝ) * 1 + d * 1| := by
      rw [abs_pos, mul_one, mul_one]; exact_mod_cast h
    have hn := (nearF_n M).comp (farF_fst M)
    have h3 := h1.pos_mul_atTop h2 (hM.comp hn)
    filter_upwards [h3.eventually_gt_atTop |(e:ℝ)|, hn.eventually hpos] with p hp h0 he
    refine hp.ne' ?_
    simp only [Function.comp] at h0 ⊢
    rw [← abs_of_pos h0, abs_of_pos h0, ← abs_of_pos h0, ← abs_mul, abs_of_pos h0]
    rw [show (c * ((p.2.1:ℝ) / M p.1) + d * ((p.2.2:ℝ) / M p.1)) * M p.1 =
      c * p.2.1 + d * p.2.2 by field_simp]
    rw [← he]; push_cast; rfl

/-- The part of the covariance that matters, over $M/n^2$. -/
def covN (K : ℕ) (a : ℕ → ℝ) (v : ℝ) (f : ℝ → ℝ) (M : ℕ → ℝ) (n m m' : ℕ) : ℝ :=
  (2 * m' / n ^ 2 * quadJ K a f m m' + v ^ 2 / (n * m * m') * linJ f m m') / (M n / n ^ 2)

/-- For a scale with $6M^3=An$. -/
theorem covN_eq (hA : 0 < A) (hM : ∀ n, 6 * M n ^ 3 = A * n) {n m m' : ℕ} (h0 : 0 < M n)
    (hm : 0 < m) (hm' : 0 < m') : covN K a v f M n m m' =
      2 * (m' / M n) * quadJ K a f m m' + 6 * v ^ 2 / A * (m / M n)⁻¹ * (m' / M n)⁻¹ * linJ f m m' := by
  have hn : (n:ℝ) = 6 * M n ^ 3 / A := by rw [hM]; field_simp
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have h1 : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : (0:ℝ) < m' := by exact_mod_cast hm'
  have e : v ^ 2 / (n * m * m') / (M n / n ^ 2) = 6 * v ^ 2 / A * (m / M n)⁻¹ * (m' / M n)⁻¹ := by
    have : v ^ 2 / (n * m * m') / (M n / n ^ 2) = v ^ 2 * n / (m * m' * M n) := by field_simp
    rw [this, hn]; field_simp
  rw [covN, add_div, mul_div_right_comm, mul_div_right_comm (v ^ 2 / (n * m * m')), e]
  congr 2
  field_simp

theorem cov_far (ha : ∀ l, K < l → a l = 0) (hs : Slope s A C) (hp : Prim f s) (hf : Flat f F)
    (hA : 0 < A) (hM : ∀ n, 6 * M n ^ 3 = A * n) (hM' : Tendsto M atTop atTop) :
    Tendsto (fun p : ℕ × ℕ × ℕ => covN K a v f M p.1 p.2.1 p.2.2) (farF M)
      (𝓝 (2 * ((∫ x in (0:ℝ)..1, f x ^ 2) * farLimit K a))) := by
  have hpos := hM'.eventually_gt_atTop 0
  have hm := (nearF_m hM').comp (farF_fst M)
  have hm' := (nearF_m hM').comp (farF_snd M)
  have r1 := (nearF_ratio hpos).comp (farF_fst M)
  have r2 := (nearF_ratio hpos).comp (farF_snd M)
  have hn := (nearF_n M).comp (farF_fst M)
  have r : Tendsto (fun p : ℕ × ℕ × ℕ => (p.2.2:ℝ) / p.2.1) (farF M) (𝓝 1) := by
    have h := r2.div r1 one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually hpos] with p h0
    simp only [Function.comp, Pi.div_apply] at h0 ⊢
    field_simp
  have h1 := quadJ_far ha hf (hp.continuousOn hs.toSlopeL2) hm hm' r (farF_free hM')
  have h2 := linJ_far hs hp hf hm hm' (farF_free hM')
  have h3 := ((r2.const_mul 2).mul h1).add
    ((((r1.inv₀ one_ne_zero).const_mul (6 * v ^ 2 / A)).mul (r2.inv₀ one_ne_zero)).mul h2)
  convert! h3.congr' ?_ using 1
  · simp
  filter_upwards [hn.eventually hpos, hm.eventually_ge_atTop 1, hm'.eventually_ge_atTop 1]
    with p a1 a2 a3
  exact (covN_eq hA hM a1 a2 a3).symm

theorem cov_same (ha : ∀ l, K < l → a l = 0) (hs : Slope s A C) (hp : Prim f s) (hf : Flat f F)
    (hA : 0 < A) (hM : ∀ n, 6 * M n ^ 3 = A * n) (hM' : Tendsto M atTop atTop) :
    Tendsto (fun p : ℕ × ℕ => covN K a v f M p.1 p.2 p.2) (nearF M)
      (𝓝 (2 * ((∫ x in (0:ℝ)..1, f x ^ 2) * sameLimit K a) +
        v ^ 2 / (2 * A) * ∫ x in (0:ℝ)..1, s x ^ 2 * f x)) := by
  have hpos := hM'.eventually_gt_atTop 0
  have hm := nearF_m hM'
  have r1 := nearF_ratio hpos
  have h1 := quadJ_same ha hf (hp.continuousOn hs.toSlopeL2) hm
  have h2 := linJ_same hs hp hf hm
  have h3 := ((r1.const_mul 2).mul h1).add
    ((((r1.inv₀ one_ne_zero).const_mul (6 * v ^ 2 / A)).mul (r1.inv₀ one_ne_zero)).mul h2)
  convert! h3.congr' ?_ using 1
  · congr 1; field_simp; ring
  filter_upwards [(nearF_n M).eventually hpos, hm.eventually_ge_atTop 1] with p a1 a2
  exact (covN_eq hA hM a1 a2 a2).symm

end OracleCount.RegularSecond.Noise
