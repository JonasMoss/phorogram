import Histogram

/-! Deterministic partitions. The number of cells, their largest width and
the local derivative energies are separate quantities. -/
namespace Phorograms.Histogram
open MeasureTheory ProbabilityTheory intervalIntegral
noncomputable section

structure Grid where
  m : ℕ
  t : ℕ → ℝ
  first : t 0 = 0
  last : t m = 1
  ends : ∀ j < m, 0 ≤ t j ∧ t j < t (j+1) ∧ t (j+1) ≤ 1

namespace Grid
variable (P : Grid) {f d : ℝ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {X : Fin n → Ω → ℝ}

def width (j : ℕ) := P.t (j+1) - P.t j
def mass (f : ℝ → ℝ) (j : ℕ) := ∫ x in P.t j..P.t (j+1), f x
def bias (f : ℝ → ℝ) (j : ℕ) :=
  loss f (P.t j) (P.t (j+1)) (P.mass f j / P.width j)
def error (X : Fin n → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :=
  ∑ j ∈ Finset.range P.m, cellLoss X f (P.t j) (P.t (j+1)) ω

lemma pos {j : ℕ} (hj : j < P.m) : 0 < P.width j := sub_pos.mpr (P.ends j hj).2.1

lemma total (hf : IntervalIntegrable f volume 0 1) :
    ∑ j ∈ Finset.range P.m, P.mass f j = ∫ x in (0:ℝ)..1, f x := by
  unfold mass
  rw [sum_integral_adjacent_intervals (a := P.t) (f := f) (fun j hj =>
    subint hf (P.ends j hj).1 (P.ends j hj).2.1.le (P.ends j hj).2.2), P.first, P.last]

lemma widths : ∑ j ∈ Finset.range P.m, P.width j = 1 := by
  unfold width
  rw [Finset.sum_range_sub, P.last, P.first, sub_zero]

/-- Exact finite-sample identity without smoothness or boundedness. -/
theorem exact_mise (hn : 0 < n) (S : Sample μ X f)
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1) :
    Integrable (P.error X f) μ ∧
    μ[P.error X f] = ∑ j ∈ Finset.range P.m,
      (P.bias f j + (P.mass f j - (P.mass f j)^2) / n / P.width j) := by
  have loc (j : ℕ) (hj : j < P.m) :
      Integrable (cellLoss X f (P.t j) (P.t (j+1))) μ ∧
      μ[cellLoss X f (P.t j) (P.t (j+1))] =
        P.bias f j + (P.mass f j - (P.mass f j)^2) / n / P.width j := by
    obtain ⟨ha,hab,hb⟩ := P.ends j hj
    obtain ⟨hint,hvar⟩ := freq_error_exact hn S.measurable S.indep
      (fun i => S.law i _ _ ha hab hb)
    have eq : cellLoss X f (P.t j) (P.t (j+1)) = fun ω =>
        P.bias f j + (freq X (P.t j) (P.t (j+1)) ω - P.mass f j)^2 / P.width j :=
      funext fun _ => centered hab (subint hf ha hab.le hb) (subint hf2 ha hab.le hb) _
    rw [eq]
    refine ⟨(integrable_const _).add (hint.div_const _), ?_⟩
    unfold mass
    rw [MeasureTheory.integral_add (integrable_const _) (hint.div_const _),
      MeasureTheory.integral_div, MeasureTheory.integral_const, probReal_univ, one_smul, hvar]
  unfold error
  refine ⟨integrable_finsetSum _ (fun j hj => (loc j (Finset.mem_range.mp hj)).1), ?_⟩
  rw [integral_finsetSum _ (fun j hj => (loc j (Finset.mem_range.mp hj)).1)]
  exact Finset.sum_congr rfl fun j hj => (loc j (Finset.mem_range.mp hj)).2

theorem uniform_risk (hn : 0 < n) (S : Sample μ X (fun _ => 1)) :
    μ[P.error X (fun _ => 1)] = ((P.m : ℝ)-1) / n := by
  rw [(P.exact_mise hn S intervalIntegrable_const (by simp)).2]
  have eq (j : ℕ) (hj : j < P.m) :
      P.bias (fun _ => 1) j +
      (P.mass (fun _ => 1) j - P.mass (fun _ => 1) j ^ 2) / n / P.width j =
      (1 - P.width j) / n := by
    have hw := P.pos hj
    have he : P.mass (fun _ => 1) j = P.width j := by simp [mass, width]
    unfold bias
    rw [he, div_self hw.ne']
    simp only [loss, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, intervalIntegral.integral_zero, zero_add]
    have hn' : (0:ℝ) < n := by positivity
    field_simp

  rw [Finset.sum_congr rfl (fun j hj => eq j (Finset.mem_range.mp hj)),
    ← Finset.sum_div, Finset.sum_sub_distrib, P.widths]
  simp

theorem local_bound (hn : 0 < n) (D : Density f d) (S : Sample μ X f) :
    μ[P.error X f] ≤ ∑ j ∈ Finset.range P.m,
      (P.width j ^ 2 * P.mass (fun x => d x ^ 2) j + P.mass f j / n / P.width j) := by
  rw [(P.exact_mise hn S D.hf D.hf2).2]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨ha,hab,hb⟩ := P.ends j (Finset.mem_range.mp hj)
  apply add_le_add
  · exact cell_bias hab (subint D.hf ha hab.le hb) (subint D.hf2 ha hab.le hb)
      (subint D.hd ha hab.le hb) (subint D.hd2 ha hab.le hb)
      (fun x hx => D.inc _ x ha hx.1 (hx.2.trans hb))
  · exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity))
      (P.pos (Finset.mem_range.mp hj)).le


theorem mesh_bound (hn : 0 < n) (D : Density f d) (S : Sample μ X f)
    {h M : ℝ} (mesh : ∀ j < P.m, P.width j ≤ h)
    (bound : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ M) :
    μ[P.error X f] ≤ h^2 * (∫ x in (0:ℝ)..1, d x ^ 2) + M * (P.m / (n:ℝ)) := by
  apply (P.local_bound hn D S).trans
  calc
    _ ≤ ∑ j ∈ Finset.range P.m, (h^2 * P.mass (fun x => d x ^ 2) j + M / n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨ha,hab,hb⟩ := P.ends j hj'
      have hw := P.pos hj'
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (mesh j hj') 2)
          (integral_nonneg hab.le fun _ _ => sq_nonneg _)
      · have hmass := integral_mono_on hab.le (subint D.hf ha hab.le hb)
          (intervalIntegrable_const (c := M))
          (fun x hx => bound x ⟨ha.trans hx.1, hx.2.trans hb⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmass
        apply (div_le_iff₀ hw).mpr
        apply (div_le_div_of_nonneg_right hmass (by positivity : (0:ℝ) ≤ n)).trans
        unfold width
        exact le_of_eq (by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.total D.hd2,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- A single long interval gives a lower bound even after fitting the data. -/
lemma line_loss (a b c : ℝ) (hab : a < b) :
    (b-a)^3 / 3 ≤ loss (fun x => 2*x) a b c := by
  have hf : IntervalIntegrable (fun x => 2*x) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => 2*x).intervalIntegrable a b
  have hf2 : IntervalIntegrable (fun x => (2*x)^2) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => (2*x)^2).intervalIntegrable a b
  rw [loss_expand hf hf2]
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (c-a-b))]

theorem line_lower (hn : 0 < n) (S : Sample μ X (fun x => 2*x)) (j : ℕ) (hj : j < P.m) :
    P.width j ^ 3 / 3 ≤ μ[P.error X (fun x => 2*x)] := by
  have h := (P.exact_mise hn S
    ((by fun_prop : Continuous fun x : ℝ => 2*x).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ => (2*x)^2).intervalIntegrable 0 1)).1
  have lo (ω : Ω) : P.width j ^ 3 / 3 ≤ P.error X (fun x => 2*x) ω := by
    apply le_trans (line_loss _ _ (freq X (P.t j) (P.t (j+1)) ω / P.width j)
      (P.ends j hj).2.1)
    unfold error
    exact Finset.single_le_sum (f := fun i => cellLoss X (fun x => 2*x) (P.t i) (P.t (i+1)) ω)
      (fun i hi => integral_nonneg (P.ends i (Finset.mem_range.mp hi)).2.1.le
        (fun _ _ => sq_nonneg _)) (Finset.mem_range.mpr hj)
  simpa using integral_mono (integrable_const _) h lo

open Filter Topology

lemma bounded (D : Density f d) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ M := by
  let E := ∫ t in (0:ℝ)..1, d t ^ 2
  refine ⟨f 0 + E + 1, ?_⟩
  intro x hx
  have hsq := int_sq hx.1 (subint D.hd le_rfl hx.1 hx.2)
    (subint D.hd2 le_rfl hx.1 hx.2)
  rw [← D.inc _ _ le_rfl hx.1 hx.2] at hsq
  have ht : (f x - f 0)^2 ≤ 1 * E :=
    hsq.trans (mul_le_mul (by linarith [hx.2])
      (integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) D.hd2)
      (integral_nonneg hx.1 fun _ _ => sq_nonneg _) zero_le_one)
  nlinarith [sq_nonneg (f x - f 0 - 1)]

/-- The sample size runs through n+1. No lower bound on widths is assumed. -/
theorem consistent (D : Density f d) (G : ℕ → Grid)
    (Y : (n : ℕ) → Fin (n+1) → Ω → ℝ) (S : ∀ n, Sample μ (Y n) f)
    (h : ℕ → ℝ) (mesh : ∀ n j, j < (G n).m → (G n).width j ≤ h n)
    (shrink : Tendsto h atTop (𝓝 0))
    (sublinear : Tendsto (fun n => ((G n).m : ℝ) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => μ[(G n).error (Y n) f]) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := bounded D
  have hu := ((shrink.pow 2).mul_const (∫ x in (0:ℝ)..1, d x ^ 2)).add
    (sublinear.const_mul M)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    apply MeasureTheory.integral_nonneg
    intro ω
    exact Finset.sum_nonneg fun j hj =>
      intervalIntegral.integral_nonneg ((G n).ends j (Finset.mem_range.mp hj)).2.1.le
        (fun _ _ => sq_nonneg _)
  · exact fun n => (G n).mesh_bound (Nat.succ_pos n) D (S n) (mesh n) hM

/-- Sufficient mesh control for the usual histogram rate on irregular grids. -/
theorem irregular_rate (hn : 0 < n) (D : Density f d) (S : Sample μ X f)
    {C M : ℝ} (hM : 0 ≤ M) (count : P.m = cells n 2)
    (mesh : ∀ j < P.m, P.width j ≤ C / P.m)
    (bound : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ M) :
    μ[P.error X f] ≤ (C^2 * (∫ x in (0:ℝ)..1, d x ^ 2) + 2*M) *
      (n : ℝ) ^ ((-2:ℝ)/3) := by
  have ha : 0 ≤ ∫ x in (0:ℝ)..1, d x ^ 2 :=
    integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hb : (1:ℝ) ≤ n := by exact_mod_cast hn
  let A := C^2 * (∫ x in (0:ℝ)..1, d x ^ 2)
  have hg := grid_rate (show 0 ≤ A from mul_nonneg (sq_nonneg C) ha) hM hb
    (show (0:ℝ) < 2 by norm_num) (fun m => envelope A M n 2 m) (fun _ _ => le_rfl)
  apply (P.mesh_bound hn D S mesh bound).trans
  rw [count]
  norm_num [envelope, Real.rpow_neg (by positivity : 0 ≤ (cells n 2 : ℝ)),
    Real.rpow_two, A] at hg ⊢
  convert hg using 1
  ring
/-- Convergence at just the uniform and linear test densities forces the
two design conditions. The two experiments can use different laws. -/
theorem necessary {ν : Measure Ω} [IsProbabilityMeasure ν]
    (G : ℕ → Grid) (U L : (n : ℕ) → Fin (n+1) → Ω → ℝ)
    (su : ∀ n, Sample μ (U n) (fun _ => 1))
    (sl : ∀ n, Sample ν (L n) (fun x => 2*x))
    (hu : Tendsto (fun n => μ[(G n).error (U n) (fun _ => 1)]) atTop (𝓝 0))
    (hl : Tendsto (fun n => ν[(G n).error (L n) (fun x => 2*x)]) atTop (𝓝 0)) :
    Tendsto (fun n => ((G n).m : ℝ) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < (G n).m, (G n).width j < ε := by
  constructor
  · have hz : Tendsto (fun n : ℕ => (1:ℝ) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have ht := hu.add hz
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards with n
    rw [(G n).uniform_risk (Nat.succ_pos n) (su n), ← add_div, sub_add_cancel]
  · intro ε hε
    filter_upwards [hl.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε^3/3))]
      with n h j hj
    by_contra! he
    have hp := pow_le_pow_left₀ hε.le he 3
    have hb := (G n).line_lower (Nat.succ_pos n) (sl n) j hj
    exact (not_lt_of_ge ((div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 3)).trans hb)) h
end Grid
end
end Phorograms.Histogram
