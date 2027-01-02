import NoLog.Hist.Loss

/-! # A histogram with the rate n^(-2/3)

Any tree with the largest sum of gain minus fee has the rate n^(-2/3) for the densities with V_p(f²) ≤ W, p > 2/3. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace NoLog
open OracleCount SampleTree Survey OracleCount.PrunedTree
open TailCounts (hits)

variable {n : ℕ} {f : ℝ → ℝ}

lemma mean_number (h : SqDens f) (hn : 1 ≤ n) :
    Bd (fun X : Sample n => (number X [] : ℝ) / n) ∧ ∫ X : Sample n, (number X [] : ℝ) / n ∂samples f n = 1 := by
  have := h.prob
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have mA : MeasurableSet (lo []) := measurableSet_Ico
  have mB : MeasurableSet (hi []) := measurableSet_Ico
  have bA := bd_hits (n := n) mA; have bB := bd_hits (n := n) mB
  have e : (fun X : Sample n => (number X [] : ℝ) / n) = fun X => 1/n * (hits X (lo []) + hits X (hi [])) := by
    funext X; rw [number_eq]; ring
  refine ⟨by rw [e]; exact (bA.add bB).smul _, ?_⟩
  have h1 := (h.masses []).1
  rw [height_nil, h.mass] at h1
  rw [e, integral_const_mul]
  have h2 : ∫ X : Sample n, (hits X (lo []) + hits X (hi [])) ∂samples f n = n * 1 := by
    have h3 : ∫ X : Sample n, (hits X (lo []) + hits X (hi [])) ∂sampleLaw n (law (Icc 0 1) f) = n * 1 := by
      rw [integral_add (bA.integrable _) (bB.integrable _), integral_hits _ mA, integral_hits _ mB, ← mul_add, h1]; simp [len]
    exact h3
  rw [h2]; field_simp

open Classical in
/-- **The mean loss** of a best tree, against any tree U whose intervals have a mean count of at least 1. -/
theorem mean_loss (h : SqDens f) (hn : 1 ≤ n) {U : Finset Node} (hU : Rooted U) (hU1 : ∀ I ∈ U, 1 ≤ n * len I * height f I)
    {T : Sample n → Finset (ℕ × ℕ)} (hT : ∀ X, IsTree n (T X)) {s : Sample n → ℕ × ℕ → ℝ}
    (hs : ∀ X I, s X (place I) = len I * (raw X I ^ 2 - fee X I))
    (hb : ∀ X S, IsTree n S → ∑ i ∈ S, s X i ≤ ∑ i ∈ T X, s X i) :
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (treeBins (T X)) x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (∑ I ∈ words (depth n), len I * ((if I ∈ U then
        31 * price (base n I) (n * len I * height f I) * (height f I / (n * len I)) else 4 * step I f ^ 2) +
          5 * unpaid f n I) + res (depth n) f) := by
  have := h.prob
  have hP : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  set F : Node → Sample n → ℝ := fun I X =>
    (if I ∈ U then 2 * fee X I + 2 * (raw X I - step I f)^2 else 4 * step I f ^ 2) + 5 * extra f X I with hF
  have bF1 : ∀ I, Bd fun X : Sample n =>
      if I ∈ U then 2 * fee X I + 2 * (raw X I - step I f)^2 else 4 * step I f ^ 2 := fun I => by
    obtain ⟨⟨b1, b2, -⟩, -⟩ := node_means h hn I rfl
    split_ifs
    · exact (b1.smul 2).add (b2.smul 2)
    · exact .const _
  have bF2 : ∀ I, Bd fun X : Sample n => 5 * extra f X I := fun I => (node_means h hn I rfl).1.2.2.smul 5
  have bF : ∀ I, Bd (F I) := fun I => (bF1 I).add (bF2 I)
  obtain ⟨bN, eN⟩ := mean_number h hn
  have b0 : Bd fun X : Sample n => 1 - (number X [] : ℝ)/n := (Bd.const 1).sub bN
  have bS : Bd fun X : Sample n => ∑ I ∈ words (depth n), len I * F I X := Bd.sum _ fun I => (bF I).smul _
  have bG := (b0.add bS).add (.const (res (depth n) f))
  have h1 : ∀ X : Sample n, ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (treeBins (T X)) x - f x)^2) =
      ENNReal.ofReal (avg fun x => (hist X (treeBins (T X)) x - f x)^2) := fun X => by
    have h2 : MemLp (hist X (treeBins (T X))) 2 SampleTree.unit := by
      rw [SampleTree.unit, unit_eq, hist_eq]; exact GeneralPilot.histogram_memLp X _
    exact (ofReal_integral_eq_lintegral_ofReal (h2.sub h.two.2).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm
  simp only [h1]
  have h3 := fun X => loss_le hn h hU X (hT X) (hs X) (hb X)
  refine (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (h3 X)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (bG.integrable _) (ae_of_all _ fun X =>
    (avg_nonneg fun x => sq_nonneg _).trans (h3 X))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add ((b0.add bS).integrable _) (integrable_const _), integral_add (b0.integrable _) (bS.integrable _),
    integral_sub (integrable_const _) (bN.integrable _), eN, integral_finsetSum _ fun I _ => ((bF I).smul _).integrable _]
  simp only [integral_const, probReal_univ, one_smul, sub_self, zero_add]
  refine add_le_add_left (Finset.sum_le_sum fun I _ => ?_) _
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (len_pos I).le
  rw [hF, integral_add ((bF1 I).integrable _) ((bF2 I).integrable _), integral_const_mul]
  refine add_le_add_left ?_ _
  by_cases hI : I ∈ U
  · simp only [hI, ite_true]; exact (node_means h hn I rfl).2.1 (hU1 I hI)
  · simp [hI]

/-- **The rate.** Only disjoint dyadic intervals are used. -/
theorem hist_rate {p W : ℝ} (hp : 2/3 < p) (hW : 0 ≤ W) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, Dens f →
    (∀ S : Finset Node, (S : Set Node).Pairwise Apart → ∑ I ∈ S, rel (fun x => f x ^ 2) I ^ p * len I ≤ W) →
    ∀ (T : Sample n → Finset (ℕ × ℕ)) (s : Sample n → ℕ × ℕ → ℝ), (∀ X, IsTree n (T X)) →
    (∀ X I, s X (place I) = len I * (raw X I ^ 2 - fee X I)) →
    (∀ X S, IsTree n S → ∑ i ∈ S, s X i ≤ ∑ i ∈ T X, s X i) →
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (treeBins (T X)) x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  classical
  obtain ⟨C1, hC1, H1⟩ := cheap_rate hp hW
  obtain ⟨C2, hC2, H2⟩ := sum_rate hp hW
  refine ⟨C1 + 25 * C2 + (1+W)^2, by positivity, fun n hn f h hV T s hT hs hb => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hh := height_nonneg h.nonneg
  have y0 : ∀ I, 0 ≤ n * len I * height f I := fun I => by have := len_pos I; have := hh I; positivity
  obtain ⟨U, hU, h1⟩ := H1 n hn f h hV (depth n)
  -- cut only where at least one observation is expected
  set U1 := U.filter fun I => 1 ≤ n * len I * height f I with hU1
  have r1 : Rooted U1 := fun I c hI => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hI
    refine Finset.mem_filter.2 ⟨hU I c a1, a2.trans ?_⟩
    have b1 := len_pos I
    have b2 : height f (I ++ [c]) ≤ 2 * height f I := by
      have b3 := hh (I ++ [false]); have b4 := hh (I ++ [true])
      rw [(height_child h.two I).1] at b3; rw [(height_child h.two I).2] at b4
      cases c
      · rw [(height_child h.two I).1]; linarith
      · rw [(height_child h.two I).2]; linarith
    rw [len_child]
    calc n * (len I / 2) * height f (I ++ [c]) ≤ n * (len I / 2) * (2 * height f I) := by gcongr
      _ = _ := by ring
  refine (mean_loss h.sqDens hn r1 (fun I hI => (Finset.mem_filter.1 hI).2) hT hs hb).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the unpaid noise, and the steps where less than one observation is expected
  set v : Node → ℝ := fun I => ((if n * len I * height f I < 1 then 4 * step I f ^ 2 else 0) + 5 * unpaid f n I) / 25 with hv
  have hpaid : Paid f n v := fun I x θ hx hθ => by
    obtain ⟨-, -, k1, k2⟩ := node_means h.sqDens hn I hx
    have hθ : base n I = θ := hθ.symm
    rw [hθ] at k2
    have x0 : 0 ≤ x := hx ▸ y0 I
    have t0 := price_ge θ x
    have t1 : 192 * x ≤ price θ x * x := by gcongr
    have hm : (n * len I * step I f)^2 ≤ x^2 := by
      rw [hx, ← sq_abs, abs_mul, abs_of_nonneg (by have := len_pos I; positivity : 0 ≤ n * len I)]
      have := h.step_abs I; have := len_pos I
      gcongr
    have hE : 0 ≤ x * min 1 x * Real.exp (-price θ x/64) := by
      have : 0 ≤ min 1 x := le_min zero_le_one x0
      positivity
    have e : (n * len I)^2 * v I = ((if x < 1 then 4 * (n * len I * step I f)^2 else 0) + 5 * ((n * len I)^2 * unpaid f n I)) / 25 := by
      rw [hv, hx]; dsimp only; split_ifs <;> ring
    have hm0 := sq_nonneg (n * len I * step I f)
    rw [e]
    split_ifs with h1
    · constructor
      · nlinarith
      · linarith
    · constructor <;> linarith
  have h2 := H2 n hn f h hV v hpaid (depth n)
  have h3 := rest_rate hp hn h hV (J := depth n) (Nat.lt_pow_succ_log_self one_lt_two _).le
  have h4 : ∑ I ∈ words (depth n), len I * ((if I ∈ U1 then
      31 * price (base n I) (n * len I * height f I) * (height f I / (n * len I)) else 4 * step I f ^ 2) + 5 * unpaid f n I) ≤
      ∑ I ∈ words (depth n), (len I * (if I ∈ U then
        31 * price ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (n * len I * height f I) * (height f I / (n * len I)) else 4 * step I f ^ 2) +
          25 * (len I * v I)) := Finset.sum_le_sum fun I _ => by
    have l0 := len_pos I
    have p0 : 0 ≤ 31 * price ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (n * len I * height f I) * (height f I / (n * len I)) := by
      have := price_ge ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (n * len I * height f I)
      have := hh I
      positivity
    rw [show 25 * (len I * v I) = len I * (25 * v I) by ring, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ l0.le
    have e : 25 * v I = (if n * len I * height f I < 1 then 4 * step I f ^ 2 else 0) + 5 * unpaid f n I := by rw [hv]; ring
    rw [e, ← add_assoc]
    refine add_le_add_left ?_ _
    have s0 := sq_nonneg (step I f)
    by_cases a1 : I ∈ U <;> by_cases a2 : 1 ≤ n * len I * height f I
    · simp [hU1, a1, a2, not_lt.2 a2, base]
    · simp only [hU1, Finset.mem_filter, a1, a2, and_false, ite_false, ite_true, not_le.1 a2]; linarith
    · simp [hU1, a1, a2, not_lt.2 a2]
    · simp only [hU1, Finset.mem_filter, a1, a2, and_false, ite_false, ite_true, not_le.1 a2]; linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  linarith

end NoLog
