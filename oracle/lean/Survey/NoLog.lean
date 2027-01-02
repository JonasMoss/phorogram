import NoLog.Main
import Survey.RoughClassLower

/-! # One rule without a logarithm, for densities without a bound

The estimator `NoLog.noLog` keeps a Haar coefficient of the empirical law if the difference of the counts in the two halves
of the interval is large for the count N in the interval: D² ≥ t N with t = 192 (1 + log⁺(N / (n^(4/3) |I|²))). It is defined
in `NoLog/Defs.lean` and knows nothing about f. On the densities with V_p(f²) ≤ W, p > 2/3, it has the rate n^(-2/3), and no
estimator has a better one. The density can be unbounded, and it can be 0 on an interval. The pruned trees of
`Survey.flat_rule` have a bound with (log n / n)^(2/3) there. The estimate is not a histogram of counts, and it can be
negative. The note is `oracle/explore/addresses.md`, section 5. -/

open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
namespace Survey
open NoLog SampleTree OracleCount OracleCount.RoughRisk OracleCount.JumpRisk

variable {p W M v : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- The rule looks at the intervals with |I| > 1/n². -/
theorem looked_at (I : Node) (hn : 1 ≤ n) : I ∈ words (Nat.clog 2 (n^2)) ↔ 1/(n:ℝ)^2 < SampleTree.len I := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [mem_words, Nat.lt_clog_iff_pow_lt one_lt_two, SampleTree.len, one_div_pow, one_div_lt_one_div (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-- The densities f on [0,1] with V_p(f²) ≤ W. -/
structure SquareClass (p W : ℝ) (f : ℝ → ℝ) : Prop extends RoughOf p f where
  le : (roughness p fun x => f x ^ 2) ≤ W

/-- The same with dyadic intervals only, a larger class: the sums of (spread / |I|)^p |I| for f² over disjoint dyadic
intervals are at most W. Intervals are words, and two of them are disjoint if none is the beginning of the other. -/
structure DyadicClass (p W : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  four : IntegrableOn (fun x => f x ^ 4) (Ioc 0 1)
  rough : ∀ S : Finset Node, (S : Set Node).Pairwise (fun I J => ¬ I <+: J ∧ ¬ J <+: I) →
    ∑ I ∈ S, (spread (fun x => f x ^ 2) (start I) (start I + len I) / len I)^p * len I ≤ W

theorem SquareClass.dyadic (h : SquareClass p W f) : DyadicClass p W f := by
  refine ⟨h.meas, h.nonneg, h.mass, h.four, fun S hS => ?_⟩
  obtain ⟨V, hV⟩ := h.rough
  have h1 : ∀ S, Disjoint01 S → roughSum p (fun x => f x ^ 2) S ≤ W := fun S hS =>
    (le_ciSup (f := fun S : {S // Disjoint01 S} => roughSum p (fun x => f x ^ 2) S)
      ⟨V, by rintro _ ⟨S, rfl⟩; exact hV S.1 S.2⟩ ⟨S, hS⟩).trans h.le
  exact family_le h1 hS

theorem DyadicClass.dens (h : DyadicClass p W f) : Dens f := by
  have hq := qdens_iff.2 ⟨h.meas, h.nonneg, h.mass, h.four⟩
  refine ⟨⟨⟨h.meas, ?_⟩, ⟨h.meas.pow_const 2, ?_⟩, h.nonneg⟩, by rw [avg_eq]; exact h.mass⟩
  · have := hq.memLp; rw [← unit_eq] at this; exact this
  · refine (memLp_two_iff_integrable_sq (h.meas.pow_const 2).aestronglyMeasurable).2 ?_
    have e : (fun x => (f x ^ 2)^2) = fun x => f x ^ 4 := by funext x; ring
    rw [e]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 h.four

theorem DyadicClass.nonneg_order (h : DyadicClass p W f) : 0 ≤ W := by simpa using h.rough ∅ (by simp)

/-- **The rule has the rate n^(-2/3)**, already on the larger class. C depends only on p and W. -/
theorem no_log_upper (hp : 2/3 < p) (W : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, DyadicClass p W f →
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨C, hC, H⟩ := NoLog.rate hp (le_max_right W 0)
  exact ⟨C, hC, fun n hn f h => H n hn f h.dens fun S hS => (h.rough S hS).trans (le_max_left _ _)⟩

/-- f ≤ M and V_p(f) ≤ v give V_p(f²) ≤ (2M)^p v. -/
theorem RoughClass.square (h : RoughClass p M v f) (hp : 0 ≤ p) : SquareClass p (((2*M)^2)^(p/2) * v) f := by
  have hB := h.bdens
  obtain ⟨hq, -⟩ := SquareRisk.bounded_square hB hp h.roughLE
  have h1 : RoughLE (SquareRisk.sq f) p (((2*M)^2)^(p/2) * v) := fun S hS => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.roughLE S hS) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    have hlr := (hS.sub I hI).2.1
    have hw := sub_pos.mpr hlr
    have h0 {g : ℝ → ℝ} : 0 ≤ SharpRisk.bias g I.1 I.2 := SharpRisk.bias_nonneg hlr.le
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (div_nonneg h0 hw.le), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg h0 hw.le) ?_ (by linarith)) (Real.rpow_nonneg hw.le _)
    exact div_le_div_of_nonneg_right (SquareRisk.bias_sq_le hB hlr) hw.le
  have h2 := (roughLE_iff hq.int_two).1 h1
  have : Nonempty {S // Disjoint01 S} := ⟨⟨∅, by simp, by simp⟩⟩
  exact ⟨.of_qdens hq ⟨_, h2⟩, ciSup_le fun S => h2 S.1 S.2⟩

/-- **One rule without a logarithm.** The estimator `noLog` is computed from the sample alone and is measurable in the sample
and the place. Let p > 2/3 and W > 0. There are c, C > 0 such that for every n ≥ 1

* at every density f with V_p(f²) ≤ W the mean loss of `noLog` is at most C n^(-2/3),
* every estimator g has such a density f at which its mean loss is at least c n^(-2/3).

An estimator is any measurable function of the sample and the place. There is no bound on f. -/
theorem no_log : (∀ n, Measurable (uncurry fun (X : Sample n) x => noLog X x)) ∧
    ∀ p > 2/3, ∀ W > 0, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ f, SquareClass p W f →
        ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n ≤
          ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ)))) ∧
      ∀ g : Sample n → ℝ → ℝ, Measurable (uncurry g) → ∃ f, SquareClass p W f ∧
        ENNReal.ofReal (c * (n:ℝ)^(-(2/3:ℝ))) ≤
          ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((g X x - f x)^2)) ∂samples f n := by
  refine ⟨measurable_noLog, fun p hp W hW => ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, H⟩ := no_log_upper hp W
  have hk : 0 < (((2*2:ℝ))^2)^(p/2) := by positivity
  obtain ⟨c, hc, L⟩ := class_lower hp0 one_lt_two (div_pos hW hk)
  refine ⟨c, C, hc, hC, fun n hn => ⟨fun f h => H n hn f h.dyadic, fun g hg => ?_⟩⟩
  obtain ⟨f, h1, h2⟩ := L n hn g hg
  have h3 := h1.square hp0.le
  rw [mul_div_cancel₀ _ hk.ne'] at h3
  exact ⟨f, h3, h2⟩

/-- **The loss coefficient by coefficient**, for every density f with ∫f² finite and every n ≥ 1. Write h for the mean of f
over I, b for the Haar coefficient, y = n |I| h for the mean count, w = h/n for the noise, and τ for the price at the count y.
The mean loss of `noLog` is at most 4096 ∑ (min(b², τ w) + min(1, y) e^(-τ/64) w) over the intervals with |I| > 1/n², and
∑ b² over the shorter ones. -/
theorem no_log_terms (hn : 1 ≤ n) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h2 : MemLp f 2 (volume.restrict (Icc 0 1))) {τ : Node → ℝ}
    (hτ : ∀ I, τ I = 192 * (1 + Real.posLog (n * len I * height f I / ((n:ℝ)^(4/3:ℝ) * len I ^ 2)))) :
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (4096 * ∑ I ∈ words (Nat.clog 2 (n^2)), (min (haar f I ^ 2) (τ I * (height f I / n)) +
        min 1 (n * len I * height f I) * Real.exp (-τ I/64) * (height f I / n))) +
      ∑' I, if I ∈ words (Nat.clog 2 (n^2)) then 0 else ENNReal.ofReal (haar f I ^ 2) :=
  risk_le ⟨⟨hm, h2⟩, h0, by rw [avg_eq]; exact h1⟩ hn hτ

end Survey
