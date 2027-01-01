import Survey.Oracle
import Survey.Attainment
import Uniform.Rule
import NoUniform.Main

/-! # One rule

What a rule that sees only the sample can do for all densities at once, from
oracle/entries/attainment.md, sections 4 and 7.

* `one_rule`: one rule with the risk and the loss of the oracle, and with a known number of bins and known contents
  of the bins. The risk is uniform over compact sets of densities. That the oracle has the same number of bins and
  the same contents is not restated here, see oracle/entries/best-partition.md.
* `no_uniform`: it cannot be uniform over all densities with |f'| ≤ L.
* `bins_rule`: a rule that matches the oracle with at most l n^(1/3) bins, for all densities. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot OracleCount.SharpCount
variable {n : ℕ} {f : ℝ → ℝ}

/-- The number of bins with at least one observation. -/
def occupied (X : Sample n) (B : Bins) : ℕ := (B.filter fun e => 0 < count X e).card

/-- The number of bins with exactly `k` observations. -/
def withCount (X : Sample n) (B : Bins) (k : ℕ) : ℕ := (B.filter fun e => count X e = k).card

/-- The constant κ of the number of bins. It is positive (`bin_constant`). No statement here says more about
it, see oracle/entries/best-partition.md. -/
def κ : ℝ := countC

theorem bin_constant : 0 < κ := countC_pos

/-- A set of densities is compact in H¹[0,1]: every sequence in it has a subsequence that converges to a
member, with ∫ (f_k - g)² + ∫ (f_k' - g')² → 0. -/
def Compact (S : Set (ℝ → ℝ)) : Prop :=
  ∀ u : ℕ → ℝ → ℝ, (∀ k, u k ∈ S) → ∃ g ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k => loss g (u (φ k)) + loss (deriv g) (deriv (u (φ k)))) atTop (𝓝 0)

theorem occupied_eq (X : Sample n) (B : Bins) : occupied X B = OracleCount.occupied X B := by
  unfold occupied OracleCount.occupied
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  rw [← count_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [count]
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_pos_iff_of_pos_right hn', Nat.cast_pos]

theorem withCount_eq (hn : 0 < n) (X : Sample n) (B : Bins) (k : ℕ) :
    withCount X B k = OracleCount.sizeCount X B k := by
  unfold withCount OracleCount.sizeCount
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← count_eq, mul_div_cancel₀ _ hn', Nat.cast_inj]

/-- **One rule for everything.** One rule computed from the sample alone has these properties.

* For every density f in H¹[0,1] its risk is C J(f) n^(-2/3) to first order, as for the oracle, and so is
  its loss along almost every sequence.
* Along almost every sequence it has κ n^(2/3) ∫ (f|f'|)^(1/3) bins with observations, to first order.
  If f is not uniform, the share of these bins that hold k observations tends to e^(-k) k^(k-1) / k!, in
  total variation.
* On every compact set of densities in H¹[0,1] without the uniform density, the ratio of its risk to that
  of the oracle tends to one uniformly. -/
theorem one_rule : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    (∀ f, Density f →
      HasRisk f (fun n X => loss f (hist X (B n X))) (C * J f) ∧
      HasLoss f (fun n X => loss f (hist X (B n X))) (C * J f) ∧
      ∀ᵐ ω ∂sequences f,
        Tendsto (fun n : ℕ => (occupied (first n ω) (B n (first n ω)) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
          (𝓝 (κ * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) ∧
        (NotUniform f → Tendsto (fun n => ∑' k : ℕ,
          |(withCount (first n ω) (B n (first n ω)) (k+1) : ℝ) /
            occupied (first n ω) (B n (first n ω)) -
              Real.exp (-(k+1)) * (k+1:ℝ)^k / (k+1).factorial|) atTop (𝓝 0))) ∧
    ∀ S : Set (ℝ → ℝ), (∀ f ∈ S, Density f ∧ NotUniform f) → Compact S → ∀ ε : ℝ, 0 < ε →
      ∃ N, ∀ n ≥ N, ∀ f ∈ S, Integrable (fun X => loss f (hist X (B n X))) (samples f n) ∧
        0 < ∫ X, oracle f X ∂samples f n ∧
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ (1 + ε) * ∫ X, oracle f X ∂samples f n := by
  obtain ⟨s, B, hR, h1, -, h3⟩ := Uniform.uniform_rule
  have hB : IsRule B := isRule_iff.mpr ⟨hR.free, hR.countable⟩
  refine ⟨B, hB, fun f hf => ⟨?_, ?_, ?_⟩, fun S hS hc ε hε => ?_⟩
  · have hq := cvSpline_risk hf.h1 hR.index hR.score
    refine attain hf (isPilot_iff.mpr hq.l2) (hasRisk_iff.mpr ⟨hq.int, hq.lim⟩) tolerance.1
      tolerance.2 (P := fun _ => partitions) ?_
      (.of_forall fun n => (hB.measurable hf n).aestronglyMeasurable) (oracle_loss hf).1
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all _ fun X => ⟨hB.partition n X, fun D hD => ?_⟩
    rw [loss_hist, loss_hist]
    exact (hR.near n hn X).2 D (isPartition_iff.mp hD)
  · rw [HasLoss, sequences_eq]
    simp only [loss_hist]
    exact (h3 f hf.h1).mono fun ω h => h.1
  · rw [sequences_eq]
    filter_upwards [h3 f hf.h1] with ω h
    obtain ⟨-, h4, h5⟩ := h
    simp only [occupied_eq]
    refine ⟨h4, fun hu => (h5 hu).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine tsum_congr fun k => ?_
    rw [withCount_eq hn, borelMass, ite_eq_right k.succ_ne_zero]
    push_cast
    rfl
  · obtain ⟨N, hN⟩ := h1 S (fun f hf => (hS f hf).1.h1) hc (fun f hf => (hS f hf).2) ε hε
    refine ⟨N, fun n hn f hf => ?_⟩
    have h := hN n hn f hf
    simp only [samples_eq, oracle_eq, loss_hist]
    exact ⟨h.loss_int, h.oracle_pos, (div_le_iff₀ h.oracle_pos).mp h.le⟩

/-- **No rule attains uniformly over Lipschitz densities.** There is one c > 0 as follows. Take L > 0 and
n large. For every rule there is a density with slopes at most L, and at least 1/2 everywhere, at which
the risk of the rule is at least 1 + c times that of the oracle. -/
theorem no_uniform : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∃ N : ℕ, ∀ n ≥ N,
    ∀ B : ∀ n, Sample n → Bins, IsRule B → ∃ f, Density f ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ L * |x - y|) ∧
      (∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ f x) ∧ 0 < ∫ X, oracle f X ∂samples f n ∧
      ENNReal.ofReal ((1 + c) * ∫ X, oracle f X ∂samples f n) ≤
        ∫⁻ X, ENNReal.ofReal (loss f (hist X (B n X))) ∂samples f n := by
  obtain ⟨c, hc, h⟩ := NoUniform.no_uniform_mean
  refine ⟨c, hc, fun L hL => ?_⟩
  obtain ⟨η, -, N, hN⟩ := h L hL
  refine ⟨N, fun n hn B hB => ?_⟩
  obtain ⟨f, h1, h2, h3, -, -, h5, h6, -⟩ := hN n hn (B n) fun X => isPartition_iff.mp (hB.partition n X)
  have hf := density_iff.mpr h1
  have hm := (hB.measurable hf n).aemeasurable (μ := samples f n)
  refine ⟨f, hf, h2, h3, ?_, ?_⟩
  · simpa only [samples_eq, oracle_eq] using h5
  · simp only [samples_eq, oracle_eq, loss_hist] at hm ⊢
    exact h6 hm

/-- **A budget of bins.** For every l one rule computed from the sample alone has at most
max(1, ⌊l n^(1/3)⌋) bins, and for every density f in H¹[0,1] the risk of the oracle with at most as many
bins. The root risks differ by o(n^(-1/3)), and no limit is assumed. If that oracle has the risk a n^(-2/3), so has the
rule. For l > 0 and a density that is not uniform `bins_limit` gives a. -/
theorem bins_rule (l : ℝ) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    (∀ n, 0 < n → ∀ X, (B n X).card ≤ max 1 ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) ∧
    ∀ f, Density f →
      RootClose f (fun n X => loss f (hist X (B n X)))
        (fun n => best (atMost (max 1 ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊)) f) ∧
      ∀ a, HasRisk f (fun n => best (atMost (max 1 ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊)) f) a →
        HasRisk f (fun n X => loss f (hist X (B n X))) a := by
  obtain ⟨B, h1, h2, h3⟩ := every_class (P := fun n => atMost (max 1 ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊))
    fun n => searchable_atMost (Nat.lt_of_lt_of_le one_pos (le_max_left _ _))
  exact ⟨B, h1, fun n hn X => (h2 n hn X).1.2, fun f hf => ⟨(h3 f hf).1, fun a => ((h3 f hf).2 a).1⟩⟩

end Survey
