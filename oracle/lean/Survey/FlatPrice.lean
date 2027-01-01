import Survey.RoughRate
import FlatPrice.Power

/-! # Dyadic trees with a constant price

The price of a cut in `Survey.pruned_tree` has a factor log n. Here it is a constant times N / (n² |I|), about the variance
of the gain, where N is the number of observations in the interval I. In return, only intervals with at least K log n
observations may be cut. This is Theorem 13 of oracle/entries/roughness.md, and it needs no condition on f beyond ∫f² < ∞.
For rough densities the mean loss has one factor log n less than in `Survey.rough_rate`, and for f ≥ m > 0 and p > 2/3 it
has no logarithm at all. These are parts 1 and 2 of Theorem 14. Parts 3 and 4, for tame densities, are not here. -/

open MeasureTheory Set
noncomputable section
namespace Survey
variable {n : ℕ}

/-- A tree that cuts only intervals with at least K log n observations. The empty tree is one. -/
def FullTree (K : ℝ) (X : Sample n) (T : Finset (ℕ × ℕ)) : Prop :=
  CutTree n T ∧ ∀ i ∈ T, K * Real.log n ≤ count X (dyad i)

/-- The price without a logarithm: N / (n² |I|), with the number N of observations in I. -/
def flatPrice (X : Sample n) (i : ℕ × ℕ) : ℝ := 2^i.1 * count X (dyad i) / n^2

/-- B cuts as a tree with the largest gain minus lam times this price at the sample. -/
def FlatRule (lam K : ℝ) (B : ∀ n, Sample n → Bins) : Prop :=
  ∀ n X, ∃ T, FullTree K X T ∧ B n X = treeBins T ∧ ∀ S, FullTree K X S →
    ∑ i ∈ S, (cutGain X i - lam * flatPrice X i) ≤ ∑ i ∈ T, (cutGain X i - lam * flatPrice X i)

/-- The average height of f on a dyadic interval. -/
def dyadMean (f : ℝ → ℝ) (i : ℕ × ℕ) : ℝ := 2^i.1 * ∫ x in (dyad i).1..(dyad i).2, f x

/-- What the mean loss is compared with: the squared distance of f from its averages on the bins of T, and the average
heights of the intervals that are cut, over n. -/
def flatCost (f : ℝ → ℝ) (n : ℕ) (T : Finset (ℕ × ℕ)) : ℝ :=
  loss f (binMeans f (treeBins T)) + (∑ i ∈ T, dyadMean f i) / n

/-- The bound of `Survey.flat_tree`, for a given rule B. T can be any tree whose intervals have mass at least
2K log n / n. -/
def FlatBound (lam K : ℝ) (B : ∀ n, Sample n → Bins) : Prop :=
  ∀ f : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) → ∫ x in (0:ℝ)..1, f x = 1 → MemLp f 2 (volume.restrict (Icc 0 1)) →
    ∀ n : ℕ, 2 ≤ n → Integrable (fun X => loss f (hist X (B n X))) (samples f n) ∧
      ∀ T, CutTree n T → (∀ i ∈ T, 2 * K * Real.log n / n ≤ ∫ x in (dyad i).1..(dyad i).2, f x) →
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
          5 * lam * flatCost f n T + 5 * lam / n + 16 / n^2 * (1 + ∫ x in (0:ℝ)..1, f x^2)

open OracleCount OracleCount.PrunedTree

theorem count_share (hn : 0 < n) (X : Sample n) (i : ℕ × ℕ) : (count X (dyad i) : ℝ) = n * share X i := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [share_count]; field_simp

theorem fullTree_iff {K : ℝ} {X : Sample n} {T : Finset (ℕ × ℕ)} : Flat.FullTree K X T ↔ FullTree K X T := by
  refine and_congr Iff.rfl (forall₂_congr fun i hi => ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · have : (count X (dyad i) : ℝ) = 0 := by simp [count]
    simp [this]
  · rw [count_share hn]

theorem flatScore_eq (lam : ℝ) (X : Sample n) (T : Finset (ℕ × ℕ)) :
    Flat.flatScore lam (share X) n T = ∑ i ∈ T, (cutGain X i - lam * flatPrice X i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : √(2^i.1 : ℝ)^2 = 2^i.1 := Real.sq_sqrt (by positivity)
  rw [haar, mul_pow, e, share_count, share_count, share_count, cutGain, flatPrice]
  change 2^i.1 * ((count X (dyad (rightHalf i)) : ℝ) / n - count X (dyad (leftHalf i)) / n)^2 - _ = _
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : (n:ℝ) ≠ 0 := by positivity
    field_simp

theorem flatCost_eq {f : ℝ → ℝ} {T : Finset (ℕ × ℕ)} (hT : CutTree n T) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h2 : MemLp f 2 (volume.restrict (Icc 0 1))) : flatCost f n T = bias f T + ∑ i ∈ T, Flat.noise f n i := by
  rw [unit_eq] at h2
  have h := IsTree.bias_eq (n := n) hT h2 h1
  rw [flatCost, loss, binMeans_eq, h, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Flat.noise, mass_dyad]; rfl

theorem massive_iff {f : ℝ → ℝ} {K : ℝ} {T : Finset (ℕ × ℕ)} (hn : 0 < n) : Flat.Massive K f n T ↔
    ∀ i ∈ T, 2 * K * Real.log n / n ≤ ∫ x in (dyad i).1..(dyad i).2, f x := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  refine forall₂_congr fun i _ => ?_
  rw [div_le_iff₀' hn0, ← mass_dyad, mul_assoc]

/-- **A constant price.** Let lam ≥ 2500 and K ≥ 100. There is a rule that takes a tree with the largest gain minus lam
times the price, among the trees that cut only intervals with at least K log n observations. Its histogram is measurable
in the sample and the place. For every density f with ∫f² finite, every n ≥ 2 and every tree T whose intervals have mass
at least 2K log n / n, its mean loss is at most 5 lam times the squared distance of f from its averages on the bins of T
plus the average heights of the cut intervals over n, and 5 lam / n, and a remainder of order n^(-2). -/
theorem flat_tree {lam K : ℝ} (hlam : 2500 ≤ lam) (hK : 100 ≤ K) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    (∀ n, Measurable (Function.uncurry fun (X : Sample n) x => hist X (B n X) x)) ∧ FlatRule lam K B ∧
      FlatBound lam K B := by
  refine ⟨fun n => Flat.flat lam K, isRule_iff.mpr ⟨fun n X => Flat.flat_partition lam K X,
    fun n => Flat.flat_rule n lam K⟩, fun n => ?_, fun n X => ⟨Flat.flatTree lam K X,
      fullTree_iff.mp (Flat.flatTree_full lam K X), rfl, fun S hS => ?_⟩, fun f h0 h1 h2 n hn => ?_⟩
  · simp only [hist_eq]; exact Flat.flat_measurable n lam K
  · rw [← flatScore_eq, ← flatScore_eq]; exact Flat.flatTree_best lam K X (fullTree_iff.mpr hS)
  · have h := Flat.flat_bound (n := n) hn hK hlam h0 h1 (by rwa [← unit_eq])
    simp only [loss_hist, samples_eq]
    exact ⟨h.1, fun T hT hm => by rw [flatCost_eq hT h1 h2]; exact h.2 T hT ((massive_iff (by omega)).mpr hm)⟩

/-- **The rates with a constant price.** Let lam ≥ 2500 and K ≥ 100. There is a rule B as in `Survey.flat_tree` with the
following mean loss for every n ≥ 2.

* If V = V_(2/3)(f²) is finite, at most (lam (20K + 48) + 72) (1+V)^(3/2) (log n / n)^(2/3).
* If f ≥ m > 0 and V_p(f²) ≤ W for some p > 2/3, at most C n^(-2/3), where C depends only on lam, K, p, m and W.

B does not depend on f, p, m or W. -/
theorem flat_rate {lam K : ℝ} (hlam : 2500 ≤ lam) (hK : 100 ≤ K) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    FlatRule lam K B ∧
    (∀ p ≥ 2/3, ∀ f, RoughOf p f → ∀ n ≥ 2, Integrable (fun X => loss f (hist X (B n X))) (samples f n)) ∧
    (∀ f, RoughOf (2/3) f → ∀ n : ℕ, 2 ≤ n → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (lam * (20 * K + 48) + 72) * (1 + roughness (2/3) fun x => f x ^ 2)^(3/2:ℝ) * (Real.log n / n)^(2/3:ℝ)) ∧
    ∀ p > 2/3, ∀ m > 0, ∀ W : ℝ, ∃ C : ℝ, ∀ f, RoughOf p f → (∀ x ∈ Ioc (0:ℝ) 1, m ≤ f x) →
      (roughness p fun x => f x ^ 2) ≤ W → ∀ n : ℕ, 2 ≤ n →
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * (1/n:ℝ)^(2/3:ℝ) := by
  obtain ⟨B, h1, -, h3, h4⟩ := flat_tree hlam hK
  have hlam0 : 0 ≤ lam := by linarith
  have hm {p : ℝ} {f : ℝ → ℝ} (hf : RoughOf p f) : MemLp f 2 (volume.restrict (Icc 0 1)) := by
    rw [unit_eq]; exact hf.qdens.memLp
  refine ⟨B, h1, h3, fun p _ f hf n hn => (h4 f (fun x _ => hf.nonneg x) hf.mass (hm hf) n hn).1,
    fun f hf n hn => ?_, fun p hp m hm0 W => ?_⟩
  · obtain ⟨T, hT, hTm, hc⟩ := Flat.rough_flat hf.qdens hf.le_two_thirds hn (show 1 ≤ K by linarith)
    refine ((h4 f (fun x _ => hf.nonneg x) hf.mass (hm hf) n hn).2 T hT ((massive_iff (by omega)).mp hTm)).trans ?_
    rw [flatCost_eq hT hf.mass (hm hf)]
    exact Flat.absorb_flat (Good.nonneg_of_rough hf.le_two_thirds) hn hlam0
      (Good.square_bound hf.qdens hf.le_two_thirds) hc
  · obtain ⟨C, -, hC⟩ := Flat.power_flat (W := max W 0) hp (le_max_right _ _) hm0 (show 1 ≤ K by linarith)
    refine ⟨5 * lam * (C + 1) + 16 * (2 + (max W 0)^(1/p)), fun f hf hfm hW n hn => ?_⟩
    have hr : RoughRisk.RoughLE (SquareRisk.sq f) p (max W 0) := fun S hS =>
      (hf.le S hS).trans (hW.trans (le_max_left _ _))
    obtain ⟨T, hT, hTm, hc⟩ := hC f hf.qdens hr hfm n hn
    refine ((h4 f (fun x _ => hf.nonneg x) hf.mass (hm hf) n hn).2 T hT ((massive_iff (by omega)).mp hTm)).trans ?_
    rw [flatCost_eq hT hf.mass (hm hf)]
    refine Flat.absorb_power_flat hn hlam0 (Real.rpow_nonneg (le_max_right _ _) _) ?_ hc
    have h5 := Good.square_bound hf.qdens (Good.rough_power hp hr)
    have hp0 : 0 < p := by linarith
    rwa [← Real.rpow_mul (le_max_right _ _), show 2/(3*p)*(3/2) = 1/p by field_simp] at h5

end Survey
