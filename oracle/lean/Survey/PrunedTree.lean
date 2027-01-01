import Survey.Basic
import PrunedTree.Main

/-! # Dyadic trees with a price

Cut [0,1] into halves, some of the halves into halves, and so on. A cut is charged for the number of observations in the
interval. The tree with the largest gain minus price loses at most a multiple of what any tree costs that is chosen with
f known. No condition on f is needed beyond ∫f² < ∞. In oracle/entries/roughness.md, section 6, this is
"An older price". The pruned tree there is the one of `Survey.flat_tree`, whose price has no logarithm. -/

open MeasureTheory Set
noncomputable section
namespace Survey
variable {n : ℕ}

/-- The pair (j,k) stands for the dyadic interval [k 2^(-j), (k+1) 2^(-j)). -/
def dyad (i : ℕ × ℕ) : ℝ × ℝ := ((i.2:ℝ) / 2^i.1, ((i.2:ℝ)+1) / 2^i.1)

/-- The left half of a dyadic interval. -/
def leftHalf (i : ℕ × ℕ) : ℕ × ℕ := (i.1+1, 2*i.2)

/-- The right half of a dyadic interval. -/
def rightHalf (i : ℕ × ℕ) : ℕ × ℕ := (i.1+1, 2*i.2+1)

/-- A tree is the finite set of the intervals that are cut. They lie in [0,1], have length at least n^(-2), and each is
[0,1] or a half of another one. The empty set is a tree. -/
def CutTree (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ i ∈ T, (i.2 < 2^i.1 ∧ 2^i.1 ≤ n^2) ∧ (i.1 ≠ 0 → (i.1-1, i.2/2) ∈ T)

/-- The bins of a tree: what is left after all cuts. -/
def treeBins (T : Finset (ℕ × ℕ)) : Bins :=
  (insert (0,0) (T.image leftHalf ∪ T.image rightHalf) \ T).image dyad

/-- The gain of a cut at the sample: (N⁺ - N⁻)² / (n² |I|), with the numbers of observations in the halves. -/
def cutGain (X : Sample n) (i : ℕ × ℕ) : ℝ :=
  2^i.1 * ((count X (dyad (rightHalf i)) : ℝ) - count X (dyad (leftHalf i)))^2 / n^2

/-- The price of a cut at the sample: (N log n + log² n) / (n² |I|), with the number N of observations in I. -/
def cutPrice (X : Sample n) (i : ℕ × ℕ) : ℝ := 2^i.1 * (count X (dyad i) * Real.log n + Real.log n^2) / n^2

/-- The price when f is known, with n ∫_I f in place of the number of observations. -/
def truePrice (f : ℝ → ℝ) (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  2^i.1 * ((∫ x in (dyad i).1..(dyad i).2, f x) * Real.log n / n + Real.log n^2 / n^2)

/-- The averages of f over the bins. -/
def binMeans (f : ℝ → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => (∫ y in e.1..e.2, f y) / (e.2 - e.1)) x

open OracleCount OracleCount.PrunedTree

theorem share_count (X : Sample n) (i : ℕ × ℕ) : share X i = count X (dyad i) / n := (count_eq X (dyad i)).symm

theorem score_eq (lam : ℝ) (X : Sample n) (T : Finset (ℕ × ℕ)) :
    score lam (share X) n T = ∑ i ∈ T, (cutGain X i - lam * cutPrice X i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : √(2^i.1 : ℝ)^2 = 2^i.1 := Real.sq_sqrt (by positivity)
  rw [haar, mul_pow, e, pay, share_count, share_count, share_count, cutGain, cutPrice]
  change 2^i.1 * ((count X (dyad (rightHalf i)) : ℝ) / n - count X (dyad (leftHalf i)) / n)^2 - _ = _
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : (n:ℝ) ≠ 0 := by positivity
    field_simp

theorem mass_dyad (f : ℝ → ℝ) (i : ℕ × ℕ) : mass f i = ∫ x in (dyad i).1..(dyad i).2, f x :=
  (intervalIntegral.integral_of_le (bin_lt i).le).symm

theorem binMeans_eq (f : ℝ → ℝ) (T : Finset (ℕ × ℕ)) : binMeans f (treeBins T) = step T (mass f) := by
  funext x
  change ∑ e ∈ (leaves T).image bin, _ = _
  rw [Finset.sum_image bin_inj.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bin_length, div_inv_eq_mul, mul_comm, mass_dyad]; rfl

theorem cost_eq {f : ℝ → ℝ} {T : Finset (ℕ × ℕ)} (hT : CutTree n T) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h2 : MemLp f 2 (volume.restrict (Icc 0 1))) :
    loss f (binMeans f (treeBins T)) + ∑ i ∈ T, truePrice f n i = cost f n T := by
  rw [unit_eq] at h2
  have h := IsTree.bias_eq (n := n) hT h2 h1
  rw [loss, binMeans_eq, h, cost]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [price, mass_dyad]; rfl

/-- **The pruned tree.** Let lam ≥ 60000. There is a rule that takes a tree with the largest gain minus lam times the
price at the sample. For every density f with ∫f² finite, every n ≥ 1 and every tree T, its mean loss is at most 100 lam
times the squared distance of f from its averages on the bins of T plus the price of T, and a remainder of order n^(-4).
Its histogram is measurable in the sample and the place, so `Survey.class_bound` applies to it. -/
theorem pruned_tree {lam : ℝ} (hlam : 60000 ≤ lam) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    (∀ n, Measurable (Function.uncurry fun (X : Sample n) x => hist X (B n X) x)) ∧
    (∀ n X, ∃ T, CutTree n T ∧ B n X = treeBins T ∧ ∀ S, CutTree n S →
      ∑ i ∈ S, (cutGain X i - lam * cutPrice X i) ≤ ∑ i ∈ T, (cutGain X i - lam * cutPrice X i)) ∧
    ∀ f : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) → ∫ x in (0:ℝ)..1, f x = 1 →
      MemLp f 2 (volume.restrict (Icc 0 1)) → ∀ n, 1 ≤ n →
        Integrable (fun X => loss f (hist X (B n X))) (samples f n) ∧
        ∀ T, CutTree n T → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
          100 * lam * (loss f (binMeans f (treeBins T)) + ∑ i ∈ T, truePrice f n i) +
            32 / n^4 * (1 + ∫ x in (0:ℝ)..1, f x^2) := by
  refine ⟨fun n => pruned lam, isRule_iff.mpr ⟨fun n X => pruned_partition lam X, fun n => pruned_rule n lam⟩, fun n => ?_,
    fun n X => ⟨chosen lam X, chosen_tree lam X, rfl, fun S hS => ?_⟩, fun f h0 h1 h2 n hn => ?_⟩
  · simp only [hist_eq]; exact pruned_measurable n lam
  · rw [← score_eq, ← score_eq]; exact chosen_best lam X hS
  · have h := pruned_bound (n := n) hn hlam h0 h1 (by rwa [← unit_eq])
    simp only [loss_hist, samples_eq]
    exact ⟨h.1, fun T hT => by rw [cost_eq hT h1 h2]; exact h.2 T hT⟩

/-- **The same loss as in `Survey.class_bound`**, where it is an integral with values in [0,∞]. -/
theorem risk_lintegral {f : ℝ → ℝ} {B : Sample n → Bins} (h2 : MemLp f 2 (volume.restrict (Icc 0 1)))
    (hi : Integrable (fun X => loss f (hist X (B X))) (samples f n)) :
    ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B X) x - f x)^2)) ∂samples f n =
      ENNReal.ofReal (∫ X, loss f (hist X (B X)) ∂samples f n) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun X =>
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)]
  refine lintegral_congr fun X => ?_
  have h : MemLp (hist X (B X)) 2 (volume.restrict (Icc 0 1)) := by
    rw [unit_eq, hist_eq]; exact GeneralPilot.histogram_memLp X (B X)
  rw [loss, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal (h.sub h2).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm

end Survey
