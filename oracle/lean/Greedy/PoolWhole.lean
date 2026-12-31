import Greedy.PoolTheorem
import Greedy.ManySums

/-!
# Starting bins that stay whole

If one start of the list has j equal bins, a stretch of [0,1] that has no cut of the pool and contains
whole starting bins needs all of them to stay whole. In each such bin the difference of the counts of
its two halves is then far from its mean. This is exponentially unlikely in the number of bins.
-/

open Filter MeasureTheory Set OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk GreedyStuck
  GreedyAffine GreedyLimits GreedyGeometry GreedyMany
  GreedyEmpirical
open scoped Topology
noncomputable section
namespace GreedyPool

variable {b : ℝ} {n : ℕ} {X : Fin n → ℝ}

theorem law_Ico (hb : 0 ≤ b) (hb' : b ≤ 2) {p q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ q) (h2 : q ≤ 1) :
    (densLaw (line b)).real (Ico p q) = GreedyAffine.cdf b q - GreedyAffine.cdf b p := by
  have hf := GreedyAffine.density hb hb'
  rw [← hf.law_ext, densLaw_Ico hf.dens h0 h1 h2, prim_line_ext b ⟨h0, h1.trans h2⟩,
    prim_line_ext b ⟨h0.trans h1, h2⟩]

/-- Left half minus right half of the bin number i of j equal bins. -/
def halves (j i : ℕ) (y : ℝ) : ℝ :=
  (Ico ((i:ℝ)/j) (((i:ℝ)+1/2)/j)).indicator 1 y - (Ico (((i:ℝ)+1/2)/j) (((i:ℝ)+1)/j)).indicator 1 y

theorem halves_eq {j : ℕ} (hj : 0 < j) (i : ℕ) (y : ℝ) : halves j i y =
    2*(if y < ((i:ℝ)+1/2)/j then 1 else 0) - (if y < (i:ℝ)/j then 1 else 0) -
      (if y < ((i:ℝ)+1)/j then 1 else 0) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h1 : (i:ℝ)/j < ((i:ℝ)+1/2)/j := by gcongr; linarith
  have h2 : ((i:ℝ)+1/2)/j < ((i:ℝ)+1)/j := by gcongr; linarith
  unfold halves
  simp only [indicator_apply, mem_Ico, Pi.one_apply]
  generalize (i:ℝ)/j = p at *
  generalize ((i:ℝ)+1/2)/j = m at *
  generalize ((i:ℝ)+1)/j = q at *
  rcases lt_or_ge y p with h3 | h3
  · simp [h3, h3.not_ge, h3.trans h1, (h3.trans h1).not_ge, (h3.trans h1).trans h2]; norm_num
  rcases lt_or_ge y m with h4 | h4
  · simp [h3, h4, h3.not_gt, h4.not_ge, h4.trans h2]; norm_num
  rcases lt_or_ge y q with h5 | h5
  · simp [h4, h5, h3.not_gt, h4.not_gt]
  · simp [h3.not_gt, h4.not_gt, h5.not_gt]

theorem mark_k (hn : 0 < n) (hX : ∀ i, X i < 1) (j i : ℕ) (hj : 0 < j) :
    ((mark (List.ofFn X) j i).k:ℝ) = ∑ k, if X k < (i:ℝ)/j then 1 else 0 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hj' : (j:ℝ) ≠ 0 := by positivity
  have h (x : ℝ) : (n:ℝ) * leftCDF X x = ∑ k, if X k < x then 1 else 0 := by
    rw [leftCDF, mul_div_cancel₀ _ hn']
  unfold mark; split
  · next h' => rw [h', div_self hj', ← h, leftCDF_right hn hX]
  · rw [← h, leftCDF_cutAt hn]

/-- If a greedy rule leaves a starting bin whole, the counts of its halves deviate. -/
theorem whole_deviation (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) (hX : ∀ i, X i < 1)
    {pick : GreedyStuck.Rule (List.ofFn X)} (hp : Greedy (line b) pick) {j i : ℕ} (hi : i < j)
    (h : pick (mark _ j i) (mark _ j (i+1)) = none) :
    b*n/(4*(j:ℝ)^2) ≤ |∑ k, halves j i (X k) - n * ∫ y, halves j i y ∂densLaw (line b)| := by
  have hj : 0 < j := by omega
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have ht := scale_pos hn
  have hcube := GreedyEmpirical.cube n
  obtain ⟨h0, h1, h2⟩ := mark_mem (X := List.ofFn X) hi
  let l := mark (List.ofFn X) j i
  let r := mark (List.ofFn X) j (i+1)
  let c := GreedyStuck.cutAt (List.ofFn X) (((i:ℝ)+1/2)/j)
  have lx : l.x = (i:ℝ)/j := mark_x hj
  have rx : r.x = ((i:ℝ)+1)/j := by rw [show r.x = _ from mark_x hj]; push_cast; rfl
  have cx : c.x = ((i:ℝ)+1/2)/j := rfl
  have hlc : l.x < c.x := by rw [lx, cx]; gcongr; linarith
  have hcr : c.x < r.x := by rw [rx, cx]; gcongr; linarith
  have hstop := hp.stop l r h0 h1 h2 h c hlc hcr
  have happ := loss_append (cs := []) (ds := []) (line_cont b) (increasing_nil.mpr hlc)
    (increasing_nil.mpr hcr)
  rw [List.nil_append] at happ
  rw [happ] at hstop
  have hloss {u v : Cut (List.ofFn X)} (huv : u.x < v.x) : (n:ℝ) * GreedyStuck.loss (line b) u [] v =
      b^2*(scale n*(v.x-u.x))^3/12 + (noiseAt b v - noiseAt b u)^2/(scale n*(v.x-u.x)) := by
    rw [← binLoss_pt]
    exact GreedyAffine.scaled_binLoss (l := pt u) (r := pt v) ht hcube.symm b huv
  have h3 := mul_le_mul_of_nonneg_left hstop (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add, hloss h1, hloss hlc, hloss hcr] at h3
  let W := scale n / j
  have hW : 0 < W := by positivity
  rw [show scale n*(r.x-l.x) = W by rw [rx, lx]; simp only [W]; ring,
    show scale n*(c.x-l.x) = W/2 by rw [cx, lx]; simp only [W]; ring,
    show scale n*(r.x-c.x) = W/2 by rw [cx, rx]; simp only [W]; ring] at h3
  have h4 : (b*W^2/4)^2 ≤ (2*noiseAt b c - noiseAt b l - noiseAt b r)^2 := by
    have h5 := mul_le_mul_of_nonneg_left h3 hW.le
    have h6 : W * (b^2*W^3/12 + (noiseAt b r - noiseAt b l)^2/W) =
        b^2*W^4/12 + (noiseAt b r - noiseAt b l)^2 := by field_simp
    have h7 : W * (b^2*(W/2)^3/12 + (noiseAt b c - noiseAt b l)^2/(W/2) +
        (b^2*(W/2)^3/12 + (noiseAt b r - noiseAt b c)^2/(W/2))) =
        b^2*W^4/48 + 2*(noiseAt b c - noiseAt b l)^2 + 2*(noiseAt b r - noiseAt b c)^2 := by
      field_simp; ring
    rw [h6, h7] at h5
    nlinarith only [h5]
  have h5 : b*W^2/4 ≤ |2*noiseAt b c - noiseAt b l - noiseAt b r| := (le_abs_self _).trans (sq_le_sq.mp h4)
  have hi1 : Integrable (indicator (Ico ((i:ℝ)/j) (((i:ℝ)+1/2)/j)) (1 : ℝ → ℝ)) (densLaw (line b)) := by
    have := (GreedyAffine.density hb hb').prob
    exact (integrable_const (1:ℝ)).indicator measurableSet_Ico
  have hi2 : Integrable (indicator (Ico (((i:ℝ)+1/2)/j) (((i:ℝ)+1)/j)) (1 : ℝ → ℝ))
      (densLaw (line b)) := by
    have := (GreedyAffine.density hb hb').prob
    exact (integrable_const (1:ℝ)).indicator measurableSet_Ico
  have hint : ∫ y, halves j i y ∂densLaw (line b) = 2*GreedyAffine.cdf b c.x -
      GreedyAffine.cdf b l.x - GreedyAffine.cdf b r.x := by
    unfold halves
    rw [integral_sub hi1 hi2, integral_indicator_one measurableSet_Ico,
      integral_indicator_one measurableSet_Ico, ← cx, ← lx, ← rx, law_Ico hb hb' h0 hlc.le (hcr.le.trans h2),
      law_Ico hb hb' (h0.trans hlc.le) hcr.le h2]
    ring
  have hsum : ∑ k, halves j i (X k) = 2*(c.k:ℝ) - l.k - r.k := by
    have hc : (c.k:ℝ) = ∑ k, if X k < ((i:ℝ)+1/2)/j then 1 else 0 := by
      have hn' : (n:ℝ) ≠ 0 := by positivity
      rw [← leftCDF_cutAt hn, leftCDF, mul_div_cancel₀ _ hn']
    have hr := mark_k hn hX j (i+1) hj
    push_cast at hr
    rw [hc, show (l.k:ℝ) = _ from mark_k hn hX j i hj, show (r.k:ℝ) = _ from hr, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => halves_eq hj i _
  have h6 : ∑ k, halves j i (X k) - n * ∫ y, halves j i y ∂densLaw (line b) =
      scale n * (2*noiseAt b c - noiseAt b l - noiseAt b r) := by
    rw [hsum, hint]
    simp only [noiseAt, GreedyAffine.residual, pt]
    field_simp; ring
  rw [h6, abs_mul, abs_of_pos ht]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 ht.le)
  rw [← hcube]; simp only [W]; field_simp

/-- The chance that m given starting bins all stay whole. -/
theorem all_whole (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n)
    (pick : ∀ X : Fin n → ℝ, GreedyStuck.Rule (List.ofFn X)) (hp : ∀ X, Greedy (line b) (pick X))
    {j : ℕ} (hj : 0 < j) (I : Finset ℕ) (hI : ∀ i ∈ I, i < j) :
    (sampleLaw (line b) n).real {X | ∀ i ∈ I, pick X (mark _ j i) (mark _ j (i+1)) = none} ≤
      Real.exp (I.card * (Real.log 2 - b^2*(scale n/j)^3/128)) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have := (GreedyAffine.density hb hb').prob
  have hmain := many_deviations (μ := densLaw (line b)) (n := n) I (ψ := halves j)
    (A := fun i => Ico ((i:ℝ)/j) (((i:ℝ)+1)/j)) (q := 2/j) (t := b/(16*j)) (s := b*n/(4*(j:ℝ)^2))
    (fun i => ((measurable_one.indicator measurableSet_Ico)).sub
      (measurable_one.indicator measurableSet_Ico)) (fun i => measurableSet_Ico) ?_ ?_ ?_ ?_
    (by positivity) ?_
  · have := sampleLaw_prob (GreedyAffine.density hb hb') n
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (hmain.trans_eq ?_)
    · filter_upwards [ae_reg hb hb' n] with X hX h i hi
      exact whole_deviation hb hb' hn (fun k => (hX.2 k).2) (hp X) (hI i hi) (h i hi)
    · congr 2
      rw [div_pow (scale n), GreedyEmpirical.cube n]
      field_simp; ring
  · intro i x hx
    have h1 : (i:ℝ)/j ≤ ((i:ℝ)+1/2)/j := by gcongr; linarith
    have h2 : ((i:ℝ)+1/2)/j ≤ ((i:ℝ)+1)/j := by gcongr; linarith
    unfold halves
    have h3 : x ∉ Ico ((i:ℝ)/j) (((i:ℝ)+1/2)/j) := fun h => hx ⟨h.1, h.2.trans_le h2⟩
    have h4 : x ∉ Ico (((i:ℝ)+1/2)/j) (((i:ℝ)+1)/j) := fun h => hx ⟨h1.trans h.1, h.2⟩
    rw [indicator_of_notMem h3, indicator_of_notMem h4, sub_zero]
  · intro i x
    unfold halves
    simp only [indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  · intro i k x h1 h2
    have h3 := (div_le_iff₀ hj').mp h1.1
    have h4 := (lt_div_iff₀ hj').mp h1.2
    have h5 := (div_le_iff₀ hj').mp h2.1
    have h6 := (lt_div_iff₀ hj').mp h2.2
    have h7 : (i:ℝ) < k + 1 := by linarith
    have h8 : (k:ℝ) < i + 1 := by linarith
    have h7' : i < k + 1 := by exact_mod_cast h7
    have h8' : k < i + 1 := by exact_mod_cast h8
    omega
  · intro i hi
    have h0 : (0:ℝ) ≤ (i:ℝ)/j := by positivity
    have h1 : (i:ℝ)/j ≤ ((i:ℝ)+1)/j := by gcongr; linarith
    have h2 : ((i:ℝ)+1)/j ≤ 1 := (div_le_one hj').mpr (by exact_mod_cast hI i hi)
    rw [law_Ico hb hb' h0 h1 h2]
    have h3 : ((i:ℝ)+1)/j = (i:ℝ)/j + 1/j := by ring
    rw [h3] at h2 ⊢
    have h4 : (0:ℝ) < 1/j := by positivity
    generalize (i:ℝ)/j = p at *
    have h5 : (2:ℝ)/j = 2*(1/j) := by ring
    rw [h5]
    generalize (1:ℝ)/j = w at *
    unfold GreedyAffine.cdf
    nlinarith [mul_nonneg hb h4.le, mul_nonneg (mul_nonneg hb h4.le) (by linarith : 0 ≤ 1-p-w),
      mul_nonneg h4.le (by linarith : 0 ≤ 2-b), mul_nonneg (mul_nonneg hb h4.le) (by linarith : 0 ≤ 1-p)]
  · rw [div_le_one (by positivity)]; linarith

end GreedyPool
