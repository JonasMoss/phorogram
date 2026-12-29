module
public import HistogramAIC.LikelihoodSparse
import Mathlib.Tactic
/-! Asymptotic cost of a polylogarithmic derivative for the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Sparse

open MeasureTheory Rate PoissonGrid Broad Growth

variable {n : ℕ}

theorem prob (i : Activation.Block n) :
    linearLaw.real (Ioc (start i) (stop i)) ≤ 2*Broad.block n := by
  have hl := (equal_blocks _).1.lo i
  have hr := (equal_blocks _).1.hi i
  have hw : stop i-start i = Broad.block n := Pair.block_width i
  rw [affine_mass hl ((equal_blocks _).2 i).le hr,← hw]
  unfold density
  nlinarith [mul_nonneg (sub_nonneg.mpr ((equal_blocks _).2 i).le)
    (show 0 ≤ 3-start i-stop i by linarith [(equal_blocks _).2 i])]

def scan (D C P n : ℕ) :=
  let H := size n (D+4)
  2*Broad.block n * (2*(H/n)) *
    Insert.cost ⌊size n (D+2)⌋₊ 2 (2*H) (price n C-1/size n P-1-1)

def envelope (D C P E n : ℕ) :=
  (limit n E:ℝ) * ((2*(n:ℝ))^2 * scan D C P n) + 8 + 2*(2*size n (D+4))^2

def localCost (D : ℕ) (K : ℕ → ℝ) (n : ℕ) :=
  K n ^ 2 + (2*(radius (size n (D+4))/n))^2

theorem scan_le (A : Config n) (i : Activation.Block n) :
    priceBound A i ≤ scan A.D A.C A.P n := by
  have hp : 0 ≤ (ScorePair.cell A).cap := zero_le_one.trans (ScorePair.cell A).large
  unfold priceBound
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (prob i) (by positivity))
    (by unfold Insert.cost; positivity)

theorem exp_rate (C P : ℕ) :
    Bound (fun n => exp (-(price n C-1/size n P-1-1))) (-1+1/3) (-(1/3)+1+C) := by
  apply ((Sharp.price_rate C).scale (exp 2)).smaller
  filter_upwards [sizes] with n h
  have hl : 1 ≤ log n := by linarith [h.logLarge]
  have hu := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hl (n:=P))
  refine ⟨by positivity,?_⟩
  unfold size
  rw [← mul_assoc,mul_comm (exp 2),mul_assoc,← exp_add]
  refine le_trans (b:=exp (2 + -(price n C-1))) (exp_le_exp.mpr (by linarith)) ?_
  linarith [exp_pos (2 + -(price n C-1))]

theorem rank_rate (D : ℕ) :
    Bound (fun n => (⌊size n (D+2)⌋₊:ℝ)) 0 (D+2:ℕ) := by
  apply (logPower (D+2)).smaller
  filter_upwards [Growth.pos] with n hn
  have := hn.2
  exact ⟨Nat.cast_nonneg _,Nat.floor_le (by unfold size; positivity)⟩


theorem envelope_rate (D C P E : ℕ) :
    Bound (envelope D C P E) (17/200) 0 := by
  have hl : Bound (fun n => (limit n E:ℝ)) 0 E := by
    apply ((logPower E).scale 4).smaller
    filter_upwards [Growth.pos] with n hn
    have := hn.2
    exact ⟨Nat.cast_nonneg _,Nat.floor_le (by unfold size; positivity)⟩
  have hh := logPower (D+4)
  have cost := ((rank_rate D).mul ((hh.scale 2).scale 2).sq).mul (exp_rate C P)
  have hs := (((block_upper.scale 2).mul ((hh.div invSample).scale 2)).mul cost)
  exact (((hl.mul ((Growth.sample.scale 2).sq.mul hs)).fit (by norm_num)).add
    ((Growth.const 8).fit (by norm_num))).add (((hh.scale 2).sq.scale 2).fit (by norm_num))

theorem local_rate (D : ℕ) {K : ℕ → ℝ} {q : ℝ} (hk : Bound K 0 q) :
    Bound (localCost D K) (1/400) 0 := by
  have hr : Bound (fun n => radius (size n (D+4))) 0 (2*((D:ℝ)+4)) := by
    apply (((logPower (D+4)).sq.scale 2).fit (by norm_num; linarith)).smaller
    filter_upwards [sizes] with n h
    have hp : 1 ≤ size n (D+4) := one_le_pow₀ (by linarith [h.logLarge] : 1 ≤ log n)
    refine ⟨radius_nonneg hp,?_⟩
    change size n (D+4)*log (2*size n (D+4)) ≤ 2*(size n (D+4))^2
    have ht := log_le_sub_one_of_pos (show 0 < 2*size n (D+4) by linarith)
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ size n (D+4) by linarith)]
  exact (hk.sq.fit (by norm_num)).add (((hr.div invSample).scale 2).sq.fit (by norm_num))


theorem eventual (D C P E : ℕ) {K : ℕ → ℝ} {q : ℝ} (hk : Bound K 0 q) :
    ∀ᶠ n : ℕ in atTop,
      2*Broad.block n ≤ 1/8 ∧
      envelope D C P E n * localCost D K n ≤ (n:ℝ)^(9/100:ℝ)/4 := by
  have hr : Bound (fun n : ℕ => ((n:ℝ)^(9/100:ℝ))⁻¹) (-(9/100)) 0 := by
    apply (monoBound (-(9/100)) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,rpow_neg hn.1.le]
  have hv := (((envelope_rate D C P E).mul (local_rate D hk)).div hr).vanish (by norm_num)
  have hb := (block_upper.scale 2).vanish (by norm_num)
  filter_upwards [Growth.pos,hv.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with n hn h b
  exact ⟨b,by linarith [(div_le_iff₀ (rpow_pos_of_pos hn.1 (9/100))).mp h]⟩

theorem budget [NeZero n] (A : Config n) (i : Activation.Block n)
    (s : Finset ℕ) {K : ℕ → ℝ}
    (hk : ∀ m : ℕ, ∀ᵐ Y ∂iid m, ‖fderiv ℝ (velocity A 1 i) Y‖ ≤ K n)
    (h : 2*Broad.block n ≤ 1/8 ∧ envelope A.D A.C A.P A.E n * localCost A.D K n ≤
      (n:ℝ)^(9/100:ℝ)/4) :
    ∑ m ∈ s, MotionTest.weight n m * (∫ X, Trace.energy (velocity A 1 i) X ∂iid m) ≤
      (n:ℝ)^(9/100:ℝ)/4 := by
  refine (weighted_energy A i s hk ((prob i).trans h.1)).trans (le_trans ?_ h.2)
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ factor A (K n) by unfold factor; positivity)
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (scan_le A i) (sq_nonneg _)) (Nat.cast_nonneg _)) _) _

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Sparse
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning

open Rate PoissonGrid Broad MeasureTheory MotionTest MotionTest.Choices
variable {c M : ℝ} (T : Tuning c M)

def ShortDerivative : Prop :=
  ∃ (K : ℕ → ℝ) (q : ℝ), Growth.Bound K 0 q ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
      (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty) i (m : ℕ),
      ∀ᵐ Y ∂iid m, ‖fderiv ℝ (MotionTest.velocity (config h T.D T.C T.P ne) 1 i) Y‖ ≤ K n

def BroadTrace : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
    (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty) i (s : Finset ℕ),
    ∑ m ∈ s, MotionTest.weight n m *
      (∫ X, Trace.energy (MotionTest.velocity (config h T.D T.C T.P ne) 0 i) X ∂iid m) ≤
        (n:ℝ)^(9/100:ℝ) / 4

theorem trace_of_split (hs : T.ShortDerivative) (hb : T.BroadTrace) : T.TraceBudget := by
  obtain ⟨K,q,hk,hd⟩ := hs
  filter_upwards [hd,hb,Sparse.eventual T.D T.C T.P T.E hk] with n hn h0 h1
  intro inst h ne d i s
  fin_cases d
  · exact h0 h ne i s
  exact Sparse.budget (config h T.D T.C T.P ne) i s (K:=K) (hn h ne i) h1

theorem of_split (hc : 0 < c) (hcM : c ≤ M) (hs : T.ShortDerivative) (hb : T.BroadTrace) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  T.of_trace hc hcM (T.trace_of_split hs hb)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning
