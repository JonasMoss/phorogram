module
public import GridCounts.ConeDrift
public import GridCounts.ConeForce

/-! # From integrated histogram loss to the centred path

Lemma 1 of oracle/notes/ratio-one-general.md, step 2. M is the cumulative
observed mass in local units. Adding a linear function to the path adds a
telescoping term to the cost, including for variable numbers of bins.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {M Y f q : ℝ → ℝ} {price a b : ℝ} {x : ℕ → ℝ} {n : ℕ}

/-- Actual squared error of the histogram plus a price per bin. -/
def histogramFee (M q : ℝ → ℝ) (price a b : ℝ) : ℝ :=
  (∫ z in a..b, ((M b - M a)/(b-a) - q z)^2) + price

/-- Only the increments of the centred cumulative path Y matter. -/
def CentredOn (S : Set ℝ) (M f Y : ℝ → ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → Y b - Y a = M b - M a - ∫ z in a..b, f z

private theorem histogram_cell (hq : Continuous q) (hab : a < b) :
    histogramFee M q price a b =
    cell (b-a) (∫ z in a..b, q z) (∫ z in a..b, q z ^ 2)
      (M b - M a - ∫ z in a..b, q z) price := by
  let h := (M b - M a)/(b-a)
  have he (z : ℝ) : (h - q z)^2 = (q z)^2 - (2*h)*q z + h^2 := by ring
  have hc : Continuous (fun z => (2*h)*q z) := continuous_const.mul hq
  change (∫ z in a..b, (h - q z)^2) + price = _
  simp_rw [he]
  erw [intervalIntegral.integral_add (((hq.pow 2).sub hc).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_sub ((hq.pow 2).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  simp only [h, cell, Pi.pow_apply]
  have := (sub_pos.mpr hab).ne'
  field_simp
  ring

private theorem CentredOn.cost (h : CentredOn S M f Y) (hf : Continuous f) (hq : Continuous q)
    (hm : ∀ i ≤ n, x i ∈ S) (hi : ∀ i < n, x i < x (i+1)) :
    pathCost (fee (fun z => Y z - ∫ u in (0:ℝ)..z, q u - f u) q price) x 0 n =
      pathCost (histogramFee M q price) x 0 n := by
  apply Finset.sum_congr rfl
  intro i hmem
  have hn := (Finset.mem_Ico.mp hmem).2
  have hab := hi i hn
  have hc : Continuous (fun z => q z - f z) := hq.sub hf
  rw [fee_cell hq hab, histogram_cell hq hab, sub_sub_sub_comm,
    h _ (hm i hn.le) _ (hm _ hn) hab,
    intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hq.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    sub_sub_sub_cancel_right]

theorem BestPath.of_histogram (hx : BestPath S (histogramFee M q price) x n)
    (h : CentredOn S M f Y) (hf : Continuous f) (hq : Continuous q) :
    BestPath S (fee (Y-targetDrift f q) q price) x n := by
  apply BestPath.center_target _ hf hq
  refine ⟨hx.mem, hx.inc, ?_⟩
  intro y m hl hr hm hi
  rw [h.cost hf hq hx.mem hx.inc, h.cost hf hq hm hi]
  exact hx.best y m hl hr hm hi

/-- One event on the centred path forces the same interior grid point for
every choice of the target, price, endpoints and minimizing partition. -/
theorem ReferenceSpike.common_knot {t s mesh : ℝ} (e : ReferenceSpike S Y t)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S, |r-z| ≤ 1/10^11)
    (hm : 0 < mesh) (sep : ∀ a ∈ S, ∀ b ∈ S, a < b → mesh ≤ b-a)
    (h : CentredOn S M f Y) (hs : |s| = 1) (hf : Continuous f) (hq : Continuous q)
    (hf' : ∀ a b : ℝ, |f b - f a - s*(b-a)| ≤ |b-a|/10^27)
    (hq' : ∀ a b : ℝ, |q b - q a - s*(b-a)| ≤ |b-a|/10^27)
    (hl : -(mesh/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (hx : BestPath S (histogramFee M q price) x n) (ha : x 0 ≤ -256) (hb : 257 ≤ x n) :
    ∃ k, 0 < k ∧ k < n ∧ x k = t := by
  obtain ⟨hline, hsp, hg⟩ := e.targets hf hq hs hf' hq'
  exact (hx.of_histogram h hf hq).spike hsp hg hline hd hm sep hl hp ha hb

end OracleCount.GridCone
