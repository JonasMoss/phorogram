module
public import GridCounts.CostScale
public import GridCounts.TieSplit
import SharpRisk.Squares
import Mathlib.Tactic

/-! # Returning a centred optimum to the histogram problem

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 1.
When the path is centred at the target, the energy of each bin is
exactly its histogram loss. The intercept does not affect the bias.
The inverse change of units then preserves all minimizers.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {M q g Y : ℝ → ℝ} {a b l r d p T : ℝ} {x : ℕ → ℝ} {n : ℕ}

theorem CentredOn.fee_eq_histogram (h : CentredOn S M q Y)
    (hg : Continuous g) (hq : ∀ z, q z = d + g z)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (p : ℝ) :
    fee Y g p a b = histogramFee M q p a b := by
  have hi := hg.intervalIntegrable (μ := volume) a b
  have hi' : IntervalIntegrable (fun z => g z ^ 2) volume a b := (hg.pow 2).intervalIntegrable _ _
  let c := (M b-M a)/(b-a) - d
  have he (z) : ((M b-M a)/(b-a) - q z)^2 = (g z - c)^2 := by
    rw [hq,sub_sq_comm]
    unfold c
    ring
  rw [fee_cell hg hab,h a ha b hb hab,histogramFee]
  simp_rw [he]
  rw [(SharpRisk.int_sub_sq hi hi' c).2,funext hq,
    intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul]
  unfold cell c
  have := (sub_pos.mpr hab).ne'
  field_simp
  ring

/-- The centering identity need only hold on the sites of the window. -/
theorem BestPath.histogram_of_centred (hx : BestPath S (fee Y g p) x n)
    (hl : x 0 = l) (hr : x n = r) (h : CentredOn (S ∩ Icc l r) M q Y)
    (hg : Continuous g) (hq : ∀ z, q z = d + g z) :
    BestPath S (histogramFee M q p) x n := by
  have he : ∀ a ∈ S ∩ Icc l r, ∀ b ∈ S ∩ Icc l r, a < b →
      fee Y g p a b = histogramFee M q p a b :=
    fun _ ha _ hb hab => h.fee_eq_histogram hg hq ha hb hab p
  refine ⟨hx.mem,hx.inc,?_⟩
  intro y m h₀ hm hmem hinc
  have hy : Route S l r y m := ⟨h₀.trans hl,hm.trans hr,hmem,hinc⟩
  rw [← (hx.route hl hr).cost_eq he,← hy.cost_eq he]
  exact hx.best y m h₀ hm hmem hinc

theorem BestPath.step_unscale (ht : 0 < T)
    (hx : BestPath ((fun z => l+z/T) ⁻¹' S)
      (histogramFee (stepMass T l M) (stepTarget T l q) (T^3*p)) x n) :
    BestPath S (histogramFee M q p) (fun i => l+x i/T) n := by
  have cancel (z : ℝ) : T*(l+z/T-l) = z := by rw [add_sub_cancel_left,mul_div_cancel₀ _ ht.ne']
  refine ⟨hx.mem,fun i hi => add_lt_add_right (div_lt_div_of_pos_right (hx.inc i hi) ht) _,?_⟩
  intro y m h₀ hm hmem hinc
  have hy := hx.best (fun i => T*(y i-l)) m (by rw [h₀,cancel]) (by rw [hm,cancel])
    (fun i hi => by
      change l+T*(y i-l)/T ∈ S
      rw [mul_div_cancel_left₀ _ ht.ne',add_sub_cancel]
      exact hmem i hi)
    (fun i hi => mul_lt_mul_of_pos_left (sub_lt_sub_right (hinc i hi) _) ht)
  rw [← mul_le_mul_iff_right₀ (show 0 < T^3 by positivity),← step_path_cost M q p l ht,
    ← step_path_cost M q p l ht]
  simpa only [cancel] using hy

end OracleCount.GridCone
