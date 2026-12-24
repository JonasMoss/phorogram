module
public import HaarRisk.Price
public import HaarRisk.Typical
public import Information
import Mathlib.Tactic

/-! # No finite information rate attains the unrestricted oracle risk

The rate is in nats per n^(1/3), the risk in units of n^(-2/3).
Only the partition description is charged. The constant is pointwise in f.
-/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure
variable {f : ℝ → ℝ}

theorem finite_good_sets (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → GoodSets f r (sharpC * J f) (c/(1+r)^5) := by
  have hC := mul_nonneg sharpC_nonneg (J_pos hf hne).le
  obtain ⟨u,v,d,A,_,_,_,hd,hA,hfd,hl⟩ := localized_price hf hne
  obtain ⟨c,hc,H⟩ := parameters hA hd hC
  refine ⟨c,hc,?_⟩
  intro r hr
  obtain ⟨k,s,hk,hs,hsd,he,hgain,ht⟩ := H r hr
  rw [← he]
  apply typical_sets hf hC hd hfd hk hs ht (zero_price hf (by positivity))
  rw [← hgain]
  exact hl s hs hsd _ (by positivity)

/-- One positive constant handles all finite rates. The finite-sample onset may
depend on the rate. This applies to randomized descriptions of arbitrary partitions. -/
theorem finite_rate_gap (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r →
      sharpC * J f + c/(1+r)^5 ≤ D f r ∧ D f r ≤ Dmenu f r ∧
      ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, fits f n (widthScale n*r) R →
        sharpC * J f + c/(1+r)^5 ≤ R := by
  have hC := mul_nonneg sharpC_nonneg (J_pos hf hne).le
  obtain ⟨c,hc,H⟩ := finite_good_sets hf hne
  refine ⟨c/4,by positivity,?_⟩
  intro r hr
  rw [show c/4/(1+r)^5 = c/(1+r)^5/4 by ring]
  exact ⟨profile_gap hf hr hC (by positivity) (H r hr), (sandwich hf hr).2.1,
    eventual_gap hf hr hC (by positivity) (H r hr)⟩

/-- Achievability with a sequence of upper bounds on scaled expected risk. -/
def SharpBudget (f : ℝ → ℝ) (P : Plan) (b : ℕ → ℝ) :=
  ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 (sharpC * J f)) ∧ ∀ᶠ n in atTop, P n (b n) (R n)

/-- Exact criterion for arbitrary budgets b in nats, even for oscillating sequences. -/
theorem sharp_budget_iff (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (b : ℕ → ℝ) :
    (SharpBudget f (fits f) b ↔ Tendsto (fun n => b n / widthScale n) atTop atTop) ∧
    (SharpBudget f (menuBound f) b ↔ Tendsto (fun n => b n / widthScale n) atTop atTop) := by
  have lower : SharpBudget f (fits f) b → Tendsto (fun n => b n / widthScale n) atTop atTop := by
    rintro ⟨R,hR,hfit⟩
    obtain ⟨c,hc,H⟩ := finite_rate_gap hf hne
    refine tendsto_atTop.2 fun r => ?_
    let q := max r 0
    have hq : 0 ≤ q := le_max_right _ _
    have hpos : 0 < c/(1+q)^5 := by positivity
    filter_upwards [hfit,(H q hq).2.2,scale_top.eventually (eventually_gt_atTop 0),
      hR.eventually (gt_mem_nhds (lt_add_of_pos_right _ hpos))] with n hn hg hm hr
    by_contra! hlt
    have hb : b n ≤ widthScale n*q := by
      rw [mul_comm]
      exact (div_le_iff₀ hm).mp (hlt.le.trans (le_max_left _ _))
    exact hr.not_ge (hg _ (fits_mono hn hb le_rfl))
  have upper : Tendsto (fun n => b n / widthScale n) atTop atTop → SharpBudget f (menuBound f) b := by
    intro h
    obtain ⟨R,hR,hb⟩ := diverging_budget hf h
    refine ⟨R,hR,?_⟩
    filter_upwards [hb,scale_top.eventually (eventually_gt_atTop 0)] with n hn hm
    simpa only [mul_div_cancel₀ _ hm.ne'] using hn.1
  have sub : SharpBudget f (menuBound f) b → SharpBudget f (fits f) b := by
    rintro ⟨R,hR,h⟩
    exact ⟨R,hR,h.mono fun _ hn => fits_of_menu hf hn⟩
  exact ⟨⟨lower,sub ∘ upper⟩,⟨lower ∘ sub,upper⟩⟩

/-- Both endpoints are strict at every finite positive rate. -/
theorem interior_profiles (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {r : ℝ} (hr : 0 < r) :
    sharpC * J f < D f r ∧ D f r ≤ Dmenu f r ∧ Dmenu f r < baseline f := by
  obtain ⟨c,hc,H⟩ := finite_rate_gap hf hne
  exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (H r hr.le).1,
    ((theorem_one hf hne).2.2.1 r hr).2⟩

end OracleCount.HaarRisk
