import Greedy.Empirical
import Greedy.WindowSite

/-!
# From count bounds on deterministic windows to site moments

The choice of a site image may depend on the entire sample. For each
fixed radius the interval carrying the count bound is deterministic.
The pathwise comparison must work for every bound on the count error
there, so it can be applied to a random envelope without conditioning.
-/

open MeasureTheory OracleCount OracleCount.GeneralPilot GreedyLimits GreedyRisk GreedyRounding
noncomputable section
namespace GreedyEmpirical

/-- Near the site the change of the count is bounded by the counts of a fixed window of width about r. -/
def LocalWindow (f : ℝ → ℝ) {n : ℕ} (p : Params) (s : (Fin n → ℝ) → Site) (A : ℝ) : Prop :=
  ∃ l r : ℝ, Window f n A p.r l r ∧
    ∀ᵐ X ∂sampleLaw f n, ∀ R : ℝ, 0 ≤ R → Counts f X l r R →
      (s X).e ≤ 2*p.r → |(s X).err| ≤ R

/-- The same for each displacement up to u, with a fixed window of width about u. -/
def LargeWindows (f : ℝ → ℝ) {n : ℕ} (s : (Fin n → ℝ) → Site) (D : ℝ) : Prop :=
  ∀ u : ℝ, 512 ≤ u → ∃ l r : ℝ, Window f n D u l r ∧
    ∀ᵐ X ∂sampleLaw f n, ∀ R : ℝ, 0 ≤ R → Counts f X l r R →
      (s X).e ≤ u → |(s X).err| ≤ R ∧ |(s X).osc| ≤ R

structure ObservedSite (f : ℝ → ℝ) {n : ℕ} (p : Params) (s : (Fin n → ℝ) → Site)
    (A D : ℝ) : Prop where
  measE : Measurable (fun X => (s X).e)
  measErr : Measurable (fun X => (s X).err)
  measOsc : Measurable (fun X => (s X).osc)
  localWindow : LocalWindow f p s A
  largeWindow : LargeWindows f s D

/-- The measured power suffices to recover measurability of a nonnegative
variable. Normalizing at b preserves the power of the window width. -/
private theorem lower_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} {b M : ℝ} {k : ℕ}
    (hv : ∀ x, 0 ≤ V x) (hb : 0 < b)
    (hi : Integrable (fun x => V x ^ (k+1)) μ)
    (hm : (∫ x, V x ^ (k+1) ∂μ) ≤ M * b^(k+1)) :
    Integrable V μ ∧ (∫ x, V x ∂μ) ≤ (1+M)*b := by
  have hmeas : AEStronglyMeasurable V μ := by
    have h := hi.aemeasurable.pow_const (((↑(k+1 : ℕ)) : ℝ)⁻¹)
    have he : (fun x => (V x ^ (k+1)) ^ (((↑(k+1 : ℕ)) : ℝ)⁻¹)) = V :=
      funext fun x => Real.pow_rpow_inv_natCast (hv x) (Nat.succ_ne_zero k)
    rw [← he]
    exact h.aestronglyMeasurable
  have hpoint (x) : V x ≤ b + V x ^ (k+1) / b^k := by
    have hx := hv x
    rcases le_total (V x) b with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le hb.le
      rw [le_div_iff₀ (pow_pos hb k), pow_succ, mul_comm (V x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h k) hx
  have hsum : Integrable (fun x => b + V x ^ (k+1) / b^k) μ :=
    (integrable_const b).add (hi.div_const _)
  have hV : Integrable V μ := by
    apply hsum.mono' hmeas
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hv x)]
    exact hpoint x
  refine ⟨hV, (integral_mono hV hsum hpoint).trans ?_⟩
  rw [integral_add (integrable_const b) (hi.div_const _), integral_div]
  simp only [integral_const, probReal_univ, one_smul]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right hm (pow_pos hb k).le)).trans_eq ?_
  rw [pow_succ, mul_comm (b^k), ← mul_assoc, mul_div_cancel_right₀ _ (pow_pos hb k).ne',
    add_mul, one_mul]

variable {f : ℝ → ℝ} {n : ℕ} {p : Params} {s : (Fin n → ℝ) → Site} {A D M W : ℝ}

/-- Transfer the two deterministic-window comparisons to the random site.
The count envelope has a 32nd moment at scale √u, which yields the local
second moment and the sixteenth moment for every larger window. The site need not be
a measurable function of the sample. -/
theorem site_windows (hl : LocalWindow f p s A) (hl' : LargeWindows f s D) (hf : H1Density f)
    (hn : 2 ≤ n) (hr : 1 ≤ scale n ^ 2 * p.r) (hm : Bound f A M) (hw : Bound f D W) :
    LocalBound (sampleLaw f n) p s (1+M) ∧ LargeBound (sampleLaw f n) s (1+W) := by
  have hp := hf.prob
  refine ⟨?_,?_⟩
  · obtain ⟨l,r,hwin,hdom⟩ := hl
    obtain ⟨R,hR,hi,hmean,ha⟩ := hm n hn p.r l r p.hr hr hwin
    obtain ⟨hi',hm'⟩ := lower_moment (μ := sampleLaw f n) (k := 15)
      (V := fun X => R X ^ 2) (M := M) (fun X => sq_nonneg _) p.hr
      (by simp only [← pow_mul]; exact hi)
      (by simp only [← pow_mul]; exact hmean)
    refine ⟨R,hi',?_,hm'⟩
    filter_upwards [hdom,ha] with X hX hcnt
    exact hX (R X) (hR X) hcnt
  · intro u hu
    have hu1 : 1 ≤ u := by linarith only [hu]
    have hu0 : 0 < u := zero_lt_one.trans_le hu1
    have ht : 1 ≤ scale n := Real.one_le_rpow
      (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    obtain ⟨l,r,hwin,hdom⟩ := hl' u hu
    obtain ⟨R,hR,hi,hmean,ha⟩ := hw n hn u l r hu0
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hu1) hwin
    obtain ⟨hi',hm'⟩ := lower_moment (μ := sampleLaw f n) (k := 1)
      (V := fun X => R X ^ 16) (M := W) (fun X => by positivity) (pow_pos hu0 8)
      (by simp only [← pow_mul]; exact hi)
      (by simp only [← pow_mul]; exact hmean)
    refine ⟨R,hi',?_,hm'⟩
    filter_upwards [hdom,ha] with X hX hcnt
    exact hX (R X) (hR X) hcnt

theorem ObservedSite.windows (h : ObservedSite f p s A D) (hf : H1Density f)
    (hn : 2 ≤ n) (hr : 1 ≤ scale n ^ 2 * p.r) (hm : Bound f A M) (hw : Bound f D W) :
    SiteWindows (sampleLaw f n) p s (1+M) (1+W) :=
  have hs := site_windows h.localWindow h.largeWindow hf hn hr hm hw
  ⟨h.measE,h.measErr,h.measOsc,hs.1,hs.2⟩

end GreedyEmpirical

#print axioms GreedyEmpirical.ObservedSite.windows
