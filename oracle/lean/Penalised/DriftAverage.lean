module
public import Penalised.Drift
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

/-! Piecewise averages approximate the weak derivative in squared error.
The estimates are uniform over all disjoint families of sufficiently short
intervals, including families that cover only part of the support. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {f g : ℝ → ℝ} {l r : ℝ}

private theorem sq_centered (hl : l < r)
    (hi : IntervalIntegrable g volume l r)
    (hs : IntervalIntegrable (fun x => g x ^ 2) volume l r) (c : ℝ) :
    IntervalIntegrable (fun x => (g x - c)^2) volume l r ∧
    (∫ x in l..r, (g x - c)^2) =
      (∫ x in l..r, g x ^ 2) - 2*c*((r-l)*cellAverage g l r) + (r-l)*c^2 := by
  have he : (fun x => (g x-c)^2) = fun x => g x^2 - 2*c*g x + c^2 := by ext; ring
  have hj := hi.const_mul (2*c)
  rw [he]
  refine ⟨(hs.sub hj).add intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_add (hs.sub hj) intervalIntegrable_const,
    intervalIntegral.integral_sub hs hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, cellAverage,
    mul_div_cancel₀ _ (sub_pos.mpr hl).ne']

theorem cellBias_min (hl : l < r)
    (hi : IntervalIntegrable g volume l r)
    (hs : IntervalIntegrable (fun x => g x ^ 2) volume l r) (c : ℝ) :
    cellBias g l r ≤ ∫ x in l..r, (g x - c)^2 := by
  rw [cellBias,(sq_centered hl hi hs _).2,(sq_centered hl hi hs c).2]
  linarith [mul_nonneg (sub_nonneg.mpr hl.le) (sq_nonneg (cellAverage g l r - c))]

private theorem approx_deriv (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      IntervalIntegrable (fun x => (deriv f x - g x)^2) volume 0 1 ∧
      (∫ x in (0:ℝ)..1, (deriv f x - g x)^2) ≤ ε := by
  have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    hf.ac.intervalIntegrable_deriv
  have h2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf.sq)
  obtain ⟨g,hg,hg'⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) (by simpa using h2 : MemLp (deriv f) (ENNReal.ofReal 2)
      (volume.restrict (Ioc (0:ℝ) 1))) hε
  norm_num at hg'
  refine ⟨g,g.continuous, (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (h2.sub hg').integrable_sq,?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hg

theorem derivative_average_small (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ι : Type} [Fintype ι] {s t : ι → ℝ}, DisjointIntervals 0 1 s t →
      (∀ i, t i - s i < δ) → (∑ i, cellBias (deriv f) (s i) (t i)) < ε := by
  obtain ⟨g,hg,hi,hg'⟩ := approx_deriv hf (by positivity : 0 < ε/8)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (hg.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu _ (by positivity : 0 < √(ε/8))
  refine ⟨δ,hδ,?_⟩
  intro ι _ s t hd hmesh
  let G := fun x => 2*(deriv f x - g x)^2 + ε/4
  have hG : IntervalIntegrable G volume 0 1 := (hi.const_mul 2).add intervalIntegrable_const
  have hbound : (∫ x in (0:ℝ)..1, G x) < ε := by
    unfold G
    rw [intervalIntegral.integral_add (hi.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    linarith
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) ((hd.sum_integral_le zero_le_one hG
    (fun x => by unfold G; positivity)).trans_lt hbound)
  intro i _
  have hsub : uIcc (s i) (t i) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (hd.lt i).le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (hd.left i) (hd.right i)
  have hi' := hf.ac.intervalIntegrable_deriv.mono_set hsub
  have hs' := hf.sq.mono_set hsub
  refine (cellBias_min (hd.lt i) hi' hs' (g (s i))).trans
    (intervalIntegral.integral_mono_on (hd.lt i).le
      (sq_centered (hd.lt i) hi' hs' _).1 (hG.mono_set hsub) ?_)
  intro x hx
  have hx' := h x ⟨(hd.left i).trans hx.1,hx.2.trans (hd.right i)⟩
    (s i) ⟨hd.left i,(hd.lt i).le.trans (hd.right i)⟩ (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact lt_of_le_of_lt (by linarith [hx.2]) (hmesh i))
  rw [Real.dist_eq] at hx'
  have he := pow_le_pow_left₀ (abs_nonneg _) hx'.le 2
  rw [sq_abs,Real.sq_sqrt (by positivity)] at he
  unfold G
  nlinarith [sq_nonneg (deriv f x - g x - (g x - g (s i)))]

theorem derivative_average_tendsto (hf : H1Density f)
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] {s t : (n : ℕ) → ι n → ℝ}
    (hd : ∀ᶠ n in atTop, DisjointIntervals 0 1 (s n) (t n))
    (hm : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, t n i - s n i < δ) :
    Tendsto (fun n => ∑ i, cellBias (deriv f) (s n i) (t n i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := derivative_average_small hf hε
  filter_upwards [hd,hm δ hδ] with n hn hn'
  have hp : 0 ≤ ∑ i, cellBias (deriv f) (s n i) (t n i) :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg_of_forall
      (hn.lt i).le (fun _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact h hn hn'

/-- Summed version of the blockwise affine approximation. The bound K on
the prefactor holds on any fixed positive patch when n w³ stays bounded. -/
theorem truePath_sum_tendsto (hf : H1Density f)
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] {s : (n : ℕ) → ι n → ℝ}
    {w : ℕ → ℝ} {J K : ℝ} (hJ : 0 ≤ J)
    (hw : ∀ᶠ n in atTop, 0 < w n) (hw' : Tendsto w atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, DisjointIntervals 0 1 (s n) (fun i => s n i + w n*J))
    (hF : ∀ᶠ n in atTop, ∀ i, 0 < f (s n i) ∧ n*(w n)^3/f (s n i)*J ≤ K) :
    Tendsto (fun n => ∑ i, ⨆ y : Icc 0 J,
      w n * |truePath f n (s n i) (w n) (f (s n i)) y -
        √(n*(w n)^3/f (s n i))*cellAverage (deriv f) (s n i) (s n i+w n*J)*y|^2)
      atTop (𝓝 0) := by
  let t := fun n i => s n i + w n*J
  have hm (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ i, t n i - s n i < δ := by
    filter_upwards [(hw'.mul_const J).eventually (gt_mem_nhds (by simpa using hδ :
      (0:ℝ)*J < δ))] with n hn
    intro i
    simpa only [t,add_sub_cancel_left] using hn
  have ht := (derivative_average_tendsto hf hd hm).const_mul K
  rw [mul_zero] at ht
  have : Nonempty (Icc 0 J) := ⟨⟨0,le_rfl,hJ⟩⟩
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hw] with n hn
    refine Finset.sum_nonneg fun i _ => ?_
    exact Real.iSup_nonneg fun y => mul_nonneg hn.le (sq_nonneg _)
  · filter_upwards [hw,hd,hF] with n hn hD h
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (truePath_sup_error hf n (cellAverage (deriv f) (s n i) (t n i))
      (hD.left i) (hD.right i) hn (h i).1 hJ).trans
      (mul_le_mul_of_nonneg_right (h i).2
        (intervalIntegral.integral_nonneg_of_forall (hD.lt i).le (fun _ => sq_nonneg _)))

end OracleCount.Penalised
