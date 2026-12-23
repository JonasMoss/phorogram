module

public import Intrinsic
public import Intrinsic.Capped
public import Intrinsic.Rounded
public import Intrinsic.Reference
import Mathlib.Tactic

/-! A count-based residual rule with a hard bin cap. The price and the
truth comparator enter only in the proof of risk. -/

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic
open GeneralPilot Budget

abbrev Samples (n : ℕ) := Fin n → ℝ
abbrev Statistic := ∀ n : ℕ, Samples n → ℝ
abbrev Space := Lp ℝ 2 unitVol
def rate (n : ℕ) := (n:ℝ)^(2/3:ℝ)
def limitBins (l : ℝ) (n : ℕ) := max 1 ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊
def vector {n : ℕ} (X : Samples n) (B : Bins) : Space :=
  (histogram_memLp X B).toLp (histogram X B)

theorem root_loss {n : ℕ} {f : ℝ → ℝ} (hf : MemLp f 2 unitVol) (X : Samples n) (B : Bins) :
    √(histLoss f X B) = ‖vector X B - hf.toLp f‖ :=
  sqrt_sqDist (histogram_memLp X B) hf

/-- A singleton menu implements the regular fallback. -/
structure Design (l : ℝ) where
  pool : ℕ → Bins
  paths : ∀ n, Samples n → Finset Bins
  reads : ∀ n, Reads (pool n) (paths n)
  nonempty : ∀ n X, (paths n X).Nonempty
  valid : ∀ n X B, B ∈ paths n X → B ⊆ pool n ∧ FreePartition B ∧ B.card ≤ limitBins l n
  P : ∀ n, Samples n → Submodule ℝ Space
  proj : ∀ n X, (P n X).HasOrthogonalProjection
  trend : ∀ n, Reads (pool n) (P n)

attribute [instance] Design.proj

namespace Design
variable {l : ℝ} (d : Design l) {f : ℝ → ℝ}

def residual (n : ℕ) (X : Samples n) (B : Bins) :=
  ‖(d.P n X)ᗮ.starProjection (vector X B)‖^2

def Minimizes (score : ∀ n, Samples n → Bins → ℝ) (H : ∀ n, Samples n → Bins) : Prop :=
  ∀ n, Reads (d.pool n) (H n) ∧ CountableRule (H n) ∧
    ∀ X, H n X ∈ d.paths n X ∧ ∀ B ∈ d.paths n X, score n X (H n X) ≤ score n X B

/-- The finite range makes measurable fibers sufficient. Ties may depend
on the entire ordered sample, even at fixed counts. -/
def MeasurableMinimizer (H : ∀ n, Samples n → Bins) : Prop :=
  ∀ n, (∀ B, MeasurableSet {X | H n X = B}) ∧
    ∀ X, H n X ∈ d.paths n X ∧
      ∀ B ∈ d.paths n X, d.residual n X (H n X) ≤ d.residual n X B

theorem measurable_of_minimizes {H : ∀ n, Samples n → Bins}
    (hs : d.Minimizes d.residual H) : d.MeasurableMinimizer H :=
  fun n => ⟨(hs n).2.1.level,(hs n).2.2⟩

/-- Integrate the loss by partitioning sample space according to the
selected partition. Only the loss for a fixed partition needs to read counts. -/
theorem integrable_loss {n : ℕ} {B : Samples n → Bins}
    (hm : ∀ b, MeasurableSet {X | B X = b}) (hv : ∀ X, B X ∈ d.paths n X)
    (f : ℝ → ℝ) (μ : Measure (Samples n)) [IsFiniteMeasure μ] :
    Integrable (fun X => histLoss f X (B X)) μ := by
  classical
  have he : (fun X => histLoss f X (B X)) = fun X =>
      ∑ b ∈ (d.pool n).powerset, {Y | B Y = b}.indicator (fun Y => histLoss f Y b) X := by
    funext X
    rw [Finset.sum_eq_single_of_mem (B X) (Finset.mem_powerset.mpr (d.valid n X _ (hv X)).1)]
    · simp
    intro b _ hb
    exact Set.indicator_of_notMem (fun h : B X = b => hb h.symm) _
  rw [he]
  refine integrable_finsetSum _ fun b hb => Integrable.indicator ?_ (hm b)
  have hr : Reads (d.pool n) (fun _ : Samples n => b) := fun _ _ _ => rfl
  exact (hr.loss (fun _ => Finset.mem_powerset.mp hb) f).integrable μ

theorem fit :
    ∃ H, d.Minimizes d.residual H := by
  have aux (n : ℕ) (X Y : Samples n) (he : table (d.pool n) X = table (d.pool n) Y)
      (B) (hb : B ∈ d.paths n X) : d.residual n X B = d.residual n Y B := by
    have hv : vector X B = vector Y B := by
      unfold vector
      exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (same_hist he (d.valid n X B hb).1))
    have hp := d.trend n X Y he
    unfold residual
    rw [hv]
    congr 3
    have aux (P Q : Submodule ℝ Space) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
        (h : P = Q) : Pᗮ.starProjection = Qᗮ.starProjection := by subst Q; rfl
    exact aux _ _ hp
  choose H hr hc hm using fun n => select_menu _ _ (d.reads n) (d.nonempty n)
    (d.residual n) (aux n)
  exact ⟨H, fun n => ⟨hr n,hc n,hm n⟩⟩

theorem comparator (f : ℝ → ℝ) :
    ∃ C, d.Minimizes (fun _ X B => histLoss f X B) C := by
  choose C hr hc hm using fun n => select_menu _ _ (d.reads n) (d.nonempty n)
    (fun X B => histLoss f X B) (by
      intro X Y he B hb
      unfold histLoss
      rw [same_hist he (d.valid n X B hb).1])
  exact ⟨C, fun n => ⟨hr n,hc n,hm n⟩⟩

/-- A single feasible reference path controls the second moment. -/
def Reference (f : ℝ → ℝ) : Prop :=
  ∃ (R : ∀ n, Samples n → Bins) (M : ℝ), 0 < M ∧ ∀ n,
    Reads (d.pool n) (R n) ∧ (∀ X, R n X ∈ d.paths n X) ∧
    (∫ X, (rate n * histLoss f X (R n X))^2 ∂sampleLaw f n) ≤ M

/-- On singleton menus all errors can be set to zero. Otherwise the trend
is resolved by Q, whose projection of each eligible error is bounded by w. -/
structure Control (f : ℝ → ℝ) (hf : MemLp f 2 unitVol) (a v w : Statistic) : Prop where
  reads : ∀ n, Reads (d.pool n) (a n) ∧ Reads (d.pool n) (v n) ∧ Reads (d.pool n) (w n)
  angle : ∀ n X, 0 ≤ a n X ∧ a n X ≤ 1/2
  geometry : ∀ n X, (d.paths n X).card ≤ 1 ∨
    ∃ (Q : Submodule ℝ Space) (_ : Q.HasOrthogonalProjection),
      Resolves (d.P n X) Q (a n X) ∧ ‖(d.P n X)ᗮ.starProjection (hf.toLp f)‖ ≤ v n X ∧
      ∀ B ∈ d.paths n X, ‖Q.starProjection (vector X B - hf.toLp f)‖ ≤ w n X
  small : Tendsto (fun n => ∫ X, (a n X)^2 ∂sampleLaw f n) atTop (𝓝 0)
  bias : Tendsto (fun n => rate n * ∫ X, (v n X)^2 ∂sampleLaw f n) atTop (𝓝 0)
  noise : Tendsto (fun n => rate n * ∫ X, (w n X)^2 ∂sampleLaw f n) atTop (𝓝 0)

/-- The oracle on the feasible menu has bounded scaled second moment
and attains the unrestricted budget limit in expectation. -/
theorem comparator_estimates (hl : 0 < l) (h : H1Density f)
    {A : Menu} (ha : PriceAccess f A)
    (keep : ∀ n X B, FreePartition B → A n X B → B.card ≤ limitBins l n → B ∈ d.paths n X)
    (hr : d.Reference f)
    {C : ∀ n, Samples n → Bins} (hh : d.Minimizes (fun _ X B => histLoss f X B) C) :
    (∃ M : ℝ, 0 < M ∧ ∀ n, (∫ X, (rate n * histLoss f X (C n X))^2 ∂sampleLaw f n) ≤ M) ∧
    Tendsto (fun n => rate n * ∫ X, histLoss f X (C n X) ∂sampleLaw f n)
      atTop (𝓝 (budgetG f l)) := by
  have hp := sampleLaw_prob h
  obtain ⟨R,M,hM,hR⟩ := hr
  let o : Statistic := fun n X => histLoss f X (C n X)
  have io (n) : Reads (d.pool n) (o n) :=
    (hh n).1.loss (fun X => (d.valid n X _ ((hh n).2.2 X).1).1) f
  have i2 (n) : Integrable (fun X => (rate n * o n X)^2) (sampleLaw f n) :=
    Reads.integrable (D := d.pool n) (by intro X Y he; beta_reduce; rw [io n X Y he]) _
  have bound (n) : (∫ X, (rate n * o n X)^2 ∂sampleLaw f n) ≤ M := by
    have ir := (hR n).1.loss (fun X => (d.valid n X _ ((hR n).2.1 X)).1) f
    refine le_trans (integral_mono (i2 n) (Reads.integrable (D := d.pool n) ?_ _) ?_) (hR n).2.2
    · intro X Y he
      have eq : histLoss f X (R n X) = histLoss f Y (R n Y) := ir X Y he
      beta_reduce
      rw [eq]
    · intro X
      have ht : 0 ≤ rate n := by unfold rate; positivity
      exact pow_le_pow_left₀ (mul_nonneg ht (histLoss_nonneg _ _ _))
        (mul_le_mul_of_nonneg_left (((hh n).2.2 X).2 _ ((hR n).2.1 X)) ht) 2
  have ho := ha.mean h hl o hM (Eventually.of_forall fun n =>
    ⟨(io n).integrable _,i2 n,bound n⟩) (by
      filter_upwards [cube_tendsto.eventually_ge_atTop (1/l)] with n hn
      rw [div_le_iff₀ hl] at hn
      have hj : 0 < ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ := Nat.floor_pos.mpr (by rw [mul_comm]; exact hn)
      refine ae_of_all _ fun X => ?_
      obtain ⟨_,hb,hk⟩ := d.valid n X _ ((hh n).2.2 X).1
      rw [limitBins,max_eq_right hj] at hk
      exact ⟨budgetLoss_le f X hb hk,fun B hf hB hk' => ((hh n).2.2 X).2 B
        (keep n X B hf hB (hk'.trans (le_max_right _ _)))⟩)
  exact ⟨⟨M,hM,bound⟩,ho⟩

/-- Separate the quality of the feasible menu from the projection estimates. -/
def SharpMenu (f : ℝ → ℝ) : Prop :=
  ∃ C, d.Minimizes (fun _ X B => histLoss f X B) C ∧
    (∃ M : ℝ, 0 < M ∧ ∀ n, (∫ X, (rate n * histLoss f X (C n X))^2 ∂sampleLaw f n) ≤ M) ∧
    Tendsto (fun n => rate n * ∫ X, histLoss f X (C n X) ∂sampleLaw f n)
      atTop (𝓝 (budgetG f l))

private theorem transfer_risk (h : H1Density f) (menu : d.SharpMenu f)
    {a v w : Statistic} (hc : d.Control f (h1_memLp h) a v w)
    {H : ∀ n, Samples n → Bins} (hs : d.MeasurableMinimizer H)
    (hi : ∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) :
    Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
      atTop (𝓝 (budgetG f l)) := by
  have hp := sampleLaw_prob h
  obtain ⟨C,hh,⟨M,hM,bound⟩,ho⟩ := menu
  let o : Statistic := fun n X => histLoss f X (C n X)
  let s : Statistic := fun n X => histLoss f X (H n X)
  have io (n) : Reads (d.pool n) (o n) :=
    (hh n).1.loss (fun X => (d.valid n X _ ((hh n).2.2 X).1).1) f
  have i2 (n) : Integrable (fun X => (rate n * o n X)^2) (sampleLaw f n) :=
    Reads.integrable (D := d.pool n) (by intro X Y he; beta_reduce; rw [io n X Y he]) _
  let u : Statistic := fun n X => (a n X * √(o n X))^2
  have iu (n) : Integrable (u n) (sampleLaw f n) :=
    Reads.integrable (D := d.pool n) (by
      intro X Y he
      unfold u
      rw [(hc.reads n).1 X Y he,io n X Y he]) _
  have ia (n) : Integrable (fun X => a n X ^ 2) (sampleLaw f n) :=
    Reads.integrable (D := d.pool n) (by intro X Y he; beta_reduce; rw [(hc.reads n).1 X Y he]) _
  have iv (n) : Integrable (fun X => v n X ^ 2) (sampleLaw f n) :=
    Reads.integrable (D := d.pool n) (by intro X Y he; beta_reduce; rw [(hc.reads n).2.1 X Y he]) _
  have iw (n) : Integrable (fun X => w n X ^ 2) (sampleLaw f n) :=
    Reads.integrable (D := d.pool n) (by intro X Y he; beta_reduce; rw [(hc.reads n).2.2 X Y he]) _
  have ht (n) : 0 ≤ rate n := by unfold rate; positivity
  have osq (n X) : √(o n X)^2 = o n X := Real.sq_sqrt (histLoss_nonneg _ _ _)
  have leak := leakage_limit a (fun n X => √(o n X)) M hM
    (fun n X => (hc.angle n X).2.trans (by norm_num)) (fun n X => (hc.angle n X).1) ia
    (fun n => by simp only [osq]; exact i2 n) iu ht hc.small
    (fun n => by simp only [osq]; exact bound n)
  have small := combine_errors iu iv iw leak hc.bias hc.noise
  refine (risk_transfer (s := s) (o := o)
    (d := fun n X => 3 * (u n X + 4 * v n X ^ 2 + w n X ^ 2)) ht
    hi (fun n => (io n).integrable _)
    (fun n => (((iu n).add ((iv n).const_mul 4)).add (iw n)).const_mul 3)
    (fun _ _ => histLoss_nonneg _ _ _) (fun _ _ => by unfold u; positivity)
    (fun n X => ((hh n).2.2 X).2 _ ((hs n).2 X).1) ?_ ho small).2
  intro n X
  obtain ⟨hH,hmin⟩ := (hs n).2 X
  have hC := ((hh n).2.2 X).1
  rcases hc.geometry n X with he | ⟨Q,hQ,hangle,hv,hw⟩
  · have eq := Finset.card_le_one.mp he _ hH _ hC
    unfold s o
    rw [eq]
    exact le_add_of_nonneg_right (by positivity)
  have hb := root_bound (d.P n X) Q (f := (h1_memLp h).toLp f)
    (H := vector X (H n X)) (C := vector X (C n X))
    (hc.angle n X).1 (hc.angle n X).2 hangle (hmin _ hC)
  unfold s u o
  rw [root_loss (h1_memLp h),root_loss (h1_memLp h)]
  refine hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv
    (by norm_num : (0:ℝ) ≤ 2))) (hw _ hH)) ?_
  apply Real.le_sqrt_of_sq_le
  generalize a n X * ‖vector X (C n X) - (h1_memLp h).toLp f‖ = z
  nlinarith only [sq_nonneg (z - 2*v n X), sq_nonneg (z - w n X), sq_nonneg (2*v n X - w n X)]

/-- Any measurable residual minimizer inherits the menu oracle's limit
under the angle, trend bias and projected noise estimates. -/
theorem transfer (hl : 0 < l) (h : H1Density f) (menu : d.SharpMenu f)
    {a v w : Statistic} (hc : d.Control f (h1_memLp h) a v w)
    {H : ∀ n, Samples n → Bins} (hs : d.MeasurableMinimizer H) :
      (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) ∧
      Tendsto (fun n => rate n * ∫ X, (histLoss f X (H n X) -
        budgetLoss f X (limitBins l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  have hp := sampleLaw_prob h
  have hi (n) := d.integrable_loss (hs n).1 (fun X => ((hs n).2 X).1) f (sampleLaw f n)
  have ht := d.transfer_risk h menu hc hs hi
  refine ⟨hi,ht,?_⟩
  have he := ht.sub (budget_tendsto h hl).1
  rw [sub_self] at he
  obtain ⟨D, -, hD⟩ := budgetLoss_bdd h
  refine he.congr' ?_
  filter_upwards [cube_tendsto.eventually_ge_atTop (1/l),eventually_gt_atTop 0] with n hn hn'
  rw [div_le_iff₀ hl] at hn
  have hj : 0 < ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ := Nat.floor_pos.mpr (by rw [mul_comm]; exact hn)
  have io (K : ℕ) : Integrable (fun X => budgetLoss f X K) (sampleLaw f n) := by
    refine (integrable_const D).mono' (measurable_budgetLoss h hn' K).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (budgetLoss_nonneg _ _ _)]
    exact hD n hn' X K
  rw [integral_sub (hi n) (io _),limitBins,max_eq_right hj,mul_sub]
  rfl

theorem sharpMenu_of_access (hl : 0 < l) (h : H1Density f)
    {A : Menu} (ha : PriceAccess f A)
    (keep : ∀ n X B, FreePartition B → A n X B → B.card ≤ limitBins l n → B ∈ d.paths n X)
    (hr : d.Reference f) : d.SharpMenu f := by
  obtain ⟨C,hh⟩ := d.comparator f
  exact ⟨C,hh,d.comparator_estimates hl h ha keep hr hh⟩

theorem risk (hl : 0 < l) (h : H1Density f)
    {A : Menu} (ha : PriceAccess f A)
    (keep : ∀ n X B, FreePartition B → A n X B → B.card ≤ limitBins l n → B ∈ d.paths n X)
    (hr : d.Reference f)
    {a v w : Statistic} (hc : d.Control f (h1_memLp h) a v w)
    {H : ∀ n, Samples n → Bins} (hs : d.Minimizes d.residual H) :
    Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
      atTop (𝓝 (budgetG f l)) := by
  exact (d.transfer hl h (d.sharpMenu_of_access hl h ha keep hr) hc
    (d.measurable_of_minimizes hs)).2.1

/-- The estimator is fixed before choosing the density, comparison paths
or error bounds. Both limits use the unrestricted hard-budget oracle. -/
theorem attainment (hl : 0 < l) :
    ∃ H, d.Minimizes d.residual H ∧
      (∀ n X, FreePartition (H n X) ∧ (H n X).card ≤ limitBins l n) ∧
      ∀ f : ℝ → ℝ, ∀ h : H1Density f, ∀ A : Menu, Repairs f A →
      (∀ n X B, FreePartition B → A n X B → B.card ≤ limitBins l n → B ∈ d.paths n X) →
      d.Reference f → ∀ a v w, d.Control f (h1_memLp h) a v w →
      (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) ∧
      Tendsto (fun n => rate n * ∫ X, (histLoss f X (H n X) -
        budgetLoss f X (limitBins l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨H,hs⟩ := d.fit
  refine ⟨H,hs,fun n X => (d.valid n X _ ((hs n).2.2 X).1).2,?_⟩
  intro f h A ha hk hr a v w hc
  exact d.transfer hl h (d.sharpMenu_of_access hl h (ha.access h) hk hr) hc
    (d.measurable_of_minimizes hs)

end Design

/-- Input before imposing the cap. The fallback need not contain the
mandatory cuts. It is used only when no admissible path fits. -/
structure GridMenu (l : ℝ) where
  pool : ℕ → Bins
  paths : ∀ n, Samples n → Finset Bins
  reads : ∀ n, Reads (pool n) (paths n)
  valid : ∀ n X B, B ∈ paths n X → B ⊆ pool n ∧ FreePartition B
  fallback : ℕ → Bins
  safe : ∀ n, fallback n ⊆ pool n ∧ FreePartition (fallback n) ∧
    (fallback n).card ≤ limitBins l n
  P : ∀ n, Samples n → Submodule ℝ Space
  proj : ∀ n X, (P n X).HasOrthogonalProjection
  trend : ∀ n, Reads (pool n) (P n)

namespace GridMenu
variable {l : ℝ} (g : GridMenu l)

def capped : Design l where
  pool := g.pool
  paths n X := restrictBins (g.paths n X) (limitBins l n) (g.fallback n)
  reads n := (g.reads n).restrict _ _
  nonempty n X := (restrictBins_valid (g.valid n X) (g.safe n)).1
  valid n X := (restrictBins_valid (g.valid n X) (g.safe n)).2.1
  P := g.P
  proj := g.proj
  trend := g.trend

/-- The same rule works for all densities satisfying the three grid estimates. -/
theorem attainment (hl : 0 < l) :
    ∃ H, g.capped.Minimizes g.capped.residual H ∧
      (∀ n X, FreePartition (H n X) ∧ (H n X).card ≤ limitBins l n) ∧
      ∀ f : ℝ → ℝ, ∀ h : H1Density f,
      Repairs f (fun n X B => B ∈ g.paths n X) → g.capped.Reference f →
      ∀ a v w, g.capped.Control f (h1_memLp h) a v w →
      (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) ∧
      Tendsto (fun n => rate n * ∫ X, (histLoss f X (H n X) -
        budgetLoss f X (limitBins l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨H,hs,hv,hr⟩ := g.capped.attainment hl
  exact ⟨H,hs,hv,fun f h ha => hr f h _ ha (fun _ _ _ _ hb hk => restrictBins_keep _ hb hk)⟩

theorem cases_paths (n : ℕ) (X : Samples n) :
    (g.capped.paths n X).card ≤ 1 ∨ ∀ B ∈ g.capped.paths n X, B ∈ g.paths n X :=
  (restrictBins_valid (g.valid n X) (g.safe n)).2.2

theorem keep (n : ℕ) (X : Samples n) (B : Bins) (hb : B ∈ g.paths n X)
    (hk : B.card ≤ limitBins l n) : B ∈ g.capped.paths n X :=
  restrictBins_keep _ hb hk

theorem fallback_mem (n : ℕ) (X : Samples n)
    (h : ∀ B ∈ g.paths n X, B.card ≤ limitBins l n → g.fallback n ∈ g.paths n X) :
    g.fallback n ∈ g.capped.paths n X := by
  classical
  change g.fallback n ∈ restrictBins (g.paths n X) (limitBins l n) (g.fallback n)
  by_cases ht : ((g.paths n X).filter (fun B => B.card ≤ limitBins l n)).Nonempty
  · obtain ⟨B,hB⟩ := ht
    obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hB
    exact restrictBins_keep _ (h B hb hk) (g.safe n).2.2
  · simp [restrictBins,ht]

end GridMenu
end OracleCount.Intrinsic

namespace OracleCount.Intrinsic.Dyadic
open GeneralPilot Budget OracleCount.Intrinsic.Cuts

variable {l : ℝ} {n : ℕ} {f : ℝ → ℝ}

def nodes (n : ℕ) := insert (1:ℝ) (points (level n + extra n))

def pool (n : ℕ) : Bins := (nodes n ×ˢ nodes n) ∪ fineBins n

theorem pool_reads (n : ℕ) : Reads (pool n) (counts (n := n)) := by
  intro X Y he
  apply counts_reads n X Y
  funext e
  exact congrFun he ⟨e.val,Finset.mem_union_right _ e.property⟩

open Classical in
@[irreducible] def paths (n : ℕ) (i : Scale n) : Finset Bins :=
  (pool n).powerset.filter fun B => FreePartition B ∧ Intrinsic.Cuts.OnGrid n B ∧ Pinned (points (depth i)) B

theorem path_iff {B : Bins} {i : Scale n} :
    B ∈ paths n i ↔ FreePartition B ∧ Intrinsic.Cuts.OnGrid n B ∧ Pinned (points (depth i)) B := by
  classical
  rw [paths,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro e he
  obtain ⟨hl,hr⟩ := h.2.1 e he
  exact Finset.mem_union_left _ (Finset.mem_product.mpr
    ⟨Finset.mem_insert.mpr hl.symm,Finset.mem_insert.mpr hr.symm⟩)

/-- Even with count-selected mandatory cuts, the grid contains an
asymptotically optimal witness at the exact integer cap with high
probability. This is an oracle comparison, before residual selection. -/
theorem capped_witness (h : H1Density f) (hl : 0 < l) {ε : ℝ} (he : 0 < ε) :
    SharpCount.WHP f fun n X => ∃ B ∈ paths n (rule n X),
      B.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ ∧
      |rate n * histLoss f X B - budgetG f l| ≤ ε ∧
      rate n * (histLoss f X B - budgetLoss f X ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊) ∈ Set.Icc 0 ε := by
  have hu := (Rounding.price_access h).capped h hl (half_pos he)
  have hd := (budget_tendsto h hl).2 _ (half_pos he)
  refine (hu.and (SharpCount.WHP.of_mostly fun _ hp => hd.mostly hp)).transfer ?_
  filter_upwards with n X hx
  obtain ⟨⟨B,hB,ha,hk,hc⟩,ho⟩ := hx
  have hb := budgetLoss_le f X hB hk
  have hs := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
  have hlow := (abs_le.mp ho).1
  refine ⟨B,path_iff.mpr ⟨hB,ha⟩,hk,?_,?_⟩
  · unfold rate
    rw [abs_le]
    constructor <;> linarith
  · rw [rate,mul_sub]
    exact ⟨sub_nonneg.mpr hs,by linarith⟩

def regularPath (l : ℝ) (n : ℕ) :=
  Regular.partition (Regular.count n (limitBins l n))

theorem regular_grid (l : ℝ) (n : ℕ) : Intrinsic.Cuts.OnGrid n (regularPath l n) :=
  Regular.grid (min_le_left _ _)

theorem regular_safe (l : ℝ) (n : ℕ) :
    regularPath l n ⊆ pool n ∧ FreePartition (regularPath l n) ∧
      (regularPath l n).card ≤ limitBins l n := by
  have hp := Regular.positive n (limitBins l n)
  refine ⟨?_,Regular.free hp,(Regular.size hp).trans_le (Regular.within n (show 1 ≤ limitBins l n from le_max_left _ _))⟩
  intro e he
  obtain ⟨hl,hr⟩ := regular_grid l n e he
  exact Finset.mem_union_left _ (Finset.mem_product.mpr
    ⟨Finset.mem_insert.mpr hl.symm,Finset.mem_insert.mpr hr.symm⟩)

/-- Only the trend spaces are parameters. The fallback is the largest
regular dyadic histogram within the cap and base resolution. -/
structure Model (l : ℝ) where
  trend : ∀ n, Scale n → Submodule ℝ Space
  proj : ∀ n i, (trend n i).HasOrthogonalProjection

attribute [instance] Model.proj

namespace Model
variable (m : Model l)

def grid : GridMenu l where
  pool := pool
  paths n X := paths n (rule n X)
  reads n X Y he := congrArg (fun c => paths n (select n c)) (pool_reads n X Y he)
  valid n X B hb := by
    classical
    refine ⟨?_,(path_iff.mp hb).1⟩
    rw [paths] at hb
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
  fallback := regularPath l
  safe := regular_safe l
  P n X := m.trend n (rule n X)
  proj n X := m.proj n _
  trend n X Y he := congrArg (fun c => m.trend n (select n c)) (pool_reads n X Y he)

theorem grid_paths (n : ℕ) (X : Samples n) : m.grid.paths n X = paths n (rule n X) := rfl

theorem regular_mem (n : ℕ) (X : Samples n) :
    regularPath l n ∈ m.grid.capped.paths n X := by
  apply m.grid.fallback_mem
  intro B hb hk
  rw [m.grid_paths,path_iff] at hb ⊢
  exact ⟨(regular_safe l n).2.1,regular_grid l n,Regular.feasible hb.1 hb.2.2 hk⟩

theorem reference (hl : 0 < l) (h : H1Density f) : m.grid.capped.Reference f := by
  refine ⟨fun n _ => regularPath l n,2 * ((1 + 2/l)^2 * Regular.energy f)^2 + 768,
    by positivity,fun n => ⟨fun _ _ _ => rfl,m.regular_mem n,?_⟩⟩
  exact Regular.scaled_second h hl (le_max_right _ _)

theorem sharpMenu (hl : 0 < l) (h : H1Density f) : m.grid.capped.SharpMenu f := by
  refine m.grid.capped.sharpMenu_of_access hl h (Rounding.price_access h) ?_ (m.reference hl h)
  intro n X B hB ha hk
  apply m.grid.keep n X B _ hk
  rw [m.grid_paths,path_iff]
  exact ⟨hB,ha⟩

/-- The best empirical histogram on the capped, count-selected grid
(including fallback) attains the budget curve in mean. No angle or
projection estimates are needed for this truth-dependent choice. -/
theorem oracle_mean (hl : 0 < l) (h : H1Density f) :
    ∃ C, m.grid.capped.Minimizes (fun _ X B => histLoss f X B) C ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (C n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) := by
  obtain ⟨C,hC,_,ht⟩ := m.sharpMenu hl h
  exact ⟨C,hC,ht⟩

/-- Deterministic geometry only. The biased line and subblock noise
estimates in expectation are supplied by the finite-cell results.
At zero observations the cap forces the singleton fallback. -/
def Geometry (h : H1Density f) : Prop :=
  ∀ n, 0 < n → ∀ X, ∀ A B : ℕ → ℝ,
    ∃ (Q : Submodule ℝ Space) (_ : Q.HasOrthogonalProjection),
      Resolves (m.trend n (rule n X)) Q (angle (rule n X)) ∧
      ‖(m.trend n (rule n X))ᗮ.starProjection ((h1_memLp h).toLp f)‖ ≤
        √((layout (rule n X)).lineLoss (ext f) A B) ∧
      ∀ P ∈ m.grid.paths n X, ‖Q.starProjection (vector X P - (h1_memLp h).toLp f)‖ ≤
        fluctuation h (counts X)

theorem control (h : H1Density f) (hg : m.Geometry h) :
    ∃ a v w, m.grid.capped.Control f (h1_memLp h) a v w := by
  obtain ⟨A,B,ht⟩ := count_bias h
  let err (n) (i : Scale n) := (layout i).lineLoss (ext f) (A n i) (B n i)
  refine ⟨fun n X => angle (rule n X),fun n X => √(err n (rule n X)),
    fun _ X => fluctuation h (counts X),?_,?_,?_,count_angle h,?_,count_noise h⟩
  · intro n
    exact ⟨fun X Y he => congrArg (fun c => angle (select n c)) (pool_reads n X Y he),
      fun X Y he => congrArg (fun c => √(err n (select n c))) (pool_reads n X Y he),
      fun X Y he => congrArg (fluctuation h) (pool_reads n X Y he)⟩
  · intro n X
    unfold angle
    refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
    exact le_self_pow₀ (by norm_num) (by unfold split; omega)
  · intro n X
    rcases m.grid.cases_paths n X with he | he
    · exact Or.inl he
    have hn : 0 < n := by
      obtain ⟨P,hP⟩ := m.grid.capped.nonempty n X
      have hk := (m.grid.capped.valid n X P hP).2.2
      have hp := he P hP
      rw [m.grid_paths,path_iff] at hp
      have hcard := Regular.pins_card hp.1 hp.2.2
      have hd : 2 ≤ (2:ℕ)^depth (rule n X) :=
        Nat.le_self_pow (by unfold depth split; omega) 2
      by_contra! hzero
      have hz : n = 0 := by omega
      simp [limitBins,hz] at hk
      omega
    obtain ⟨Q,hQ,h1,h2,h3⟩ := hg n hn X (A n (rule n X)) (B n (rule n X))
    right
    refine ⟨Q,hQ,h1,h2,?_⟩
    intro P hp
    apply h3
    exact he P hp
  · refine ht.congr fun n => ?_
    have hn (X : Samples n) : 0 ≤ err n (rule n X) := line_nonneg _ _ _
    simp_rw [Real.sq_sqrt (hn _)]
    rfl

theorem every_minimizer (hl : 0 < l) {H : ∀ n, Samples n → Bins}
    (hs : m.grid.capped.MeasurableMinimizer H) :
      (∀ n X, FreePartition (H n X) ∧ (H n X).card ≤ limitBins l n) ∧
      ∀ f : ℝ → ℝ, ∀ h : H1Density f, m.Geometry h →
      (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) ∧
      Tendsto (fun n => rate n * ∫ X, (histLoss f X (H n X) -
        budgetLoss f X (limitBins l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  refine ⟨fun n X => (m.grid.capped.valid n X _ ((hs n).2 X).1).2,fun f h hg => ?_⟩
  obtain ⟨a,v,w,hc⟩ := m.control h hg
  exact m.grid.capped.transfer hl h (m.sharpMenu hl h) hc hs

theorem attainment (hl : 0 < l) :
    ∃ H, m.grid.capped.Minimizes m.grid.capped.residual H ∧
      (∀ n X, FreePartition (H n X) ∧ (H n X).card ≤ limitBins l n) ∧
      ∀ f : ℝ → ℝ, ∀ h : H1Density f, m.Geometry h →
      (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) ∧
      Tendsto (fun n => rate n * ∫ X, (histLoss f X (H n X) -
        budgetLoss f X (limitBins l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨H,hs⟩ := m.grid.capped.fit
  exact ⟨H,hs,m.every_minimizer hl (m.grid.capped.measurable_of_minimizes hs)⟩

end Model
end OracleCount.Intrinsic.Dyadic
