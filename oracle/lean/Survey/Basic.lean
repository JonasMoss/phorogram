import SharpRisk.Main
import AlmostSure.Basic
import Budget.Defs
import SharpCount.Basic

/-! # The words of the survey

The statements in the folder `Survey` use the definitions of this file. Some files add their own at the top, and the
files on greedy splitting and trees use the models of the libraries, which they describe. The libraries behind the proofs have their own definitions. The second
half of the file proves that they are the same. A reader needs only the first half.

The setting is a sample from a density on [0,1] and a histogram whose bins may depend on the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey

/-! ## Densities and samples -/

/-- `f` is a probability density on [0,1] in H¹: it is absolutely continuous with a square integrable
derivative. It may have zeros and flat pieces. Its values outside [0,1] do not matter. -/
structure Density (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  smooth : AbsolutelyContinuousOnInterval f 0 1
  slope : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1

/-- `f` is not the uniform density. -/
def NotUniform (f : ℝ → ℝ) : Prop := ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1

/-- The law of one observation in `D` with density `f`. -/
def law (D : Set ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict D).withDensity fun x => ENNReal.ofReal (f x)

/-- A sample of `n` observations. -/
abbrev Sample (n : ℕ) := Fin n → ℝ

/-- The law of `n` independent observations with density `f` on [0,1]. -/
def samples (f : ℝ → ℝ) (n : ℕ) : Measure (Sample n) := Measure.pi fun _ => law (Icc 0 1) f

/-- The law of an infinite sequence of independent observations. -/
def sequences (f : ℝ → ℝ) : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => law (Icc 0 1) f

/-- The first `n` observations of a sequence. -/
def first (n : ℕ) (ω : ℕ → ℝ) : Sample n := fun i => ω i

/-! ## Histograms -/

/-- A finite set of bins. The pair `(l, r)` stands for the bin [l,r). -/
abbrev Bins := Finset (ℝ × ℝ)

/-- The bins cut [a,b) into finitely many pieces. -/
structure Cuts (a b : ℝ) (B : Bins) : Prop where
  proper : ∀ e ∈ B, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b
  cover : ∀ x ∈ Ico a b, ∃! e, e ∈ B ∧ x ∈ Ico e.1 e.2

/-- The bins cut [0,1) into finitely many pieces. -/
abbrev IsPartition (B : Bins) : Prop := Cuts 0 1 B

variable {n : ℕ}

/-- The number of observations in a bin. -/
def count (X : Sample n) (e : ℝ × ℝ) : ℕ := (Finset.univ.filter fun i => X i ∈ Ico e.1 e.2).card

/-- The histogram: its height on a bin is the number of observations there, divided by `n` and by the
length of the bin. -/
def hist (X : Sample n) (B : Bins) (x : ℝ) : ℝ :=
  ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => count X e / (n * (e.2 - e.1))) x

/-- The loss of an estimate `h` of `f` is ∫ (h - f)² over [0,1]. -/
def loss (f h : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (h x - f x) ^ 2

/-! ## The best histogram for the sample -/

/-- All partitions. -/
def partitions : Set Bins := {B | IsPartition B}

/-- The partitions with all their edges in `S`. -/
def edgesIn (S : Set ℝ) : Set Bins := {B | IsPartition B ∧ ∀ e ∈ B, e.1 ∈ S ∧ e.2 ∈ S}

/-- The partitions with at most `K` bins. -/
def atMost (K : ℕ) : Set Bins := {B | IsPartition B ∧ B.card ≤ K}

/-- The least loss at this sample over a class of partitions, chosen with `f` known. It is an infimum, and
it is 0 for a class without partitions. -/
def best (P : Set Bins) (f : ℝ → ℝ) (X : Sample n) : ℝ := ⨅ B : P, loss f (hist X B)

/-- The loss of the oracle: the least loss at this sample over all partitions. -/
abbrev oracle (f : ℝ → ℝ) (X : Sample n) : ℝ := best partitions f X

/-- The least mean loss of a partition that is fixed before the sample is drawn. -/
def fixedRisk (f : ℝ → ℝ) (n : ℕ) : ℝ := ⨅ B : partitions, ∫ X, loss f (hist X B) ∂samples f n

/-- A rule that computes a partition from the sample. It takes countably many values, each on a
measurable event, so that its loss is measurable. -/
structure IsRule (B : ∀ n, Sample n → Bins) : Prop where
  partition : ∀ n X, IsPartition (B n X)
  countable : ∀ n, (range (B n)).Countable
  event : ∀ n b, MeasurableSet {X | B n X = b}

/-! ## Limits -/

/-- The mean of the loss `L` has the size `a n^(-2/3)`. The mean exists for all large `n`. -/
def HasRisk (f : ℝ → ℝ) (L : ∀ n, Sample n → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ n in atTop, Integrable (L n) (samples f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂samples f n) atTop (𝓝 a)

/-- The loss `L` itself has the size `a n^(-2/3)` along almost every sequence of observations. -/
def HasLoss (f : ℝ → ℝ) (L : ∀ n, Sample n → ℝ) (a : ℝ) : Prop :=
  ∀ᵐ ω ∂sequences f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * L n (first n ω)) atTop (𝓝 a)

/-- With probability tending to one, `P` holds. -/
def Likely (f : ℝ → ℝ) (P : ∀ n, Sample n → Prop) : Prop :=
  Tendsto (fun n => samples f n {X | ¬ P n X}) atTop (𝓝 0)

/-- J(f) = ∫ (f|f'|)^(2/3). -/
def J (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)

/-- The constant of the oracle. `Survey.constant` says what it is: the least cost per unit of length of
a histogram for Brownian motion. -/
def C : ℝ := OracleCount.SharpRisk.sharpC

/-! ## The example

Every hypothesis on a density in the survey is checked for this one. -/

/-- The density ½ + x. -/
def line (x : ℝ) : ℝ := 1/2 + x

/-! ## The same definitions in the libraries -/

open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk

variable {f : ℝ → ℝ} {B : Bins} {K : ℕ}

theorem density_iff : Density f ↔ H1Density f :=
  ⟨fun h => ⟨h.smooth, h.slope, h.nonneg, h.mass⟩, fun h => ⟨h.nonneg, h.mass, h.ac, h.sq⟩⟩

theorem Density.h1 (h : Density f) : H1Density f := density_iff.mp h

theorem notUniform_iff : NotUniform f ↔ ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1 := by
  simp [NotUniform, and_assoc]

theorem unit_eq : volume.restrict (Icc (0:ℝ) 1) = GeneralPilot.unitVol := restrict_Ioc_eq_restrict_Icc.symm

theorem law_eq (f : ℝ → ℝ) : law (Icc 0 1) f = densLaw f := by
  rw [law, densLaw, restrict_Ioc_eq_restrict_Icc]

theorem samples_eq (f : ℝ → ℝ) (n : ℕ) : samples f n = sampleLaw f n := by
  simp only [samples, law_eq]; rfl

theorem sequences_eq (f : ℝ → ℝ) : sequences f = AlmostSure.seqLaw f := by
  simp only [sequences, law_eq]

theorem cuts_iff {a b : ℝ} : Cuts a b B ↔ AlmostSure.PartOn a b B := by
  constructor
  · intro h
    refine ⟨h.proper, fun e he d hd => ?_, fun t ht => (h.cover t ht).exists⟩
    by_contra! hc
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨he0, hel, he1⟩ := h.proper e he
    obtain ⟨hd0, hdl, hd1⟩ := h.proper d hd
    have hx : max e.1 d.1 ∈ Ico a b :=
      ⟨he0.trans (le_max_left _ _), max_lt (hel.trans_le he1) (hdl.trans_le hd1)⟩
    exact h1 ((h.cover _ hx).unique ⟨he, le_max_left _ _, max_lt hel h2⟩
      ⟨hd, le_max_right _ _, max_lt h3 hdl⟩)
  · intro h
    refine ⟨h.proper, fun x hx => ?_⟩
    obtain ⟨e, he, hxe⟩ := h.covers x hx
    refine ⟨e, ⟨he, hxe⟩, fun d ⟨hd, hxd⟩ => ?_⟩
    rcases h.sep d hd e he with h1 | h1 | h1
    · exact h1
    · exact absurd (hxd.2.trans_le h1) (not_lt.mpr hxe.1)
    · exact absurd (hxe.2.trans_le h1) (not_lt.mpr hxd.1)

theorem partitionOn_iff {S : ℝ → Prop} :
    PartitionOn S B ↔ IsPartition B ∧ ∀ e ∈ B, S e.1 ∧ S e.2 :=
  ⟨fun h => ⟨cuts_iff.mpr ⟨h.proper, h.sep, h.covers⟩, h.knots⟩, fun ⟨h, hS⟩ =>
    ⟨h.proper, hS, (cuts_iff.mp h).sep, (cuts_iff.mp h).covers⟩⟩

theorem isPartition_iff : IsPartition B ↔ FreePartition B := by
  simp [FreePartition, partitionOn_iff]

theorem count_eq (X : Sample n) (e : ℝ × ℝ) : (count X e : ℝ) / n = sampleMass X e.1 e.2 := by
  rw [sampleMass_card, count]

theorem hist_eq (X : Sample n) (B : Bins) : hist X B = histogram X B := by
  funext x
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sampleHeight, ← count_eq, div_div]

theorem loss_hist (f : ℝ → ℝ) (X : Sample n) (B : Bins) : loss f (hist X B) = histLoss f X B := by
  rw [hist_eq]; rfl

theorem loss_dist (f g : ℝ → ℝ) : loss f g = sqDist g f := rfl

theorem iInf_class {P Q : Bins → Prop} (h : ∀ B, P B ↔ Q B) (F : Bins → ℝ) :
    ⨅ B : {B // P B}, F B = ⨅ B : {B // Q B}, F B := by
  obtain rfl : P = Q := funext fun B => propext (h B)
  rfl

/-- The least loss over a class, when the class is given by a property of the library. -/
theorem best_eq {P : Set Bins} {Q : Bins → Prop} (h : ∀ B, B ∈ P ↔ Q B) (f : ℝ → ℝ) (X : Sample n) :
    best P f X = ⨅ B : {B // Q B}, histLoss f X B := by
  simp only [best, loss_hist]
  exact iInf_class h _

theorem oracle_eq (f : ℝ → ℝ) (X : Sample n) : oracle f X = oracleLoss f X :=
  best_eq (fun _ => isPartition_iff) f X

theorem best_edges (S : Set ℝ) (f : ℝ → ℝ) (X : Sample n) :
    best (edgesIn S) f X = knotLoss f X S :=
  best_eq (fun _ => partitionOn_iff.symm) f X

theorem best_atMost (K : ℕ) (f : ℝ → ℝ) (X : Sample n) :
    best (atMost K) f X = Budget.budgetLoss f X K :=
  best_eq (fun _ => and_congr_left' isPartition_iff) f X

theorem isRule_iff {B : ∀ n, Sample n → Bins} :
    IsRule B ↔ (∀ n X, FreePartition (B n X)) ∧ ∀ n, CountableRule (B n) :=
  ⟨fun h => ⟨fun n X => isPartition_iff.mp (h.partition n X), fun n => ⟨h.countable n, h.event n⟩⟩,
    fun h => ⟨fun n X => isPartition_iff.mpr (h.1 n X), fun n => (h.2 n).countable,
      fun n => (h.2 n).level⟩⟩

/-- The risk in the words of the libraries. -/
theorem hasRisk_iff {L : ∀ n, Sample n → ℝ} {a : ℝ} : HasRisk f L a ↔
    (∀ᶠ n in atTop, Integrable (L n) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂sampleLaw f n) atTop (𝓝 a) := by
  simp only [HasRisk, samples_eq]

/-- `Likely` is the notion of the libraries, where the event is asked to contain a measurable one. -/
theorem likely_iff (hf : Density f) {P : ∀ n, Sample n → Prop} : Likely f P ↔ SharpCount.WHP f P := by
  simp only [Likely, samples_eq]
  constructor
  · intro h δ hδ
    filter_upwards [h.eventually_le_const (ENNReal.ofReal_pos.mpr hδ)] with n hn
    refine ⟨(toMeasurable (sampleLaw f n) {X | ¬ P n X})ᶜ, (measurableSet_toMeasurable _ _).compl,
      ?_, fun X hX => ?_⟩
    · rw [compl_compl, measureReal_def, measure_toMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hδ.le hn
    · by_contra h1
      exact hX (subset_toMeasurable _ _ h1)
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    filter_upwards [h δ (by exact_mod_cast hδ)] with n h4
    obtain ⟨E, -, h2, h3⟩ := h4
    have := GeneralPilot.sampleLaw_prob hf.h1 n
    have h5 : {X | ¬ P n X} ⊆ Eᶜ := fun X hX hE => hX (h3 X hE)
    refine (measure_mono h5).trans (le_trans ?_ h1.le)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) δ.2).mpr h2

/-- If a limit is positive, the means exist from some n on. -/
theorem HasRisk.of_pos {L : ∀ n, Sample n → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂samples f n) atTop (𝓝 a)) :
    HasRisk f L a := by
  refine ⟨(h.eventually_const_lt ha).mono fun n hn => ?_, h⟩
  by_contra hi
  rw [integral_undef hi, mul_zero] at hn
  exact hn.false

theorem line_density : Density line := density_iff.mpr density_h1

theorem line_notUniform : NotUniform line := ⟨0, by simp, by norm_num [line]⟩

end Survey
