module

public import TameBins.Goals
public import TameBins.LinksExist
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-!
# The count law and the contents law almost surely, as statements

`Surely` is `Likely` with probabilities of failure that have a finite sum over the sample sizes. This
gives almost sure statements for each coupling of the samples of different sizes, in particular for
the first `n` terms of one infinite sequence of independent observations.
See `oracle/notes/tame-almost-sure.md`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins
namespace Sure

/-! ### Properties of samples -/

/-- The probabilities of failure have a finite sum. The property need not be measurable. -/
def AllBut (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  Summable fun n : ℕ => (samples f n).real {X | ¬P n X}

variable {f : ℝ → ℝ} {D : Set ℝ} {P Q R : ∀ n : ℕ, (Fin n → ℝ) → Prop} {u : ℕ → ℝ}

theorem AllBut.of_bound (hu : Summable u)
    (h : ∀ᶠ n : ℕ in atTop, (samples f n).real {X | ¬P n X} ≤ u n) : AllBut f P := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  rw [AllBut, ← summable_nat_add_iff N]
  exact ((summable_nat_add_iff N).2 hu).of_nonneg_of_le (fun _ => measureReal_nonneg)
    fun n => hN _ (Nat.le_add_left N n)

theorem AllBut.tendsto (h : AllBut f P) :
    Tendsto (fun n : ℕ => (samples f n).real {X | ¬P n X}) atTop (𝓝 0) := h.tendsto_atTop_zero

/-- Two properties, a third one that holds almost surely, and what follows from them. -/
theorem AllBut.transfer (hf : Density f) (h : AllBut f P)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂samples f n, P n X → Q n X) : AllBut f Q := by
  refine AllBut.of_bound h ?_
  filter_upwards [hQ] with n hn
  have := hf.prob_samples n
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hn] with X hX h1 h2 using h1 (hX h2)

theorem AllBut.mono (hf : Density f) (h : AllBut f P) (hQ : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) :
    AllBut f Q := h.transfer hf (hQ.mono fun _ hn => ae_of_all _ hn)

theorem AllBut.and (hf : Density f) (h : AllBut f P) (h' : AllBut f Q) :
    AllBut f fun n X => P n X ∧ Q n X := by
  refine AllBut.of_bound (h.add h') (.of_forall fun n => ?_)
  have := hf.prob_samples n
  refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact not_and_or.1 hX

theorem AllBut.forall_finset (hf : Density f) {ι : Type*} (s : Finset ι)
    {P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : ∀ i ∈ s, AllBut f (P i)) :
    AllBut f fun n X => ∀ i ∈ s, P i n X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact AllBut.of_bound summable_zero (.of_forall fun n => by simp)
  | insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).and hf
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono hf (.of_forall fun n X hX => ?_)
    exact Finset.forall_mem_insert _ _ _ |>.2 hX

theorem AllBut.forall (hf : Density f) {ι : Type*} [Finite ι]
    {P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : ∀ i, AllBut f (P i)) :
    AllBut f fun n X => ∀ i, P i n X := by
  cases nonempty_fintype ι
  exact (AllBut.forall_finset hf Finset.univ fun i _ => h i).mono hf
    (.of_forall fun n X hX i => hX i (Finset.mem_univ i))

/-- **Borel and Cantelli, for each coupling.** The samples `X n` of the sizes `n` may depend on each
other in any way. -/
theorem AllBut.ae (hf : Density f) (h : AllBut f P) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ∀ n : ℕ, Ω → Fin n → ℝ} (hX : ∀ n, AEMeasurable (X n) μ)
    (hlaw : ∀ n, μ.map (X n) = samples f n) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, P n (X n ω) := by
  have h1 : ∀ n, μ {ω | ¬P n (X n ω)} ≤ ENNReal.ofReal ((samples f n).real {X | ¬P n X}) :=
    fun n => by
      have := hf.prob_samples n
      rw [ofReal_measureReal, ← hlaw n]
      exact Measure.le_map_apply (hX n) {Y | ¬P n Y}
  have h2 : ∑' n, μ {ω | ¬P n (X n ω)} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) h]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem h2] with ω hω
  exact hω.mono fun n hn => not_not.1 hn

/-! ### Properties of the best histograms -/

/-- There is a best histogram, and all of them have the property `A`, off events whose probabilities
have a finite sum. -/
def Surely (f : ℝ → ℝ) (D : Set ℝ) (A : ℕ → List ℕ → Prop) : Prop :=
  AllBut f fun n X => (best f D X).Nonempty ∧ ∀ c ∈ best f D X, A n c

theorem Surely.likely {A : ℕ → List ℕ → Prop} (h : Surely f D A) : Likely f D A := h.tendsto

/-- **Almost surely**, for one infinite sequence of independent observations. -/
theorem Surely.ae_seq (hf : Density f) {A : ℕ → List ℕ → Prop} (h : Surely f D A) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧ ∀ c ∈ best f D fun i : Fin n => ω i, A n c := by
  have := hf.prob
  have hm (n : ℕ) : Measurable fun (ω : ℕ → ℝ) (i : Fin n) => ω i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine AllBut.ae hf h (X := fun n (ω : ℕ → ℝ) (i : Fin n) => ω i) (fun n => (hm n).aemeasurable)
    fun n => ?_
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h1 : (fun (ω : ℕ → ℝ) (i : Fin n) => ω i) ⁻¹' univ.pi s =
      Set.pi (Finset.range n) fun i => if h : i < n then s ⟨i, h⟩ else univ := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio]
    exact ⟨fun h i hi => by simpa [hi] using h ⟨i, hi⟩, fun h i => by simpa using h i i.2⟩
  rw [Measure.map_apply (hm n) (.univ_pi hs), h1, Measure.infinitePi_pi _ fun i hi => ?_,
    Finset.prod_range]
  · simp
  · split_ifs
    exacts [hs _, .univ]

/-! ### The statements -/

/-- **The number and the contents of the bins, finite case, almost surely.** -/
def SureCountLaw : Prop := ∃ κ : ℝ, 0 < κ ∧ ∀ f D, Shape f → IsDomain f D →
  (∃ x, deriv f x ≠ 0) → Integrable (rate f) → 0 < ∫ x, rate f x ∧
    ∀ ε : ℝ, 0 < ε → Surely f D fun n c =>
      |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - κ * ∫ x, rate f x| ≤ ε ∧
      ∑' k, |share c (k + 1) - OracleCount.borelMass (k + 1)| ≤ ε

/-- **The contents of the bins, almost surely**, for the densities with index in `I`. The laws `π` are
those of `ContentsLaw`. -/
def SureContentsOn (I : Set ℝ≥0∞) : Prop := ∃ π : ℝ≥0∞ → ℕ → ℝ,
  (∀ p, 1 ≤ p → (∀ k, 0 ≤ π p k) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
  (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
  (∀ p, 3 / 2 ≤ p → ∀ k, 1 ≤ k → π p k = OracleCount.borelMass k) ∧
  (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ici 1)) ∧
  ∀ f D, Shape f → LogShape f → IsDomain f D → (∃ x, deriv f x ≠ 0) → index f ∈ I →
    ∀ ε : ℝ, 0 < ε → Surely f D fun _ c => ∑' k, |share c (k + 1) - π (index f) (k + 1)| ≤ ε

/-- **The contents law almost surely**, for all densities of the class. -/
def SureContentsLaw : Prop := SureContentsOn univ

theorem SureContentsLaw.contents (h : SureContentsLaw) : ContentsLaw := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := h
  exact ⟨π, h1, h2, h3, h4, fun f D hf hl hD hx ε hε =>
    (h5 f D hf hl hD hx (mem_univ _) ε hε).likely⟩

theorem SureCountLaw.count (h : SureCountLaw) : CountLaw := by
  obtain ⟨κ, hκ, h1⟩ := h
  refine ⟨κ, hκ, fun f D hf hD hx hi => ?_⟩
  obtain ⟨h2, h3⟩ := h1 f D hf hD hx hi
  exact ⟨h2, fun ε hε => (h3 ε hε).likely⟩

/-- **The distance tends to zero.** If `A ε` holds surely for each `ε`, then almost surely the numbers
`d n c` tend to zero, for all best histograms at once. -/
theorem ae_tendsto (hf : Density f) {d : ℕ → List ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Surely f D fun n c => d n c ≤ ε) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, d n c ≤ ε := by
  have h1 := ae_all_iff.2 fun j : ℕ => (h (1 / (j + 1)) (by positivity)).ae_seq hf
  filter_upwards [h1] with ω hω ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact (hω j).mono fun n hn => ⟨hn.1, fun c hc => (hn.2 c hc).trans hj.le⟩

end Sure
end TameBins
