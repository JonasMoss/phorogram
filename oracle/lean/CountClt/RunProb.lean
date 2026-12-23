module

public import CountClt.Cutter
public import H1Counts.Public
import Mathlib.Tactic

/-! # Rows without a cut

Lemma 5 of `oracle/notes/clt-lean.md`. In a row of k blocks there is a block with a cut, up to a
probability of C exp(-c√k). The cut serves two configurations with the same data in the row. The
second one may have a law with a bounded drift.

Proof. Let q = ⌊√k⌋. Take about q/3 blocks of the row that have disjoint neighbourhoods of q blocks
on each side. The event of the block and the guards inside its neighbourhood have probability at
least p/2, and these events are independent. A guard fails further away with probability at most
C exp(-cq). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {b p : ℝ}

/-- W has the counts of the Poisson sample with law μ and mean size n. -/
def HasCounts {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (W : Ω → Batch) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (n : ℕ) : Prop :=
  Measurable[_, countField (Ico 0 1)] W ∧
    ∀ E, MeasurableSet[countField (Ico 0 1)] E → Q (W ⁻¹' E) = poissonSample μ n E

/-! ### Tails of the noise for a density on [0,1] -/

theorem noise_ext (w : Batch) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    noise (ext f) n w x y = noise f n w x y := by
  unfold noise
  rw [intervalIntegral.integral_congr fun t ht => ext_eq ?_]
  rw [uIcc_of_le hxy] at ht
  exact ⟨hx.trans ht.1, ht.2.trans hy⟩

/-- The noise depends on the counts only. -/
theorem noise_congr {A : Set ℝ} {w w' : Batch}
    (h : ∀ S, MeasurableSet S → S ⊆ A → countIn S w' = countIn S w) {x y : ℝ}
    (hA : Ico x y ⊆ A) : noise f n w' x y = noise f n w x y := by
  unfold noise cnt
  rw [h _ measurableSet_Ico hA]

/-- A density of the class is bounded. -/
theorem H1Density.exists_le (h : H1Density f) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (0:ℝ) 1, f x ≤ L := by
  have hf := h.dens
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hf.cont.continuousOn
  have hL' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ L := fun x hx => hL (mem_image_of_mem _ hx)
  exact ⟨L, (hf.nonneg 0).trans (hL' 0 ⟨le_rfl, zero_le_one⟩),
    fun x hx => by rw [← ext_eq (f := f) hx]; exact hL' x hx⟩

/-- `guard_tail` with one constant for all laws and all densities up to L. -/
theorem noise_tails_unif {L : ℝ} (hL0 : 0 ≤ L) : ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ f : ℝ → ℝ, H1Density f → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ L) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f → ∀ n : ℕ, 0 < n → ∀ D : ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → ∀ B q : ℝ, ∃ E : Set Batch,
        MeasurableSet[countField (Ico u v)] E ∧
        (poissonSample ν n).real E ≤
          2*tailConst Λ*Real.exp (-(tailRate Λ*(B + q/2 - 2*D))) ∧
        ∀ w ∉ E, ∀ s ∈ Icc u v,
          (q ≤ (n:ℝ)^(1/3:ℝ)*(s-u) → |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u)) ∧
          (q ≤ (n:ℝ)^(1/3:ℝ)*(v-s) → |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s)) := by
  refine ⟨2*L, by positivity, fun f h hL ν _ hν n hn D hD u v hu huv hv B q => ?_⟩
  have hf := h.dens
  have hL' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ L := fun x hx => by rw [ext_eq hx]; exact hL x hx
  rw [← h.law_ext] at hν hD
  obtain ⟨E, m, hp, c⟩ := guard_tail hf (Λ := 2*L) (by positivity) hu huv hv hn
    (fun x y hx hxy hy => density_bound hf hL' hν (hu.trans hx) hxy (hy.trans hv)) hD B q
  refine ⟨E, m, hp, fun w hw s hs => ?_⟩
  have := c w hw s hs
  rwa [noise_ext w hu hs.1 (hs.2.trans hv), noise_ext w (hu.trans hs.1) hs.2 hv] at this

/-- `noise_tails_unif` for one density. -/
theorem noise_tails (h : H1Density f) : ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f → ∀ n : ℕ, 0 < n → ∀ D : ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → ∀ B q : ℝ, ∃ E : Set Batch,
        MeasurableSet[countField (Ico u v)] E ∧
        (poissonSample ν n).real E ≤
          2*tailConst Λ*Real.exp (-(tailRate Λ*(B + q/2 - 2*D))) ∧
        ∀ w ∉ E, ∀ s ∈ Icc u v,
          (q ≤ (n:ℝ)^(1/3:ℝ)*(s-u) → |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u)) ∧
          (q ≤ (n:ℝ)^(1/3:ℝ)*(v-s) → |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s)) := by
  obtain ⟨L, hL0, hL⟩ := H1Density.exists_le h
  obtain ⟨Λ, hΛ, ht⟩ := noise_tails_unif hL0
  exact ⟨Λ, hΛ, ht f h hL⟩

/-! ### Rows of blocks -/

theorem IsBlock.lt (hb : 0 < b) {c d : ℝ} (h : IsBlock n b c d) : c < d := by
  have h1 : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  by_contra h2
  have : (n:ℝ)^(1/3:ℝ)*(d - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  linarith [h.2.2.1]

section row
variable {k : ℕ} {y : ℕ → ℝ} (hy : ∀ j < k, IsBlock n b (y j) (y (j+1)))
include hy

/-- The length of a part of a row. -/
theorem row_length {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) :
    b*(j - i) ≤ (n:ℝ)^(1/3:ℝ)*(y j - y i) ∧ (n:ℝ)^(1/3:ℝ)*(y j - y i) ≤ 2*b*(j - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := (hy j (by omega)).2.2
    push_cast
    constructor <;> nlinarith

theorem row_mono (hb : 0 < b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : y i ≤ y j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact (ih (by omega)).trans ((hy j (by omega)).lt hb).le

theorem row_unit (hb : 0 < b) (hk : 0 < k) {i : ℕ} (hi : i ≤ k) : 0 ≤ y i ∧ y i ≤ 1 := by
  have h1 := (hy 0 hk).1
  have h2 := (hy (k-1) (by omega)).2.1
  rw [Nat.sub_add_cancel hk] at h2
  exact ⟨h1.trans (row_mono hy hb (Nat.zero_le i) hi), (row_mono hy hb hi le_rfl).trans h2⟩

end row

/-! ### One block with near guards -/

/-- The event of a block and the guards inside [u,v). -/
theorem near_event {G : ℕ → ℝ → ℝ → Set Batch} {B Λ : ℝ}
    {D : ℝ} [IsProbabilityMeasure (densLaw f)]
    (hC : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d)) (hp : 0 ≤ p)
    (hB : 2*tailConst Λ*Real.exp (-(tailRate Λ*(B - 2*D))) ≤ 1/4)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hT : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → ∃ E : Set Batch, MeasurableSet[countField (Ico u v)] E ∧
        (poissonSample ρ n).real E ≤ 2*tailConst Λ*Real.exp (-(tailRate Λ*(B - 2*D))) ∧
        ∀ w ∉ E, ∀ s ∈ Icc u v, |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u) ∧
          |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s))
    {u c d v : ℝ} (hu : 0 ≤ u) (huc : u ≤ c) (hcd : c ≤ d) (hdv : d ≤ v) (hv : v ≤ 1)
    (hbl : IsBlock n b c d)
    (hL : p ≤ (poissonSample ρ n).real (G n c d)) :
    ∃ N : Set Batch, MeasurableSet[countField (Ico u v)] N ∧
      p/2 ≤ (poissonSample ρ n).real N ∧ ∀ w ∈ N, w ∈ G n c d ∧
        (∀ s ∈ Icc u c, |noise f n w s c| ≤ B + (n:ℝ)^(1/3:ℝ)*(c-s)) ∧
        ∀ s ∈ Icc d v, |noise f n w d s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-d) := by
  set P := poissonSample ρ n
  obtain ⟨E₁, m1, p1, c1⟩ := hT u c hu huc (hcd.trans (hdv.trans hv))
  obtain ⟨E₂, m2, p2, c2⟩ := hT d v (hu.trans (huc.trans hcd)) hdv hv
  have s1 : Ico u c ⊆ Ico u v \ Ico c d := fun x hx =>
    ⟨⟨hx.1, hx.2.trans_le (hcd.trans hdv)⟩, fun h => h.1.not_gt hx.2⟩
  have s2 : Ico d v ⊆ Ico u v \ Ico c d := fun x hx =>
    ⟨⟨(huc.trans hcd).trans hx.1, hx.2⟩, fun h => h.2.not_ge hx.1⟩
  have hE : MeasurableSet[countField (Ico u v \ Ico c d)] (E₁ ∪ E₂)ᶜ :=
    ((countField_mono s1 _ m1).union (countField_mono s2 _ m2)).compl
  have hG := hC c d hbl
  have hsub : Ico c d ⊆ Ico u v := Ico_subset_Ico huc hdv
  refine ⟨G n c d ∩ (E₁ ∪ E₂)ᶜ, (countField_mono hsub _ hG).inter
    (countField_mono sdiff_subset _ hE), ?_, fun w hw => ⟨hw.1, fun s hs => ?_, fun s hs => ?_⟩⟩
  · have h1 : P.real (G n c d ∩ (E₁ ∪ E₂)ᶜ) = P.real (G n c d) * P.real (E₁ ∪ E₂)ᶜ := by
      simp only [Measure.real, ← ENNReal.toReal_mul]
      rw [((Indep_iff _ _ _).mp (field_indep ρ n disjoint_sdiff_right)) _ _ hG hE]
    have h2 : P.real (E₁ ∪ E₂)ᶜ = 1 - P.real (E₁ ∪ E₂) :=
      probReal_compl_eq_one_sub (countField_le _ _ (MeasurableSet.of_compl hE))
    have h3 := measureReal_union_le (μ := P) E₁ E₂
    have h4 := hL
    rw [h1, h2]
    nlinarith
  · exact (c1 w (fun h => hw.2 (Or.inl h)) s hs).2
  · exact (c2 w (fun h => hw.2 (Or.inr h)) s hs).1

/-! ### The row -/

/-- Block numbers of the neighbourhood m. The block in the middle has number (2q+1)m + q. -/
private theorem slot {k q M m : ℕ} (hk : (2*q+1)*M ≤ k) (hm : m < M) :
    (2*q+1)*m + (2*q+1) ≤ k := by
  calc _ = (2*q+1)*(m+1) := by ring
    _ ≤ (2*q+1)*M := Nat.mul_le_mul_left _ hm
    _ ≤ k := hk

/-- **The bound with free q and M.** -/
theorem run_core {Λ B D₁ : ℝ} (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hB' : 2*tailConst Λ*Real.exp (-(tailRate Λ*(B - 2*D₁))) ≤ 1/4)
    (hT : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f → ∀ n : ℕ, 0 < n →
      ∀ D : ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → ∀ B q : ℝ, ∃ E : Set Batch,
        MeasurableSet[countField (Ico u v)] E ∧
        (poissonSample ν n).real E ≤
          2*tailConst Λ*Real.exp (-(tailRate Λ*(B + q/2 - 2*D))) ∧
        ∀ w ∉ E, ∀ s ∈ Icc u v,
          (q ≤ (n:ℝ)^(1/3:ℝ)*(s-u) → |noise f n w u s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-u)) ∧
          (q ≤ (n:ℝ)^(1/3:ℝ)*(v-s) → |noise f n w s v| ≤ B + (n:ℝ)^(1/3:ℝ)*(v-s)))
    [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ → ℝ → Set Batch}
    (hb : 0 < b) (hp : 0 ≤ p) (hn : 0 < n)
    (hC : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d)) {k q M : ℕ}
    (hk : (2*q+1)*M ≤ k) {y : ℕ → ℝ} (hy : ∀ j < k, IsBlock n b (y j) (y (j+1)))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≤ 2 • densLaw f)
    (hD₁ : ∀ x ∈ Icc (0:ℝ) 1,
      |μ.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D₁)
    (hL : ∀ j < k, p ≤ (poissonSample μ n).real (G n (y j) (y (j+1))))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν ≤ 2 • densLaw f) {D : ℝ} (hDD : D₁ ≤ D)
    (hD : ∀ x ∈ Icc (0:ℝ) 1,
      |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (W W' : Ω → Batch)
    (hW : HasCounts Q W μ n) (hW' : HasCounts Q W' ν n)
    (heq : ∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) :
    Q.real {ω | ∀ j < k, ¬ (W ω ∈ G n (y j) (y (j+1)) ∧ Guard f n B (y j) (y (j+1)) (W ω) ∧
      Guard f n B (y j) (y (j+1)) (W' ω))} ≤
      (1 - p/2)^M + 8*M*tailConst Λ*Real.exp (-(tailRate Λ*(q*b/2 - 2*D))) := by
  have hκ := tailRate_pos hΛ
  have hc1 := tailConst_one hΛ
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set P := poissonSample μ n
  -- positions
  let l (m : ℕ) : ℕ := (2*q+1)*m
  let c (m : ℕ) : ℝ := y (l m + q)
  let d (m : ℕ) : ℝ := y (l m + q + 1)
  have hl (m : Fin M) : l m + (2*q+1) ≤ k := slot hk m.2
  have hu (m : Fin M) {i : ℕ} (hi : i ≤ k) : 0 ≤ y i ∧ y i ≤ 1 :=
    row_unit hy hb (by have := hl m; omega) hi
  have hmo {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : y i ≤ y j := row_mono hy hb hij hj
  -- near events
  have near (m : Fin M) := near_event (u := y (l m)) (c := c m) (d := d m)
    (v := y (l m + (2*q+1))) hC hp hB' μ (fun u v h1 h2 h3 => by
      obtain ⟨E, e1, e2, e3⟩ := hT μ hμ n hn D₁ hD₁ u v h1 h2 h3 B 0
      refine ⟨E, e1, by simpa using e2, fun w hw s hs => ?_⟩
      have := e3 w hw s hs
      exact ⟨this.1 (mul_nonneg hT0.le (by linarith [hs.1])),
        this.2 (mul_nonneg hT0.le (by linarith [hs.2]))⟩)
    (hu m (by have := hl m; omega)).1 (hmo (by omega) (by have := hl m; omega))
    (hmo (by omega) (by have := hl m; omega)) (hmo (by omega) (hl m)) (hu m (hl m)).2
    (hy _ (by have := hl m; omega)) (hL _ (by have := hl m; omega))
  choose N mN pN cN using near
  -- far events
  let β := 2*tailConst Λ*Real.exp (-(tailRate Λ*(q*b/2 - 2*D)))
  have far (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ ≤ 2 • densLaw f)
      (hD' : ∀ x ∈ Icc (0:ℝ) 1,
        |ρ.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D)
      (V : Ω → Batch) (hV : HasCounts Q V ρ n) (m : Fin M) : ∃ F : Set Ω, Q.real F ≤ β + β ∧
        ∀ ω ∉ F, (∀ s, 0 ≤ s → q*b ≤ T*(c m-s) → |noise f n (V ω) s (c m)| ≤ B + T*(c m-s)) ∧
          ∀ s, s ≤ 1 → q*b ≤ T*(s-d m) → |noise f n (V ω) (d m) s| ≤ B + T*(s-d m) := by
    have hcu := hu m (i := l m + q) (by have := hl m; omega)
    have hdu := hu m (i := l m + q + 1) (by have := hl m; omega)
    obtain ⟨E, e1, e2, e3⟩ := hT ρ hρ n hn D hD' 0 (c m) le_rfl hcu.1 hcu.2 B (q*b)
    obtain ⟨F, f1, f2, f3⟩ := hT ρ hρ n hn D hD' (d m) 1 hdu.1 hdu.2 le_rfl B (q*b)
    have hle : 2*tailConst Λ*Real.exp (-(tailRate Λ*(B + q*b/2 - 2*D))) ≤ β := by
      simp only [β]; gcongr; linarith
    have tr {E : Set Batch} {u v : ℝ} (hs : Ico u v ⊆ Ico (0:ℝ) 1)
        (hE : MeasurableSet[countField (Ico u v)] E) :
        Q.real (V ⁻¹' E) = (poissonSample ρ n).real E := by
      simp only [Measure.real]; rw [hV.2 E (countField_mono hs _ hE)]
    refine ⟨V ⁻¹' E ∪ V ⁻¹' F, (measureReal_union_le _ _).trans (add_le_add ?_ ?_),
      fun ω hω => ⟨fun s h0 hs => ?_, fun s h1 hs => ?_⟩⟩
    · rw [tr (Ico_subset_Ico_right hcu.2) e1]; exact e2.trans hle
    · rw [tr (Ico_subset_Ico_left hdu.1) f1]; exact f2.trans hle
    · refine (e3 _ (fun h' => hω (Or.inl h')) s ⟨h0, ?_⟩).2 hs
      have : 0 ≤ T*(c m - s) := le_trans (by positivity) hs
      nlinarith [nonneg_of_mul_nonneg_right this hT0]
    · refine (f3 _ (fun h' => hω (Or.inr h')) s ⟨?_, h1⟩).1 hs
      have : 0 ≤ T*(s - d m) := le_trans (by positivity) hs
      nlinarith [nonneg_of_mul_nonneg_right this hT0]
  choose F₁ p1 c1 using far μ hμ (fun x hx => (hD₁ x hx).trans hDD) W hW
  choose F₂ p2 c2 using far ν hν hD W' hW'
  -- the inclusion
  have hsub : {ω | ∀ j < k, ¬ (W ω ∈ G n (y j) (y (j+1)) ∧ Guard f n B (y j) (y (j+1)) (W ω) ∧
      Guard f n B (y j) (y (j+1)) (W' ω))} ⊆
      W ⁻¹' (⋂ m, (N m)ᶜ) ∪ ⋃ m, (F₁ m ∪ F₂ m) := by
    intro ω hω
    by_contra hno
    simp only [mem_union, mem_preimage, mem_iInter, mem_compl_iff, mem_iUnion, not_or, not_forall,
      not_not, not_exists] at hno
    obtain ⟨⟨m, hm⟩, hF⟩ := hno
    obtain ⟨g1, g2, g3⟩ := cN m _ hm
    have hlm := hl m
    -- a guard from the near part and the far part
    have guard (V : Batch) (hVe : ∀ S, MeasurableSet S → S ⊆ Ico (y 0) (y k) →
          countIn S V = countIn S (W ω))
        (hV : (∀ s, 0 ≤ s → q*b ≤ T*(c m-s) → |noise f n V s (c m)| ≤ B + T*(c m-s)) ∧
          ∀ s, s ≤ 1 → q*b ≤ T*(s-d m) → |noise f n V (d m) s| ≤ B + T*(s-d m)) :
        Guard f n B (c m) (d m) V := by
      refine ⟨fun s h0 hs => ?_, fun s hs h1 => ?_⟩
      · by_cases hq : y (l m) ≤ s
        · rw [noise_congr hVe (Ico_subset_Ico ((hmo (Nat.zero_le _) (by omega)).trans hq)
            (hmo (by omega) le_rfl))]
          exact g2 s ⟨hq, hs⟩
        · refine hV.1 s h0 ?_
          have h2 := (row_length hy (i := l m) (j := l m + q) (by omega) (by omega)).1
          push_cast at h2
          have h3 : T*(y (l m + q) - y (l m)) ≤ T*(c m - s) :=
            mul_le_mul_of_nonneg_left (by simp only [c]; linarith [not_le.mp hq]) hT0.le
          refine le_trans (le_of_eq ?_) (h2.trans h3); ring
      · by_cases hq : s ≤ y (l m + (2*q+1))
        · rw [noise_congr hVe (Ico_subset_Ico (hmo (Nat.zero_le _) (by omega))
            (hq.trans (hmo hlm le_rfl)))]
          exact g3 s ⟨hs, hq⟩
        · refine hV.2 s h1 ?_
          have h2 := (row_length hy (i := l m + q + 1) (j := l m + (2*q+1)) (by omega) hlm).1
          push_cast at h2
          have h3 : T*(y (l m + (2*q+1)) - y (l m + q + 1)) ≤ T*(s - d m) :=
            mul_le_mul_of_nonneg_left (by simp only [d]; linarith [not_le.mp hq]) hT0.le
          refine le_trans (le_of_eq ?_) (h2.trans h3); ring
    exact hω (l m + q) (by omega) ⟨g1, guard _ (fun _ _ _ => rfl) (c1 m ω (hF m).1),
      guard _ (heq ω) (c2 m ω (hF m).2)⟩
  -- independence
  have hA (m : Fin M) : Ico (y (l m)) (y (l m + (2*q+1))) ⊆ Ico (0:ℝ) 1 :=
    Ico_subset_Ico (hu m (by have := hl m; omega)).1 (hu m (hl m)).2
  have key {i j : Fin M} (hij : i < j) : Disjoint (Ico (y (l i)) (y (l i + (2*q+1))))
      (Ico (y (l j)) (y (l j + (2*q+1)))) := by
    refine disjoint_left.mpr fun x h1 h2 => (h1.2.trans_le ((hmo ?_ ?_).trans h2.1)).false
    · calc _ = (2*q+1)*((i:ℕ)+1) := by simp only [l]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hij
    · have := hl j; omega
  have hd : Pairwise fun i j : Fin M => Disjoint (Ico (y (l i)) (y (l i + (2*q+1))))
      (Ico (y (l j)) (y (l j + (2*q+1)))) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    exacts [key h1, (key h1).symm]
  have hind : P.real (⋂ m, (N m)ᶜ) ≤ (1 - p/2)^M := by
    have e := (field_iIndep μ n hd).meas_iInter fun m => (mN m).compl
    have h2 (m : Fin M) : P.real (N m)ᶜ = 1 - P.real (N m) :=
      probReal_compl_eq_one_sub (countField_le _ _ (mN m))
    have e' : P.real (⋂ m, (N m)ᶜ) = ∏ m, P.real (N m)ᶜ := by
      simp only [Measure.real]; rw [e, ENNReal.toReal_prod]
    rw [e']
    refine (Finset.prod_le_prod₀ (fun m _ => measureReal_nonneg)
      fun m _ => (h2 m).trans_le (sub_le_sub_left (pN m) 1)).trans ?_
    simp
  have h1 : Q.real (W ⁻¹' (⋂ m, (N m)ᶜ)) ≤ (1 - p/2)^M := by
    refine le_trans (le_of_eq ?_) hind
    simp only [Measure.real]
    rw [hW.2 _ (@MeasurableSet.iInter _ _ (countField _) _ _
      fun m => (countField_mono (hA m) _ (mN m)).compl)]
  have h2 : Q.real (⋃ m, (F₁ m ∪ F₂ m)) ≤ ∑ _m : Fin M, 4*β :=
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun m _ =>
      (measureReal_union_le _ _).trans (by linarith [p1 m, p2 m]))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add h1 ?_))
  refine h2.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, β]
  ring

/-- Numbers: q = ⌊√k⌋ and M = ⌊q/3⌋. -/
theorem run_numbers {p α A : ℝ} (hp : 0 < p) (hp1 : p ≤ 2) (hα : 0 < α) (hA : 0 ≤ A) (k : ℕ) :
    (1 - p/2)^(k.sqrt/3) + (k.sqrt/3 : ℕ)*(A*Real.exp (-(α*k.sqrt))) ≤
      (Real.exp p + 2*A/α*Real.exp α) * Real.exp (-(min (p/6) (α/2)*√k)) := by
  set q := k.sqrt
  set M := q/3
  have hq : √(k:ℝ) ≤ q + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : k ≤ (q+1)^2 := by have := Nat.lt_succ_sqrt' k; exact this.le
    exact_mod_cast this
  have hM : (q:ℝ) ≤ 3*M + 2 := by
    have : q ≤ 3*M+2 := by omega
    exact_mod_cast this
  have hMq : (M:ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q 3
  have hk := Real.sqrt_nonneg (k:ℝ)
  have h1 : (1 - p/2)^M ≤ Real.exp p * Real.exp (-(min (p/6) (α/2)*√k)) := by
    have h2 : 1 - p/2 ≤ Real.exp (-(p/2)) := by linarith [Real.add_one_le_exp (-(p/2))]
    refine (pow_le_pow_left₀ (by linarith) h2 M).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (min_le_left (p/6) (α/2)) hk
    nlinarith
  have h3 : (M:ℝ)*(A*Real.exp (-(α*q))) ≤
      2*A/α*Real.exp α * Real.exp (-(min (p/6) (α/2)*√k)) := by
    have h4 : α*q/2 ≤ Real.exp (α*q/2) := by linarith [Real.add_one_le_exp (α*q/2)]
    have h5 : (M:ℝ) ≤ 2/α*Real.exp (α*q/2) := by
      refine hMq.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
    calc _ ≤ 2/α*Real.exp (α*q/2)*(A*Real.exp (-(α*q))) := by gcongr
      _ = 2*A/α*Real.exp (α*q/2 + -(α*q)) := by rw [Real.exp_add]; ring
      _ ≤ 2*A/α*Real.exp (α + -(min (p/6) (α/2)*√k)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have := mul_le_mul_of_nonneg_right (min_le_right (p/6) (α/2)) hk
        nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  linarith

/-- **Lemma 5 for two laws.** The configurations W and W' have the same data in the row. Their laws
μ and ν have bounded drifts D₁ and D against f. The height B₀ of the guards depends on D₁, the drift
of the first law. The events of the blocks have probability at least p under μ. The constants serve
all densities up to L and all events that use the data in their block only. -/
theorem run_prob_two_unif {L : ℝ} (hL0 : 0 ≤ L) (D₁ : ℝ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    ∀ (b p : ℝ), 0 < b → 0 < p →
    ∀ D : ℝ, D₁ ≤ D → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n →
      ∀ f : ℝ → ℝ, H1Density f → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ L) → [IsProbabilityMeasure (densLaw f)] →
      ∀ G : ℕ → ℝ → ℝ → Set Batch,
      (∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d)) →
      ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1,
          |μ.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D₁) →
        (∀ j < k, p ≤ (poissonSample μ n).real (G n (y j) (y (j+1)))) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W W' : Ω → Batch), HasCounts Q W μ n → HasCounts Q W' ν n →
        (∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) →
        Q.real {ω | ∀ j < k, ¬ (W ω ∈ G n (y j) (y (j+1)) ∧ Guard f n B₀ (y j) (y (j+1)) (W ω) ∧
          Guard f n B₀ (y j) (y (j+1)) (W' ω))} ≤ C * Real.exp (-(c*√k)) := by
  obtain ⟨Λ, hΛ, hT⟩ := noise_tails_unif hL0
  have hκ := tailRate_pos hΛ
  have hc1 := tailConst_one hΛ
  have hlog : 0 ≤ Real.log (8*tailConst Λ) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (8*tailConst Λ)/tailRate Λ + 2*|D₁|, by positivity, ?_⟩
  set B := Real.log (8*tailConst Λ)/tailRate Λ + 2*|D₁|
  have hB : 0 ≤ B := by positivity
  have hB' : 2*tailConst Λ*Real.exp (-(tailRate Λ*(B - 2*D₁))) ≤ 1/4 := by
    have h1 : Real.log (8*tailConst Λ) ≤ tailRate Λ*(B - 2*D₁) := by
      have h2 : tailRate Λ*(Real.log (8*tailConst Λ)/tailRate Λ) = Real.log (8*tailConst Λ) := by
        field_simp
      rw [← h2]
      exact mul_le_mul_of_nonneg_left (by simp only [B]; linarith [le_abs_self D₁]) hκ.le
    calc _ ≤ 2*tailConst Λ*Real.exp (-Real.log (8*tailConst Λ)) := by gcongr
      _ = 1/4 := by
        rw [Real.exp_neg, Real.exp_log (by linarith)]
        field_simp; norm_num
  intro b p hb hp D hDD
  let α := tailRate Λ*b/2
  let A := 8*tailConst Λ*Real.exp (2*tailRate Λ*D)
  have hα : 0 < α := by positivity
  have hA : 0 < A := by positivity
  refine ⟨Real.exp p + 2*A/α*Real.exp α + 1, min (p/6) (α/2), by positivity,
    lt_min (by positivity) (by positivity), ?_⟩
  intro n hn f h hfL _ G hC k y hy μ _ hμ hD₁ hL ν _ hν hD Ω _ Q _ W W' hW hW' heq
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine measureReal_le_one.trans ?_
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ Real.exp p + 2*A/α*Real.exp α := by positivity
    linarith
  have hp1 : p ≤ 2 := ((hL 0 hk0).trans measureReal_le_one).trans one_le_two
  have hM : (2*k.sqrt+1)*(k.sqrt/3) ≤ k := by
    have h1 : k.sqrt*k.sqrt ≤ k := Nat.sqrt_le k
    have h2 : 3*(k.sqrt/3) ≤ k.sqrt := Nat.mul_div_le _ _
    rcases Nat.eq_zero_or_pos k.sqrt with h0 | h0
    · simp [h0]
    · calc _ ≤ (3*k.sqrt)*(k.sqrt/3) := Nat.mul_le_mul_right _ (by omega)
        _ = k.sqrt*(3*(k.sqrt/3)) := by ring
        _ ≤ k.sqrt*k.sqrt := Nat.mul_le_mul_left _ h2
        _ ≤ k := h1
  refine (run_core hΛ hB hB' (hT f h hfL) hb hp.le hn hC hM hy μ hμ hD₁ hL ν hν hDD hD Q W W' hW hW'
    heq).trans ?_
  refine le_trans (le_of_eq ?_) ((run_numbers hp hp1 hα hA.le k).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  have e : Real.exp (-(tailRate Λ*(k.sqrt*b/2 - 2*D))) =
      Real.exp (2*tailRate Λ*D)*Real.exp (-(α*k.sqrt)) := by
    rw [← Real.exp_add]; congr 1; simp only [α]; ring
  rw [e]; simp only [A]; ring

/-- **Lemma 5 for two laws** and one density. -/
theorem run_prob_two (h : H1Density f) [IsProbabilityMeasure (densLaw f)] (D₁ : ℝ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    ∀ (b p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch) (τ : ℕ → ℝ → ℝ → Batch → ℝ), 0 < b → 0 < p →
    ∀ D : ℝ, D₁ ≤ D → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → Cutter f b B₀ p G τ n →
      ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1,
          |μ.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D₁) →
        (∀ j < k, p ≤ (poissonSample μ n).real (G n (y j) (y (j+1)))) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W W' : Ω → Batch), HasCounts Q W μ n → HasCounts Q W' ν n →
        (∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) →
        Q.real {ω | ∀ j < k, ¬ (W ω ∈ G n (y j) (y (j+1)) ∧ Guard f n B₀ (y j) (y (j+1)) (W ω) ∧
          Guard f n B₀ (y j) (y (j+1)) (W' ω))} ≤ C * Real.exp (-(c*√k)) := by
  obtain ⟨L, hL0, hL⟩ := H1Density.exists_le h
  obtain ⟨B₀, hB, hr⟩ := run_prob_two_unif hL0 D₁
  refine ⟨B₀, hB, fun b p G τ hb hp D hD => ?_⟩
  obtain ⟨C, c, hC, hc, hr⟩ := hr b p hb hp D hD
  exact ⟨C, c, hC, hc, fun n hn hK => hr n hn f h hL G hK.event⟩

/-- **Lemma 5.** In a row of k blocks, some block has its event and both guards for W and for W', up
to a probability of C exp(-c√k). -/
theorem run_prob (h : H1Density f) [IsProbabilityMeasure (densLaw f)] : ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    ∀ (b p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch) (τ : ℕ → ℝ → ℝ → Batch → ℝ), 0 < b → 0 < p →
    ∀ D : ℝ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → Cutter f b B₀ p G τ n →
      ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W W' : Ω → Batch), HasCounts Q W (densLaw f) n → HasCounts Q W' ν n →
        (∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) →
        Q.real {ω | ∀ j < k, ¬ (W ω ∈ G n (y j) (y (j+1)) ∧ Guard f n B₀ (y j) (y (j+1)) (W ω) ∧
          Guard f n B₀ (y j) (y (j+1)) (W' ω))} ≤ C * Real.exp (-(c*√k)) := by
  obtain ⟨B₀, hB, hrun⟩ := run_prob_two h 0
  refine ⟨B₀, hB, fun b p G τ hb hp D => ?_⟩
  obtain ⟨C, c, hC0, hc0, hrun⟩ := hrun b p G τ hb hp |D| (abs_nonneg D)
  refine ⟨C, c, hC0, hc0, fun n hn hC k y hy ν _ hν hD Ω _ Q _ W W' hW hW' he => ?_⟩
  have hself : densLaw f ≤ 2 • densLaw f := by
    rw [two_smul]; exact Measure.le_add_right le_rfl
  exact hrun n hn hC k y hy (densLaw f) hself (fun x _ => by simp)
    (fun j hj => hC.likely _ _ (hy j hj)) ν hν (fun x hx => (hD x hx).trans (le_abs_self D))
    Q W W' hW hW' he

end OracleCount.CLT
