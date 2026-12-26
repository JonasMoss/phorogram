module

public import CantorBins.SmoothClose
public import TameBins.Measurable
import Mathlib.Tactic

/-!
# Changes in small gaps do not change the best histograms

Let `g` be a density with a small slope, and `f` close to `g` with the same distribution function
off a closed set `N`. If no best histogram for `g` has a knot in `N`, then `f` and `g` have the same
best lists (`best_same`). For each sample the places of all knots of best histograms are finitely
many, with a bound that depends on `n` only (`places`). So of many disjoint sets `N` one works with
a probability near 1, for finitely many sample sizes at once (`keep`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {δ ε t : ℝ} {s s' : List Knot} {N : Set ℝ}

/-- A density on [0,1] with a small slope. -/
structure Nice (g : ℝ → ℝ) : Prop where
  density : Density g
  domain : IsDomain g (Icc 0 1)
  mild : Mild g

/-- The distribution functions are equal off `N`. -/
def Same (f g : ℝ → ℝ) (N : Set ℝ) : Prop := ∀ x ∈ Icc (0 : ℝ) 1, x ∉ N → prim f x = prim g x

/-- No best histogram has a knot in `N`. -/
def Free (g : ℝ → ℝ) (N : Set ℝ) (X : Fin n → ℝ) : Prop := ∀ s, Top g X s → ∀ z ∈ s, z.1 ∉ N

theorem loss_same (hf : Integrable f) (hg : Integrable g) (h : Same f g N)
    (hs : IsHist (Icc 0 1) X s) (hN : ∀ z ∈ s, z.1 ∉ N) : loss f n s = loss g n s := by
  obtain ⟨p, t, rfl, -⟩ := hs.exists_cons
  obtain ⟨T, m, r, e⟩ := exists_row t p
  rw [e] at hs hN ⊢
  obtain ⟨-, -, h2, h3⟩ := hist_row.1 hs
  rw [loss_row, loss_row]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have k (i : ℕ) (hi : i ≤ r) : prim f (T i) = prim g (T i) :=
    h _ (h3 i hi).1 (hN _ (mem_row.2 ⟨i, hi, rfl⟩))
  rw [Gap.bin_eq _ _ _ _ (h2 i hi).1, Gap.bin_eq _ _ _ _ (h2 i hi).1, prim_sub hf, prim_sub hg]
  simp only [k i hi.le, k (i + 1) hi]

open scoped Classical in
/-- The places of all knots of best histograms: at most `n + 1` for each list of contents. -/
theorem places (hg : Nice g) (hn : 0 < n) (X : Fin n → ℝ) : ∃ K : Finset ℝ,
    K.card ≤ (finite_lists n).toFinset.card * (n + 1) ∧ ∀ s, Top g X s → ∀ z ∈ s, z.1 ∈ K := by
  have h (c : List ℕ) : ∃ K : Finset ℝ, K.card ≤ n + 1 ∧
      ∀ s, Top g X s → contents s = c → ∀ z ∈ s, z.1 ∈ K := by
    by_cases hc : ∃ s, Top g X s ∧ contents s = c
    · obtain ⟨s, h1, h2⟩ := hc
      refine ⟨(s.map Prod.fst).toFinset, (List.toFinset_card_le _).trans
        (by rw [List.length_map]; exact h1.length_le hg.mild hn), fun s' h' hc' z hz => ?_⟩
      obtain ⟨y, hy, hd⟩ := top_close hg.mild hg.mild hn le_rfl (fun x _ => by simp) h1 h'
        (h2.trans hc'.symm) z hz
      have : z.1 = y.1 := by
        have := abs_nonpos_iff.1 (hd.trans_eq (mul_zero 3)); linarith
      rw [this]
      simpa using ⟨_, hy⟩
    · exact ⟨∅, by simp, fun s h1 h2 => (hc ⟨s, h1, h2⟩).elim⟩
  choose K h1 h2 using h
  refine ⟨(finite_lists n).toFinset.biUnion K,
    Finset.card_biUnion_le_card_mul _ _ _ fun c _ => h1 c,
    fun s hs z hz => Finset.mem_biUnion.2 ⟨contents s, ?_, h2 _ s hs rfl z hz⟩⟩
  exact (finite_lists n).mem_toFinset.2 hs.1.contents_mem

/-- **Changes in a set without knots do nothing.** -/
theorem best_same (hg : Nice g) (hn : 0 < n) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) (hN : IsClosed N)
    (hF : Free g N X) : ∃ δ : ℝ, 0 < δ ∧ ∀ f, Nice f → (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) →
      Same f g N → best f (Icc 0 1) X = best g (Icc 0 1) X := by
  obtain ⟨δ₁, hδ₁, H⟩ := stable n g hg.density hg.domain X hX
  obtain ⟨K, -, hK⟩ := places hg hn X
  obtain ⟨ρ, hρ, hρN⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k ∈ K, k ∉ N → ∀ x, |x - k| < ρ → x ∉ N := by
    clear hK
    induction K using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert k K _ ih =>
      obtain ⟨ρ, h1, h2⟩ := ih
      by_cases hk : k ∈ N
      · refine ⟨ρ, h1, fun j hj hjN => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [(hjN hk).elim, h2 j hj hjN]
      · obtain ⟨σ, hσ, hσN⟩ := Metric.isOpen_iff.1 hN.isOpen_compl k hk
        refine ⟨min ρ σ, lt_min h1 hσ, fun j hj hjN x hx => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hσN (by rw [Metric.mem_ball, Real.dist_eq]; exact hx.trans_le (min_le_right _ _))
        · exact h2 j hj hjN x (hx.trans_le (min_le_left _ _))
  refine ⟨min δ₁ (ρ / 4), by positivity, fun f hf hd hS => ?_⟩
  have h1 := H f hf.density hf.domain fun x hx => (hd x hx).trans (min_le_left _ _)
  -- no best histogram for `f` has a knot in `N`
  have key {s : List Knot} (hs : Top f X s) : loss f n s = loss g n s := by
    obtain ⟨s₀, k1, k2⟩ := exists_top hg.density hn (h1 hs.mem_best)
    refine loss_same hf.density.integrable hg.density.integrable hS hs.1 fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := top_close hg.mild hf.mild hn (by positivity : 0 ≤ ρ / 4)
      (fun x hx => (hd x hx).trans (min_le_right _ _)) k1 hs k2 z hz
    exact hρN y.1 (hK _ k1 y hy) (hF _ k1 y hy) _ (by linarith)
  refine h1.antisymm fun c hc => ?_
  obtain ⟨s, h2, rfl⟩ := exists_top hg.density hn hc
  obtain ⟨c', hc'⟩ := TameBins.best_nonempty hf.density hf.domain hX
  obtain ⟨s', h3, -⟩ := exists_top hf.density hn hc'
  refine Top.mem_best ⟨h2.1, fun u hu => ?_⟩
  rw [loss_same hf.density.integrable hg.density.integrable hS h2.1 (hF s h2)]
  exact ((h2.2 _ h3.1).trans_eq (key h3).symm).trans (h3.2 u hu)

/-! ### Probabilities -/

/-- The greatest and the least count differ by at least `t`. -/
def wide (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {X | t ≤ (greatest g (Icc 0 1) X : ℝ) - least g (Icc 0 1) X}

theorem null_wide (hg : Integrable g) (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    NullMeasurableSet (wide g n t) (samples f n) := by
  refine ⟨(lengths g (Icc 0 1) : (Fin n → ℝ) → Finset ℕ) ⁻¹'
    {s | t ≤ ((sSup (s : Set ℕ) : ℕ) : ℝ) - (sInf (s : Set ℕ) : ℕ)},
    measurable_lengths g _ n (.of_discrete), ?_⟩
  filter_upwards [ae_injective f n] with X hX
  change t ≤ _ ↔ t ≤ _
  rw [coe_lengths hg ordConnected_Icc hX]
  rfl

/-- Close densities give nearly the same probability to every set. -/
theorem real_close (hf : Nice f) (hg : Nice g) (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ)
    (S : Set (Fin n → ℝ)) : (samples g n).real S ≤ (samples f n).real S + n * δ := by
  have := hf.density.prob_samples n
  have := hg.density.prob_samples n
  have k := close_laws n f g δ hf.density hg.density hf.domain hg.domain h _
    (measurableSet_toMeasurable (samples f n) S)
  rw [measureReal_def (samples f n), measure_toMeasurable, ← measureReal_def] at k
  have k2 : (samples g n).real S ≤ (samples g n).real (toMeasurable (samples f n) S) :=
    measureReal_mono (subset_toMeasurable _ _)
  linarith [(abs_le.1 k).1]

/-- Of `Q` disjoint sets only few are hit. -/
theorem few_hits {Q : ℕ} {N : Fin Q → Set ℝ} (hN : Pairwise fun p q => Disjoint (N p) (N q))
    (hg : Nice g) (hn : 0 < n) : ∑ q, (1 - (samples g n).real {X | Free g (N q) X}) ≤
      (finite_lists n).toFinset.card * (n + 1) := by
  classical
  have hP := hg.density.prob_samples n
  set B := (finite_lists n).toFinset.card * (n + 1)
  set M : Fin Q → Set (Fin n → ℝ) := fun q => toMeasurable (samples g n) {X | Free g (N q) X}
  have hM (q) : MeasurableSet (M q) := measurableSet_toMeasurable _ _
  have e (q) : 1 - (samples g n).real {X | Free g (N q) X} =
      ∫ X, (M q)ᶜ.indicator (fun _ => (1 : ℝ)) X ∂samples g n := by
    rw [integral_indicator_const _ (hM q).compl, smul_eq_mul, mul_one,
      probReal_compl_eq_one_sub (hM q), measureReal_def, measureReal_def, measure_toMeasurable]
  simp only [e]
  rw [← integral_finsetSum _ fun q _ => (integrable_const _).indicator (hM q).compl]
  have hb (X : Fin n → ℝ) : ∑ q, (M q)ᶜ.indicator (fun _ => (1 : ℝ)) X ≤ B := by
    obtain ⟨K, h1, h2⟩ := places hg hn X
    have hit (q) (hq : X ∈ (M q)ᶜ) : ∃ x ∈ K, x ∈ N q := by
      by_contra! hno
      exact hq (subset_toMeasurable _ _ fun s hs z hz => hno _ (h2 s hs z hz))
    choose! x hx hxN using hit
    simp only [indicator_apply, Finset.sum_boole]
    refine Nat.cast_le.2 (le_trans (Finset.card_le_card_of_injOn x (fun q hq => ?_) ?_) h1)
    · exact hx q (Finset.mem_filter.1 hq).2
    · intro p hp q hq hpq
      by_contra hne
      exact disjoint_left.1 (hN hne) (hxN p (Finset.mem_filter.1 hp).2)
        (hpq ▸ hxN q (Finset.mem_filter.1 hq).2)
  refine (integral_mono (integrable_finsetSum _ fun q _ =>
    (integrable_const _).indicator (hM q).compl) (integrable_const (B : ℝ)) hb).trans ?_
  simp [B]

/-- **One of many disjoint sets works**, for finitely many sample sizes. Changes in it keep the
probability of a wide gap. -/
theorem keep (hg : Nice g) (F : Finset ℕ) (hF : ∀ n ∈ F, 0 < n) (hε : 0 < ε) : ∃ Q : ℕ,
    ∀ N : Fin Q → Set ℝ, (∀ q, IsClosed (N q)) → (Pairwise fun p q => Disjoint (N p) (N q)) →
      ∃ q, ∃ δ : ℝ, 0 < δ ∧ ∀ f, Nice f → (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) →
        Same f g (N q) → ∀ n ∈ F, ∀ t,
          (samples g n).real (wide g n t) ≤ (samples f n).real (wide f n t) + ε := by
  set B : ℕ → ℝ := fun n => (finite_lists n).toFinset.card * (n + 1)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (3 * (∑ n ∈ F, B n) / ε)
  refine ⟨Q + 1, fun N hc hN => ?_⟩
  -- the choice of `q`
  obtain ⟨q, hq⟩ : ∃ q, ∀ n ∈ F, 1 - ε / 3 < (samples g n).real {X | Free g (N q) X} := by
    by_contra! hno
    have k0 (n : ℕ) (q) : 0 ≤ 1 - (samples g n).real {X | Free g (N q) X} := by
      have := hg.density.prob_samples n
      exact sub_nonneg.2 measureReal_le_one
    have k1 (q : Fin (Q + 1)) : ε / 3 ≤ ∑ n ∈ F, (1 - (samples g n).real {X | Free g (N q) X}) := by
      obtain ⟨n, hn, h⟩ := hno q
      exact le_trans (by linarith) (Finset.single_le_sum (fun n _ => k0 n q) hn)
    have k2 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => k1 q
    rw [Finset.sum_comm] at k2
    have k3 := k2.trans (Finset.sum_le_sum fun n hn => few_hits hN hg (hF n hn))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k3
    rw [div_lt_iff₀ hε] at hQ
    push_cast at k3
    linarith
  -- the choice of `δ`
  set A : ℕ → ∀ n : ℕ, Set (Fin n → ℝ) := fun k n => {X | ∀ f, Nice f →
    (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ 1 / ((k : ℝ) + 1)) → Same f g (N q) →
      best f (Icc 0 1) X = best g (Icc 0 1) X}
  have hA (n : ℕ) (hn : n ∈ F) : ∀ᶠ k in atTop, 1 - 2 * ε / 3 < (samples g n).real (A k n) := by
    have hP := hg.density.prob_samples n
    have mono : Monotone fun k => A k n := fun k k' hk X hX f hf hd =>
      hX f hf fun x hx => (hd x hx).trans (one_div_le_one_div_of_le (by positivity)
        (by have : (k : ℝ) ≤ k' := by exact_mod_cast hk
            linarith))
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (μ := samples g n) mono)
    refine h1.eventually_const_lt (lt_of_lt_of_le ?_ (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (s := {X | Free g (N q) X}) ?_)))
    · have := hq n hn
      rw [measureReal_def] at this
      linarith
    · filter_upwards [ae_mem hg.density hg.domain n] with X hX hFr
      obtain ⟨δ, hδ, h⟩ := best_same hg (hF n hn) hX (hc q) hFr
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      exact mem_iUnion.2 ⟨k, fun f hf hd => h f hf fun x hx => (hd x hx).trans hk.le⟩
  obtain ⟨k, hk⟩ := ((Finset.eventually_all F).2 hA).exists
  obtain ⟨ρ, hρ, hρF⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ n ∈ F, n * ρ ≤ ε / 3 := by
    refine ⟨ε / 3 / (F.sup id + 1), by positivity, fun n hn => ?_⟩
    have : (n : ℝ) ≤ (F.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hn
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨q, min (1 / ((k : ℝ) + 1)) ρ, by positivity, fun f hf hd hS n hn t => ?_⟩
  have hP := hg.density.prob_samples n
  have h1 := real_close hf hg (fun x hx => (hd x hx).trans (min_le_right _ _)) (wide f n t)
  have h2 : A k n ⊆ (wide g n t)ᶜ ∪ wide f n t := fun X hX => by
    by_cases h : X ∈ wide g n t
    · refine .inr ?_
      have e := hX f hf (fun x hx => (hd x hx).trans (min_le_left _ _)) hS
      simpa only [wide, greatest, least, mem_ofPred_eq, e] using h
    · exact .inl h
  have h3 := (measureReal_mono h2 (μ := samples g n)).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub₀ (null_wide hg.density.integrable g n t)] at h3
  linarith [hk n hn, hρF n hn]

end CantorBins.Bumps
