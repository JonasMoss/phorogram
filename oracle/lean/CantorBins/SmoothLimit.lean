module

public import CantorBins.SmoothStep
import Mathlib.Tactic

/-!
# The sequence of stages

`wide_limit`: if `f_j → f` uniformly, a list that is best for infinitely many `f_j` is best for `f`.
So the probability of a wide gap for `f` is at least the limit of those for `f_j`.
`exists_stages`: the stages, with a new sample size in each one.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins
open FreeCuts (loss)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} {t a : ℝ}

theorem best_limit (hf : Nice f) (hg : ∀ j, Nice (g j)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, |f x - g j x| ≤ δ j) {c : List ℕ}
    (hc : ∃ᶠ j in atTop, c ∈ best (g j) (Icc 0 1) X) : c ∈ best f (Icc 0 1) X := by
  intro ε hε
  obtain ⟨j, hj, hjδ⟩ :=
    (hc.and_eventually (hδ.eventually_lt_const (by positivity : 0 < ε / 8))).exists
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hj (ε / 2) (by positivity)
  have h0 : 0 ≤ δ j := (abs_nonneg _).trans (h j 0 (by simp))
  have hl {s} (hs : IsHist (Icc 0 1) X s) := abs_le.1
    (hist_close h0 hf.density.integrable (hg j).density.integrable (h j) hs)
  refine ⟨s, ⟨h1, fun s' hs' => ?_⟩, h3⟩
  linarith [h2 s' hs', (hl h1).2, (hl hs').1]

/-- A wide gap for infinitely many `g j` is a wide gap for the limit. -/
theorem mem_wide (hf : Nice f) (hg : ∀ j, Nice (g j)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, |f x - g j x| ≤ δ j) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1)
    (hw : ∃ᶠ j in atTop, X ∈ wide (g j) n t) : X ∈ wide f n t := by
  have key : ∃ c ∈ lists n, ∃ c' ∈ lists n, ∃ᶠ j in atTop, (c ∈ best (g j) (Icc 0 1) X ∧
      c' ∈ best (g j) (Icc 0 1) X) ∧ t ≤ (c.length : ℝ) - c'.length := by
    by_contra! hno
    have h1 : ∀ᶠ j in atTop, ∀ c ∈ lists n, ∀ c' ∈ lists n, ¬ ((c ∈ best (g j) (Icc 0 1) X ∧
        c' ∈ best (g j) (Icc 0 1) X) ∧ t ≤ (c.length : ℝ) - c'.length) :=
      (finite_lists n).eventually_all.2 fun c hc => (finite_lists n).eventually_all.2 fun c' hc' =>
        (hno c hc c' hc').mono fun j h1 h2 => (h1 h2.1).not_ge h2.2
    obtain ⟨j, h2, h3⟩ := (hw.and_eventually h1).exists
    have hne := TameBins.best_nonempty (hg j).density (hg j).domain hX
    obtain ⟨c, hc, e⟩ := exists_greatest hne
    obtain ⟨c', hc', e'⟩ := exists_least hne
    exact h3 c (best_subset hc) c' (best_subset hc') ⟨⟨hc, hc'⟩, by rw [e, e']; exact h2⟩
  obtain ⟨c, -, c', -, hc⟩ := key
  have h1 := le_greatest (best_limit hf hg hδ h (hc.mono fun j hj => hj.1.1))
  have h2 := least_le (best_limit hf hg hδ h (hc.mono fun j hj => hj.1.2))
  obtain ⟨j, -, h3⟩ := hc.exists
  have h1' : (c.length : ℝ) ≤ greatest f (Icc 0 1) X := by exact_mod_cast h1
  have h2' : (least f (Icc 0 1) X : ℝ) ≤ c'.length := by exact_mod_cast h2
  change t ≤ _
  linarith

/-- **The probability of a wide gap in the limit.** -/
theorem wide_limit (hf : Nice f) (hg : ∀ j, Nice (g j)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, |f x - g j x| ≤ δ j)
    (ha : ∀ᶠ j in atTop, a ≤ (samples (g j) n).real (wide (g j) n t)) :
    a ≤ (samples f n).real (wide f n t) := by
  have hP := hf.density.prob_samples n
  set A : ℕ → Set (Fin n → ℝ) := fun J => {X | ∀ j ≥ J, X ∉ wide (g j) n t}
  have mono : Monotone A := fun J J' hJ X hX j hj => hX j (le_trans hJ hj)
  have h1 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := samples f n) mono)
  have h2 : ∀ᶠ J in atTop, (samples f n).real (A J) ≤ 1 - a + n * δ J := by
    filter_upwards [ha] with J hJ
    have k1 := measureReal_mono (μ := samples f n) (show A J ⊆ (wide (g J) n t)ᶜ from
      fun X hX => hX J le_rfl)
    rw [probReal_compl_eq_one_sub₀ (null_wide (hg J).density.integrable f n t)] at k1
    have k2 := real_close hf (hg J) (h J) (wide (g J) n t)
    linarith
  have h3 : Tendsto (fun J => 1 - a + n * δ J) atTop (𝓝 (1 - a)) := by
    simpa using (hδ.const_mul (n : ℝ)).const_add (1 - a)
  have h4 : (samples f n).real (⋃ J, A J) ≤ 1 - a := le_of_tendsto_of_tendsto h1 h3 h2
  have h5 : (samples f n).real (wide f n t)ᶜ ≤ (samples f n).real (⋃ J, A J) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_mem hf.density hf.domain n] with X hX hno
    have := mt (mem_wide hf hg hδ h hX) hno
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (not_frequently.1 this)
    exact mem_iUnion.2 ⟨J, hJ⟩
  rw [probReal_compl_eq_one_sub₀ (null_wide hf.density.integrable f n t)] at h5
  linarith

/-! ### The stages -/

/-- Choices one after the other. -/
theorem exists_chain {S : Type*} {P : ℕ → S → Prop} {R : ℕ → S → S → Prop} (h0 : ∃ s, P 0 s)
    (h : ∀ k s, P k s → ∃ s', P (k + 1) s' ∧ R k s s') :
    ∃ s : ℕ → S, ∀ k, P k (s k) ∧ R k (s k) (s (k + 1)) := by
  choose! F h1 h2 using h
  obtain ⟨s₀, h0⟩ := h0
  let s : ℕ → S := fun k => Nat.rec s₀ F k
  have hs (k) : P k (s k) := by
    induction k with
    | zero => exact h0
    | succ k ih => exact h1 k _ ih
  exact ⟨s, fun k => ⟨hs k, h2 k _ (hs k)⟩⟩

/-- The bounds of the stages. -/
def bound (η : ℝ) (k : ℕ) : ℝ := η * (1 - 1 / ((k : ℝ) + 2))

theorem bound_lt {η : ℝ} (hη : 0 < η) (k : ℕ) : bound η k < bound η (k + 1) ∧ bound η k < η := by
  have h1 : 1 / (((k + 1 : ℕ) : ℝ) + 2) < 1 / ((k : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have h2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
  constructor <;> unfold bound <;> nlinarith

/-- **The stages.** Stage `k + 1` has the function `u (k+1) = u k + φ k` and the new sample size
`N k`. -/
theorem exists_stages {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 100) :
    ∃ (G : ℕ → Finset (ℝ × ℝ)) (u φ : ℕ → ℝ → ℝ) (N : ℕ → ℕ),
      (∀ k, Fine η (G k) (u k)) ∧ u 0 = 0 ∧ (∀ k x, u (k + 1) x = u k x + φ k x) ∧ Monotone G ∧
      (∀ k : ℕ, Dense (1 / ((k : ℝ) + 1)) (G (k + 1))) ∧ (∀ k, ContDiff ℝ ∞ (φ k)) ∧
      (∀ k, ∀ J ∈ G k, ∀ x ∈ gap J, φ k x = 0) ∧
      (∀ k, ∀ m ≤ k, ∀ x, ‖iteratedFDeriv ℝ m (φ k) x‖ ≤ (1 / 2) ^ k) ∧ StrictMono N ∧
      (∀ k, 1 - (1 / 2) ^ k ≤
        (samples (dens (u (k + 1))) (N k)).real (wide (dens (u (k + 1))) (N k) (k * √(N k)))) ∧
      ∀ k, ∀ i < k, ∀ t, (samples (dens (u k)) (N i)).real (wide (dens (u k)) (N i) t) ≤
        (samples (dens (u (k + 1))) (N i)).real (wide (dens (u (k + 1))) (N i) t) +
          (1 / 2) ^ k := by
  classical
  -- a state has the gaps, the function, the last sample size, all sample sizes
  let P : ℕ → Finset (ℝ × ℝ) × (ℝ → ℝ) × ℕ × Finset ℕ → Prop := fun k s =>
    Fine (bound η k) s.1 s.2.1 ∧ (∀ n ∈ s.2.2.2, 0 < n) ∧ (k = 0 → s.2.1 = 0)
  let R : ℕ → Finset (ℝ × ℝ) × (ℝ → ℝ) × ℕ × Finset ℕ →
      Finset (ℝ × ℝ) × (ℝ → ℝ) × ℕ × Finset ℕ → Prop := fun k s s' =>
    s.1 ⊆ s'.1 ∧ Dense (1 / ((k : ℝ) + 1)) s'.1 ∧
    (∃ φ : ℝ → ℝ, (∀ x, s'.2.1 x = s.2.1 x + φ x) ∧ ContDiff ℝ ∞ φ ∧
      (∀ J ∈ s.1, ∀ x ∈ gap J, φ x = 0) ∧ ∀ m ≤ k, ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ (1 / 2) ^ k) ∧
    s.2.2.1 < s'.2.2.1 ∧ s'.2.2.2 = insert s'.2.2.1 s.2.2.2 ∧
    1 - (1 / 2) ^ k ≤ (samples (dens s'.2.1) s'.2.2.1).real
      (wide (dens s'.2.1) s'.2.2.1 (k * √(s'.2.2.1))) ∧
    ∀ n ∈ s.2.2.2, ∀ t, (samples (dens s.2.1) n).real (wide (dens s.2.1) n t) ≤
      (samples (dens s'.2.1) n).real (wide (dens s'.2.1) n t) + (1 / 2) ^ k
  have hb0 : 0 < bound η 0 := by unfold bound; norm_num; exact hη
  obtain ⟨s, hs⟩ := exists_chain (P := P) (R := R) ⟨(∅, 0, 0, ∅), ⟨by simp, by simp, contDiff_const,
      fun _ _ => rfl, by simp, fun _ _ _ => by simp, fun x => by simpa using hb0.le,
      fun x => by simpa using hb0.le, by simpa using hb0.le⟩, by simp, fun _ => rfl⟩ (by
    rintro k ⟨G, u, n, F⟩ ⟨h1, h2, -⟩
    have hε : (0 : ℝ) < (1 / 2) ^ k := by positivity
    obtain ⟨ℓ, hℓ, hw⟩ := Fine.wide_likely k hε
    have hk' : bound η (k + 1) ≤ 1 / 100 := (bound_lt hη _).2.le.trans hη'
    obtain ⟨G', φ, a1, a2, a3, a4, a5, a6, a7⟩ := h1.step (bound_lt hη k).1 hk' F h2 hε
      (lt_min hℓ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))) k
    obtain ⟨n', b1, b2⟩ := ((hw _ G' _ hk' a1 fun x y hx hy hxy =>
      a3 x y hx hy ((min_le_left _ _).trans hxy)).and (eventually_gt_atTop n)).exists
    refine ⟨(G', fun x => u x + φ x, n', insert n' F), ⟨a1, fun m hm => ?_, by simp⟩, a2,
      fun x y hx hy hxy => a3 x y hx hy ((min_le_right _ _).trans hxy),
      ⟨φ, fun x => rfl, a4, a5, a6⟩, b2, rfl, b1, a7⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    exacts [(Nat.zero_le _).trans_lt b2, h2 m hm])
  choose φ hφ using fun k => (hs k).2.2.2.1
  have hF (k : ℕ) : ∀ i < k, (s (i + 1)).2.2.1 ∈ (s k).2.2.2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i hi
      rw [(hs k).2.2.2.2.2.1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [Finset.mem_insert_of_mem (ih i hi), Finset.mem_insert_self _ _]
  refine ⟨fun k => (s k).1, fun k => (s k).2.1, φ, fun k => (s (k + 1)).2.2.1, fun k => ?_,
    (hs 0).1.2.2 rfl, fun k => (hφ k).1, monotone_nat_of_le_succ fun k => (hs k).2.1,
    fun k => (hs k).2.2.1, fun k => (hφ k).2.1, fun k => (hφ k).2.2.1, fun k => (hφ k).2.2.2,
    strictMono_nat_of_lt_succ fun k => (hs (k + 1)).2.2.2.2.1, fun k => (hs k).2.2.2.2.2.2.1,
    fun k i hi t => (hs k).2.2.2.2.2.2.2 _ (hF k i hi) t⟩
  have h := (hs k).1.1
  have hb := (bound_lt hη k).2.le
  exact ⟨h.inside, h.apart, h.smooth, h.off, h.on, h.level, fun x => (h.size x).trans hb,
    fun x => (h.slope x).trans hb, h.width.trans hb⟩

end CantorBins.Bumps
