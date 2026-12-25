module

public import TameBins.ProfileLlnBest
import Mathlib.Tactic

/-!
# The law of large numbers: the mean of the number of entries

`rate k lam` is the mean of `Z` per unit of length. It is continuous in `lam`, because the best list
is stable. `rate_facts` collects what `ErrorLawGoal` asks for.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)
open TameBins.Sparse (num)

variable {G s L k : ℕ} {lam lam₀ : ℝ} {cs : List ℕ} {Ξ : Set ℝ}

/-- The points of the stretch. -/
def part (L : ℕ) (w : ℕ → ℝ) : Set ℝ := points w ∩ Ioc 0 (L : ℝ)

theorem ncard_part (L : ℕ) (w : ℕ → ℝ) : (part L w).ncard = cnt L w := rfl

/-! ### Measurability -/

theorem num_part {w : ℕ → ℝ} (hw : Greedy.Good w) {a a' : ℝ} (_h0 : 0 ≤ a) (h1 : a ≤ a')
    (h2 : a' ≤ L) : num (part L w) (Ioc a a') = cnt a' w - cnt a w := by
  have e : points w ∩ Ioc 0 a' = (points w ∩ Ioc 0 a) ∪ (part L w ∩ Ioc a a') := by
    ext x
    constructor
    · rintro ⟨hx, h3, h4⟩
      rcases le_or_gt x a with h | h
      · exact .inl ⟨hx, h3, h⟩
      · exact .inr ⟨⟨hx, h3, h4.trans h2⟩, h, h4⟩
    · rintro (⟨hx, h3, h4⟩ | ⟨⟨hx, h3, -⟩, h4, h5⟩)
      · exact ⟨hx, h3, h4.trans h1⟩
      · exact ⟨hx, h3, h5⟩
  have h3 : cnt a' w = cnt a w + num (part L w) (Ioc a a') := by
    have hd : Disjoint (points w ∩ Ioc 0 a) (part L w ∩ Ioc a a') := Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1))
    rw [cnt, e, ncard_union_eq hd (finite_window hw a) ((finite_window hw L).inter_of_left _)]
    rfl
  omega

theorem aemeasurable_num {a a' : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ a') (h2 : a' ≤ L) :
    AEMeasurable (fun w => num (part L w) (Ioc a a')) gapLaw := by
  refine ((aemeasurable_cnt (h0.trans h1)).sub (aemeasurable_cnt h0)).congr ?_
  filter_upwards [Greedy.ae_good] with w hw using (num_part hw h0 h1 h2).symm

theorem null_num {a a' : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ a') (h2 : a' ≤ L) (p : ℕ → Prop) :
    NullMeasurableSet {w | p (num (part L w) (Ioc a a'))} gapLaw :=
  (aemeasurable_num h0 h1 h2).nullMeasurable (MeasurableSet.of_discrete (s := {c | p c}))

theorem null_loc (b : ℕ) : NullMeasurableSet {w | Loc G s L (part L w) b} gapLaw := by
  by_cases h : s ≤ b ∧ b + 2 * G + 1 + s ≤ L
  swap
  · rw [show {w | Loc G s L (part L w) b} = ∅ from
      eq_empty_of_forall_notMem fun w hw => h ⟨hw.1, hw.2.1⟩]
    exact MeasurableSet.empty.nullMeasurableSet
  have hL : (b : ℝ) + 2 * G + 1 ≤ L := by exact_mod_cast (by omega : b + 2 * G + 1 ≤ L)
  have hb := b.cast_nonneg (α := ℝ)
  have hG := G.cast_nonneg (α := ℝ)
  have e : {w | Loc G s L (part L w) b} =
      {w | num (part L w) (Ioc b (b + G)) = 0} ∩ {w | num (part L w) (Ioc (b + G) (b + G + 1)) = 1} ∩
      {w | num (part L w) (Ioc (b + G + 1) (b + 2 * G + 1)) = 0} ∩
      (⋂ m : ℕ, ⋂ _ : m < b, {w | (num (part L w) (Ioc (b - m - 1) b) : ℝ) ≤ 3 / 2 * m + 20}) ∩
      ⋂ m : ℕ, ⋂ _ : m < L - (b + 2 * G + 1), {w | (num (part L w)
        (Ioc (b + 2 * G + 1) (b + 2 * G + 1 + m + 1)) : ℝ) ≤ 20 + 2 * m} := by
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩,
      fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h.1, h.2, h1, h2, h3, h4, h5⟩⟩
  rw [e]
  refine ((((null_num hb (by linarith) (by linarith) (· = 0)).inter
    (null_num (by linarith) (by linarith) (by linarith) (· = 1))).inter
    (null_num (by linarith) (by linarith) hL (· = 0))).inter
    (.iInter fun m => .iInter fun hm => ?_)).inter (.iInter fun m => .iInter fun hm => ?_)
  · have : (m : ℝ) + 1 ≤ b := by exact_mod_cast hm
    have := m.cast_nonneg (α := ℝ)
    exact null_num (by linarith) (by linarith) (by linarith) fun c => (c : ℝ) ≤ 3 / 2 * m + 20
  · have : (b : ℝ) + 2 * G + 1 + m + 1 ≤ L := by
      exact_mod_cast (by omega : b + 2 * G + 1 + m + 1 ≤ L)
    have := m.cast_nonneg (α := ℝ)
    exact null_num (by linarith) (by linarith) (by linarith) fun c => (c : ℝ) ≤ 20 + 2 * m

theorem null_ends (b b' : ℕ) : NullMeasurableSet {w | Ends G s L (part L w) b b'} gapLaw := by
  have e : {w | Ends G s L (part L w) b b'} = {w | Loc G s L (part L w) b} ∩
      (⋂ c : ℕ, ⋂ _ : c < b, {w | Loc G s L (part L w) c}ᶜ) ∩ {w | Loc G s L (part L w) b'} ∩
      (⋂ c : ℕ, ⋂ _ : b' < c, {w | Loc G s L (part L w) c}ᶜ) ∩ {_w | b + 2 * G + 1 ≤ b'} := by
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, Ends]
    tauto
  rw [e]
  exact ((((null_loc b).inter (.iInter fun c => .iInter fun _ => (null_loc c).compl)).inter
    (null_loc b')).inter (.iInter fun c => .iInter fun _ => (null_loc c).compl)).inter
    (MeasurableSet.const _).nullMeasurableSet

theorem null_best (hl : 0 < lam) (cs : List ℕ) :
    NullMeasurableSet {w | Best G s L lam (part L w) cs} gapLaw := by
  let E (b b' a N : ℕ) : Set (ℕ → ℝ) := {w | Ends G s L (part L w) b b'} ∩
    ({w | time w (a + 1) ∈ Ioc (b + G : ℝ) (b + G + 1)} ∩
    ({w | time w (a + N + 1) ∈ Ioc (b' + G : ℝ) (b' + G + 1)} ∩ ({_w | 1 ≤ N} ∩
      Gaps.part a N ⁻¹' {x | 1 ≤ N ∧ StrictMono x ∧ OnlyBest (model lam) (pad x) N cs})))
  have hE : ∀ b b' a N, NullMeasurableSet (E b b' a N) gapLaw := fun b b' a N => by
    refine (null_ends b b').inter (MeasurableSet.nullMeasurableSet ?_)
    refine (Greedy.measurable_time _ measurableSet_Ioc).inter
      ((Greedy.measurable_time _ measurableSet_Ioc).inter ((MeasurableSet.const _).inter
        (Gaps.measurable_part a N ?_)))
    by_cases hN : 1 ≤ N
    · simpa [hN] using meas_goal lam hl N cs hN
    · simp [hN]
  refine (NullMeasurableSet.iUnion fun b => .iUnion fun b' => .iUnion fun a => .iUnion fun N =>
    hE b b' a N).congr ?_
  filter_upwards [Greedy.ae_good] with w hw
  have hm := Greedy.time_strictMono hw.1
  have pts : ∀ a N, time w (a + 1) ∈ Ioc 0 (L : ℝ) → time w (a + N + 1) ∈ Ioc 0 (L : ℝ) →
      Points (part L w) (time w (a + 1)) (time w (a + N + 1)) N (pad (Gaps.part a N w)) := by
    intro a N h1 h2
    refine points_congr ?_ (Steady.points_part hw.1 a N)
    ext x
    exact ⟨fun ⟨h3, h4⟩ => ⟨⟨h3, h1.1.trans_le h4.1, h4.2.trans h2.2⟩, h4⟩,
      fun ⟨h3, h4⟩ => ⟨h3.1, h4⟩⟩
  constructor
  · intro H
    simp only [mem_iUnion] at H
    obtain ⟨b, b', a, N, h1, h2, h3, h4, -, h5, h6⟩ := H
    have k1 : time w (a + 1) ∈ Ioc 0 (L : ℝ) := by
      have := h1.1.2.1
      have : (b : ℝ) + 2 * G + 1 ≤ L := by exact_mod_cast (by omega : b + 2 * G + 1 ≤ L)
      have := G.cast_nonneg (α := ℝ); have := b.cast_nonneg (α := ℝ)
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have k2 : time w (a + N + 1) ∈ Ioc 0 (L : ℝ) := by
      have := h1.2.2.1.2.1
      have : (b' : ℝ) + 2 * G + 1 ≤ L := by exact_mod_cast (by omega : b' + 2 * G + 1 ≤ L)
      have := G.cast_nonneg (α := ℝ); have := b'.cast_nonneg (α := ℝ)
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact ⟨b, b', h1, _, ⟨⟨⟨a, rfl⟩, k1⟩, h2⟩, _, ⟨⟨⟨a + N, rfl⟩, k2⟩, h3⟩,
      (between_iff (pts a N k1 k2)).2 ⟨h4, h6⟩⟩
  · rintro ⟨b, b', h1, _, ⟨⟨⟨a, rfl⟩, k1⟩, h2⟩, _, ⟨⟨⟨a', rfl⟩, k2⟩, h3⟩, h4⟩
    dsimp only at *
    have h5 : a < a' := by
      have h6 : time w (a + 1) < time w (a' + 1) := by
        have : (b : ℝ) + 2 * G + 1 ≤ b' := by exact_mod_cast h1.2.2.2.2
        have := G.cast_nonneg (α := ℝ)
        linarith [h2.2, h3.1]
      simpa using hm.lt_iff_lt.1 h6
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h5.le
    have h6 := (between_iff (pts a N k1 k2)).1 h4
    simp only [mem_iUnion]
    refine ⟨b, b', a, N, h1, h2, h3, h6.1, h6.1, fun i j hij => hm ?_, h6.2⟩
    have : (i : ℕ) < j := hij
    omega

theorem aemeasurable_Z (hl : 0 < lam) (k : ℕ) :
    AEMeasurable (fun w => Z G s L k lam (part L w)) gapLaw := by
  refine NullMeasurable.aemeasurable fun A _ => ?_
  have e : (fun w => Z G s L k lam (part L w)) ⁻¹' A =
      (⋃ cs ∈ {cs | size k cs ∈ A}, {w | Best G s L lam (part L w) cs}) ∪
        ((⋂ cs, {w | Best G s L lam (part L w) cs}ᶜ) ∩ {_w | 0 ∈ A}) := by
    ext w
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_ofPred_eq, exists_prop]
    by_cases h : ∃ cs, Best G s L lam (part L w) cs
    · obtain ⟨cs, h⟩ := h
      rw [Z_eq h]
      constructor
      · intro h1; exact .inl ⟨cs, h1, h⟩
      · rintro (⟨cs', h1, h2⟩ | ⟨h1, -⟩)
        · rwa [best_unique h h2]
        · exact absurd h (h1 cs)
    · rw [Z_zero h]
      push Not at h
      constructor
      · intro h1; exact .inr ⟨h, h1⟩
      · rintro (⟨cs', -, h2⟩ | ⟨-, h1⟩)
        · exact absurd h2 (h cs')
        · exact h1
  rw [e]
  exact (NullMeasurableSet.biUnion (to_countable _) fun cs _ => null_best hl cs).union
    ((NullMeasurableSet.iInter fun cs => (null_best hl cs).compl).inter
      (MeasurableSet.const _).nullMeasurableSet)

/-! ### The mean -/

theorem Z_ae (k : ℕ) (lam : ℝ) : ∀ᵐ w ∂gapLaw, Z G s L k lam (part L w) ≤ cnt L w := by
  filter_upwards [Greedy.ae_good] with w hw using Z_le (finite_window hw L) k

theorem integrable_Z (hl : 0 < lam) (k : ℕ) :
    Integrable (fun w => (Z G s L k lam (part L w) : ℝ)) gapLaw := by
  refine (cnt_mean L.cast_nonneg).1.mono'
    (measurable_from_top.comp_aemeasurable (aemeasurable_Z hl k)).aestronglyMeasurable ?_
  filter_upwards [Z_ae (G := G) (s := s) k lam] with w hw
  rw [Real.norm_natCast]; exact_mod_cast hw

/-- The mean number of entries `k` per unit of length. -/
def rate (G s L k : ℕ) (lam : ℝ) : ℝ := (∫ w, (Z G s L k lam (part L w) : ℝ) ∂gapLaw) / L

theorem rate_mem (hl : 0 < lam) (hL : 0 < L) (k : ℕ) :
    0 ≤ rate G s L k lam ∧ rate G s L k lam ≤ 1 := by
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨div_nonneg (integral_nonneg fun w => Nat.cast_nonneg _) h0.le, ?_⟩
  rw [rate, div_le_one h0]
  refine (integral_mono_ae (integrable_Z hl k) (cnt_mean h0.le).1 ?_).trans_eq (cnt_mean h0.le).2
  filter_upwards [Z_ae (G := G) (s := s) k lam] with w hw
  exact_mod_cast hw

theorem rate_sum (hl : 0 < lam) (hL : 0 < L) (K : ℕ) :
    |rate G s L 0 lam - ∑ k ∈ Finset.range K, rate G s L (k + 1) lam| ≤ 1 / (K + 1) := by
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := integral_finsetSum (μ := gapLaw) (Finset.range K) fun k _ =>
    integrable_Z (G := G) (s := s) (L := L) hl (k + 1)
  have h2 := integrable_finsetSum (μ := gapLaw) (Finset.range K) fun k _ =>
    integrable_Z (G := G) (s := s) (L := L) hl (k + 1)
  simp only [rate]
  rw [← Finset.sum_div, ← h1, ← sub_div, ← integral_sub (integrable_Z hl 0) h2, abs_div,
    abs_of_pos h0, div_le_iff₀ h0]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae ((integrable_Z hl 0).sub h2).abs
    ((cnt_mean h0.le).1.div_const (K + 1)) ?_).trans_eq ?_
  · filter_upwards [Greedy.ae_good] with w hw using Z_sum (finite_window hw L) K
  · rw [integral_div, (cnt_mean h0.le).2]; ring

/-! ### Continuity -/

theorem best_transfer (H : ∀ σ ∈ Ξ, ∀ σ' ∈ Ξ, σ < σ' → ∃ cs, Between (model lam) Ξ σ σ' cs ∧
    Between (model lam₀) Ξ σ σ' cs) (h : Best G s L lam Ξ cs) : Best G s L lam₀ Ξ cs := by
  obtain ⟨b, b', he, σ, h1, σ', h2, h3⟩ := h
  have hlt : σ < σ' := by
    have : (b : ℝ) + 2 * G + 1 ≤ b' := by exact_mod_cast he.2.2.2.2
    have := G.cast_nonneg (α := ℝ)
    linarith [h1.2.2, h2.2.1]
  obtain ⟨cs', h4, h5⟩ := H σ h1.1 σ' h2.1 hlt
  rw [between_unique h3 h4]
  exact ⟨b, b', he, σ, h1, σ', h2, h5⟩

theorem Z_near (H : ∀ σ ∈ Ξ, ∀ σ' ∈ Ξ, σ < σ' → ∃ cs, Between (model lam) Ξ σ σ' cs ∧
    Between (model lam₀) Ξ σ σ' cs) : Z G s L k lam Ξ = Z G s L k lam₀ Ξ := by
  by_cases h : ∃ cs, Best G s L lam Ξ cs
  · obtain ⟨cs, h⟩ := h
    rw [Z_eq h, Z_eq (best_transfer H h)]
  · rw [Z_zero h, Z_zero]
    rintro ⟨cs, h'⟩
    exact h ⟨cs, best_transfer (fun σ h1 σ' h2 h3 => (H σ h1 σ' h2 h3).imp fun _ h => h.symm) h'⟩

/-- The best lists for the points of one stretch. -/
def Fine (κ L lam : ℝ) (Ξ : Set ℝ) : Prop := ∀ σ ∈ Ξ, ∀ σ' ∈ Ξ, σ < σ' →
  ∃ cs, ∀ S, Close κ (Ioc 0 L) (model lam) S → Between S Ξ σ σ' cs

theorem fine_fail {ε M η : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) (hL : 0 < L) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ lam ∈ Icc ε M,
      gapLaw {w | ¬Fine κ L lam (part L w)} ≤ ENNReal.ofReal η := by
  obtain ⟨κ, hκ, H⟩ := stable_of no_tie_goal ε M L η hε hεM (by exact_mod_cast hL) hη
  refine ⟨κ, hκ, fun lam hl => le_trans (measure_mono ?_) (H lam hl)⟩
  rintro w (hw : ¬_)
  change ¬_
  refine fun h => hw ?_
  intro σ hσ σ' hσ' hlt
  obtain ⟨cs, hcs⟩ := h σ hσ σ' hσ' hlt
  refine ⟨cs, fun S hS => between_congr ?_ (hcs S hS)⟩
  ext x
  exact ⟨fun ⟨h3, h4⟩ => ⟨⟨h3, hσ.2.1.trans_le h4.1, h4.2.trans hσ'.2.2⟩, h4⟩,
    fun ⟨h3, h4⟩ => ⟨h3.1, h4⟩⟩

theorem rate_cont {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) (hL : 0 < L) (k : ℕ) :
    ContinuousOn (rate G s L k) (Icc ε M) := by
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  intro lam₀ hlam₀
  have hl0 : 0 < lam₀ := hε.trans_le hlam₀.1
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro η hη
  set A : ℝ := L ^ 2 + L
  have hA : 0 < A := by positivity
  set a := η * L / (4 * A) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨κ, hκ, H⟩ := fine_fail hε hεM hL (show 0 < a * (η * L / 4) by positivity)
  have hc : ContinuousAt (fun lam : ℝ => L * |1 / lam - 1 / lam₀|) lam₀ := by
    have : lam₀ ≠ 0 := hl0.ne'
    exact continuousAt_const.mul (ContinuousAt.abs (by fun_prop (disch := assumption)))
  have hn : ∀ᶠ lam in 𝓝 lam₀, L * |1 / lam - 1 / lam₀| < κ :=
    hc.eventually_lt continuousAt_const (by simpa using hκ)
  filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with lam h1 h2
  have hl : 0 < lam := hε.trans_le h2.1
  have hC := Steady.close_model hl0 hl h1.le
  set T := toMeasurable gapLaw {w | ¬Fine κ L lam₀ (part L w)}
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT1 : gapLaw.real T ≤ a * (η * L / 4) := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (H lam₀ hlam₀)
  have i1 : Integrable (fun w => a * (cnt L w : ℝ) ^ 2 + T.indicator (fun _ => a⁻¹) w) gapLaw :=
    ((cnt_sq h0.le).1.const_mul a).add ((integrable_const _).indicator hT)
  rw [Real.dist_eq, rate, rate, ← sub_div, ← integral_sub (integrable_Z hl k) (integrable_Z hl0 k),
    abs_div, abs_of_pos h0, div_lt_iff₀ h0]
  refine (abs_integral_le_integral_abs.trans (integral_mono_ae
    ((integrable_Z hl k).sub (integrable_Z hl0 k)).abs i1 ?_)).trans_lt ?_
  · filter_upwards [Greedy.ae_good] with w hw
    have h3 := Z_le (G := G) (s := s) (L := L) (lam := lam) (finite_window hw L) k
    have h4 := Z_le (G := G) (s := s) (L := L) (lam := lam₀) (finite_window hw L) k
    by_cases hw' : w ∈ T
    · rw [indicator_of_mem hw']
      have h5 : |((Z G s L k lam (part L w) : ℕ) : ℝ) - Z G s L k lam₀ (part L w)| ≤ cnt L w := by
        have h3' : ((Z G s L k lam (part L w) : ℕ) : ℝ) ≤ cnt L w := by exact_mod_cast h3
        have h4' : ((Z G s L k lam₀ (part L w) : ℕ) : ℝ) ≤ cnt L w := by exact_mod_cast h4
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Z G s L k lam (part L w)),
          Nat.cast_nonneg (α := ℝ) (Z G s L k lam₀ (part L w))]
      refine h5.trans ?_
      have h6 : 0 ≤ a⁻¹ * (a * cnt L w - 1 / 2) ^ 2 := by positivity
      have h7 : a⁻¹ * (a * cnt L w - 1 / 2) ^ 2 =
          a * (cnt L w : ℝ) ^ 2 - cnt L w + a⁻¹ / 4 := by field_simp; ring
      have h8 : 0 < a⁻¹ := by positivity
      linarith
    · have h5 : Fine κ L lam₀ (part L w) := by
        by_contra h; exact hw' (subset_toMeasurable _ _ h)
      simp only [Pi.sub_apply]
      rw [Z_near (lam := lam) (lam₀ := lam₀) fun σ h1 σ' h2 h3 => (h5 σ h1 σ' h2 h3).imp
        fun cs hcs => ⟨hcs _ hC, hcs _ (Move.close_refl hκ hl0 _)⟩, sub_self, abs_zero,
        indicator_of_notMem hw']
      positivity
  · rw [integral_add ((cnt_sq h0.le).1.const_mul a) ((integrable_const _).indicator hT),
      integral_const_mul, (cnt_sq h0.le).2, integral_indicator hT]
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    have h3 : a * A = η * L / 4 := by rw [ha]; field_simp
    have h4 : gapLaw.real T * a⁻¹ ≤ η * L / 4 := by
      refine (mul_le_mul_of_nonneg_right hT1 (by positivity)).trans_eq ?_
      field_simp
    have h5 : 0 < η * L := by positivity
    change a * A + _ < _
    linarith

end TameBins.Profile.Lln
