module

public import TameBins.LongEvents
public import TameBins.LongMonoGain
import Mathlib.Tactic

/-!
# The event for a monotone density, for the Poisson model and for `n` observations

`Tame f n I α β θ w`: for the sample `w`, of any size, the count error between the middle `p` of the
stretch and each `t` in `I` outside of the stretch is at most `θ n Φ(t)`, for all allowed counts at `t`.
It is an event of the data in `I` (`Tame.measurable`). For `θ = 1/2` it fails with a probability of at
most `C exp (-c H³)` (`Model.tame`). There is no logarithm, as `Φ` grows at least like a line.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Long
open OracleCount (Batch draw countIn poissonSample)
open OracleCount.CLT (countField countIn_field)
open FreeCuts (below upto)
open Profile.Tails.Cut (pop dist dist_mono pop_nonneg)

variable {n : ℕ} {f : ℝ → ℝ} {w : Batch} {I : Set ℝ} {α β φ s p t y θ C : ℝ} {i : ℕ}

/-- The error of the count between `p`, with its left count, and `t`, with the count `i`. -/
def miss (f : ℝ → ℝ) (n : ℕ) (w : Batch) (p t : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) - below w.2 p) - n * ∫ x in p..t, f x

/-- **The event.** The sample may have any size, and `n f` is the intensity. -/
def Tame (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (α β θ : ℝ) (w : Batch) : Prop :=
  ∀ t ∈ I, t ≤ α ∨ β ≤ t → ∀ i : ℕ, below w.2 t ≤ i → i ≤ upto w.2 t →
    |miss f n w (mid α β) t i| ≤ θ * (n * bend f (mid α β) t)

theorem Tame.mono {J : Set ℝ} {θ' : ℝ} (h : Tame f n I α β θ w) (hJ : J ⊆ I) (hθ : θ ≤ θ') :
    Tame f n J α β θ' w := fun t ht hE i h1 h2 =>
  (h t (hJ ht) hE i h1 h2).trans
    (mul_le_mul_of_nonneg_right hθ (mul_nonneg (Nat.cast_nonneg _) bend_nonneg))

theorem miss_below (hf : Density f) (n : ℕ) (w : Batch) (p t : ℝ) :
    miss f n w p t (below w.2 t) = devB f n w p t := by
  have h : dist f t - dist f p = ∫ x in p..t, f x := hf.cdf_diff p t
  rw [miss, devB, ← h]; ring

theorem abs_le_ends {a b c d B : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : |a - d| ≤ B) (h4 : |c - d| ≤ B) :
    |b - d| ≤ B := by
  rw [abs_le] at *; constructor <;> linarith

theorem miss_ends {B : ℝ} (h1 : below w.2 t ≤ i) (h2 : i ≤ upto w.2 t)
    (h3 : |miss f n w p t (below w.2 t)| ≤ B) (h4 : |miss f n w p t (upto w.2 t)| ≤ B) :
    |miss f n w p t i| ≤ B := by
  unfold miss at *
  rw [sub_sub] at *
  exact abs_le_ends (by exact_mod_cast h1) (by exact_mod_cast h2) h3 h4

theorem continuous_miss (hf : Density f) (n : ℕ) (w : Batch) (p : ℝ) (i : ℕ) :
    Continuous fun t => miss f n w p t i := by
  unfold miss
  exact continuous_const.sub ((intervalIntegral.continuous_primitive
    (fun _ _ => hf.integrable.intervalIntegrable) p).const_mul _)

theorem continuous_bend (hf : Density f) (p : ℝ) : Continuous (bend f p) :=
  (intervalIntegral.continuous_primitive (fun _ _ =>
    (hf.integrable.intervalIntegrable.sub intervalIntegrable_const).abs) p).abs

theorem below_left (w : Batch) (t : ℝ) : ∀ᶠ r in 𝓝[<] t, below w.2 r = below w.2 t := by
  have h : ∀ᶠ r in 𝓝[<] t, ∀ i, w.2 i < t → w.2 i < r := eventually_all.2 fun i => by
    by_cases hi : w.2 i < t
    · filter_upwards [Ioo_mem_nhdsLT hi] with r hr _ using hr.1
    · exact .of_forall fun _ h => (hi h).elim
  filter_upwards [h, self_mem_nhdsWithin] with r hr hrt
  exact le_antisymm (FreeCuts.below_mono w.2 (le_of_lt hrt)) (Finset.card_le_card fun i => by
    simpa using hr i)

theorem below_right (w : Batch) (t : ℝ) : ∀ᶠ r in 𝓝[>] t, below w.2 r = upto w.2 t := by
  filter_upwards [FreeCuts.upto_right w.2 t] with r hr
  have := FreeCuts.below_le_upto w.2 r
  omega

/-- A large error at a place with any count gives one with the left count at a close place. -/
theorem miss_near (hf : Density f) (h1 : below w.2 t ≤ i) (h2 : i ≤ upto w.2 t)
    (hy : y < |miss f n w p t i|) {V : ℝ} (hV : pop f n p t < V) :
    ∃ r, pop f n p r ≤ V ∧ y ≤ |devB f n w p r| := by
  by_cases h3 : y < |miss f n w p t (below w.2 t)|
  · rw [miss_below hf] at h3; exact ⟨t, hV.le, h3.le⟩
  have h4 : y < |miss f n w p t (upto w.2 t)| := by
    by_contra! h4; exact absurd (miss_ends h1 h2 (not_lt.1 h3) h4) (not_le.2 hy)
  have hc := dist_cont hf
  have l1 : Tendsto (fun r => pop f n p r) (𝓝[>] t) (𝓝 (pop f n p t)) := by
    unfold pop
    exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
  have l2 := ((continuous_miss hf n w p (upto w.2 t)).abs.tendsto t).mono_left
    (nhdsWithin_le_nhds (s := Ioi t))
  obtain ⟨r, a1, a2, a3⟩ := ((l1.eventually_lt_const hV).and
    ((l2.eventually_const_lt h4).and (below_right w t))).exists
  refine ⟨r, a1.le, ?_⟩
  rw [← miss_below hf, a3]; exact a2.le

/-! ## The event is an event of the data in `I` -/

theorem mem_mid (h : α < β) (hE : Icc α β ⊆ I) : mid α β ∈ I :=
  hE ⟨(mid_mem h).1.le, (mid_mem h).2.le⟩

theorem miss_measurable (hI : I.OrdConnected) (hp : p ∈ I) (ht : t ∈ I) (B : ℝ) :
    MeasurableSet[countField I] {w | |miss f n w p t (below w.2 t)| ≤ B} ∧
    MeasurableSet[countField I] {w | |miss f n w p t (upto w.2 t)| ≤ B} := by
  have key (S : Set ℝ) (hS : MeasurableSet S) (hSI : S ⊆ I) (g : ℕ → ℝ) :
      MeasurableSet[countField I] {w | |g (countIn S w)| ≤ B} := by
    have h1 := countIn_field hS hSI
    have h2 : MeasurableSet {k : ℕ | |g k| ≤ B} := .of_discrete
    exact h1 h2
  have b1 (w : Batch) (v : ℝ) : (below w.2 v : ℝ) = countIn (Iio v) w := by rw [count_below]
  have b2 (w : Batch) (v : ℝ) : (upto w.2 v : ℝ) = countIn (Iic v) w := by
    rw [← OracleCount.CLT.card_countIn, Nat.card_eq_fintype_card, Fintype.card_subtype, upto]
    simp only [mem_Iic]
  have add (w : Batch) {S T : Set ℝ} (h : Disjoint S T) :
      (countIn (S ∪ T) w : ℝ) = countIn S w + countIn T w := by
    rw [OracleCount.AlmostSure.countIn_union h]; push_cast; rfl
  rcases le_total p t with h | h
  · have e1 (w : Batch) : miss f n w p t (below w.2 t) =
        countIn (Ico p t) w - n * ∫ x in p..t, f x := by
      have := add w (S := Iio p) (T := Ico p t) (disjoint_left.2 fun x hx hy => hy.1.not_gt hx)
      rw [Iio_union_Ico_eq_Iio h] at this
      rw [miss, b1, b1, this]; ring
    have e2 (w : Batch) : miss f n w p t (upto w.2 t) =
        countIn (Icc p t) w - n * ∫ x in p..t, f x := by
      have := add w (S := Iio p) (T := Icc p t) (disjoint_left.2 fun x hx hy => hy.1.not_gt hx)
      rw [Iio_union_Icc_eq_Iic h] at this
      rw [miss, b2, b1, this]; ring
    simp only [e1, e2]
    exact ⟨key _ measurableSet_Ico (Ico_subset_Icc_self.trans (hI.out hp ht))
      fun k => k - n * ∫ x in p..t, f x, key _ measurableSet_Icc (hI.out hp ht)
      fun k => k - n * ∫ x in p..t, f x⟩
  · have e1 (w : Batch) : miss f n w p t (below w.2 t) =
        -(countIn (Ico t p) w : ℝ) - n * ∫ x in p..t, f x := by
      have := add w (S := Iio t) (T := Ico t p) (disjoint_left.2 fun x hx hy => hy.1.not_gt hx)
      rw [Iio_union_Ico_eq_Iio h] at this
      rw [miss, b1, b1, this]; ring
    rcases h.eq_or_lt with rfl | hlt
    · have e2 (w : Batch) : miss f n w t t (upto w.2 t) =
          countIn (Icc t t) w - n * ∫ x in t..t, f x := by
        have := add w (S := Iio t) (T := Icc t t) (disjoint_left.2 fun x hx hy => hy.1.not_gt hx)
        rw [Iio_union_Icc_eq_Iic le_rfl] at this
        rw [miss, b2, b1, this]; ring
      simp only [e1, e2]
      exact ⟨key _ measurableSet_Ico (Ico_subset_Icc_self.trans (hI.out ht hp))
        fun k => -(k:ℝ) - n * ∫ x in t..t, f x, key _ measurableSet_Icc (hI.out hp ht)
        fun k => k - n * ∫ x in t..t, f x⟩
    · have e2 (w : Batch) : miss f n w p t (upto w.2 t) =
          -(countIn (Ioo t p) w : ℝ) - n * ∫ x in p..t, f x := by
        have := add w (S := Iic t) (T := Ioo t p) (disjoint_left.2 fun x hx hy => hy.1.not_ge hx)
        rw [Iic_union_Ioo_eq_Iio hlt] at this
        rw [miss, b2, b1, this]; ring
      simp only [e1, e2]
      exact ⟨key _ measurableSet_Ico (Ico_subset_Icc_self.trans (hI.out ht hp))
        fun k => -(k:ℝ) - n * ∫ x in p..t, f x, key _ measurableSet_Ioo
        (Ioo_subset_Icc_self.trans (hI.out ht hp)) fun k => -(k:ℝ) - n * ∫ x in p..t, f x⟩

/-- **The event is an event of the data in `I`.** -/
theorem Tame.measurable (hf : Density f) (hI : I.OrdConnected) (h : α < β) (hE : Icc α β ⊆ I) :
    MeasurableSet[countField I] {w | Tame f n I α β θ w} := by
  set p := mid α β
  have hp : p ∈ I := mem_mid h hE
  -- countably many places are enough
  set T : Set ℝ := {t ∈ I | (t ≤ α ∨ β ≤ t) ∧
    (t ∈ range ((↑) : ℚ → ℝ) ∪ {α, β} ∪ ({x | IsLeast I x} ∪ {x | IsGreatest I x}))}
  have hT : T.Countable := by
    have h1 : {x | IsLeast I x}.Countable := (show {x | IsLeast I x}.Subsingleton from
      fun x hx y hy => hx.unique hy).countable
    have h2 : {x | IsGreatest I x}.Countable := (show {x | IsGreatest I x}.Subsingleton from
      fun x hx y hy => hx.unique hy).countable
    exact ((((countable_range _).union (by simp)).union (h1.union h2))).mono fun t ht => ht.2.2
  have e : {w | Tame f n I α β θ w} = ⋂ t ∈ T,
      ({w | |miss f n w p t (below w.2 t)| ≤ θ * (n * bend f p t)} ∩
        {w | |miss f n w p t (upto w.2 t)| ≤ θ * (n * bend f p t)}) := by
    ext w
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun H t ht => ⟨H t ht.1 ht.2.1 _ le_rfl (FreeCuts.below_le_upto _ _),
      H t ht.1 ht.2.1 _ (FreeCuts.below_le_upto _ _) le_rfl⟩, fun H t ht htE i h1 h2 => ?_⟩
    by_cases htT : t ∈ T
    · exact miss_ends h1 h2 (H t htT).1 (H t htT).2
    have h3 : t ∉ range ((↑) : ℚ → ℝ) ∪ {α, β} ∪ ({x | IsLeast I x} ∪ {x | IsGreatest I x}) :=
      fun k => htT ⟨ht, htE, k⟩
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, not_or] at h3
    obtain ⟨⟨-, h4, h5⟩, h6, h7⟩ := h3
    obtain ⟨a, ha, hat⟩ : ∃ a ∈ I, a < t := by
      by_contra! k; exact h6 ⟨ht, fun x hx => k x hx⟩
    obtain ⟨b, hb, htb⟩ : ∃ b ∈ I, t < b := by
      by_contra! k; exact h7 ⟨ht, fun x hx => k x hx⟩
    have near : ∀ᶠ r in 𝓝 t, r ∈ I ∧ (r ≤ α ∨ β ≤ r) := by
      have n1 : ∀ᶠ r in 𝓝 t, r ∈ I := by
        filter_upwards [Ioo_mem_nhds hat htb] with r hr
        exact hI.out ha hb (Ioo_subset_Icc_self hr)
      rcases htE with k | k
      · filter_upwards [n1, eventually_lt_nhds (lt_of_le_of_ne k h4)] with r hr hr'
        exact ⟨hr, .inl hr'.le⟩
      · filter_upwards [n1, eventually_gt_nhds (lt_of_le_of_ne k (Ne.symm h5))] with r hr hr'
        exact ⟨hr, .inr hr'.le⟩
    have rL : ∃ᶠ r in 𝓝[<] t, r ∈ range ((↑) : ℚ → ℝ) := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show a < t from ha)
      exact ⟨q, hs ⟨h1, h2⟩, q, rfl⟩
    have rR : ∃ᶠ r in 𝓝[>] t, r ∈ range ((↑) : ℚ → ℝ) := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨a, ha, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show t < a from ha)
      exact ⟨q, hs ⟨h1, h2⟩, q, rfl⟩
    have lim (c : ℕ) {l : Filter ℝ} (hl : l ≤ 𝓝 t) (hr : ∃ᶠ r in l, r ∈ range ((↑) : ℚ → ℝ))
        (hc : ∀ᶠ r in l, below w.2 r = c) : |miss f n w p t c| ≤ θ * (n * bend f p t) := by
      refine le_of_tendsto_of_tendsto_of_frequently
        (((continuous_miss hf n w p c).abs.tendsto t).mono_left hl)
        ((((continuous_bend hf p).const_mul (n:ℝ)).const_mul θ).tendsto t |>.mono_left hl) ?_
      refine (hr.and_eventually ((near.filter_mono hl).and hc)).mono fun r ⟨hq, ⟨hrI, hrE⟩, hrc⟩ => ?_
      have := (H r ⟨hrI, hrE, .inl (.inl hq)⟩).1
      rwa [hrc] at this
    exact miss_ends h1 h2 (lim _ nhdsWithin_le_nhds rL (below_left w t))
      (lim _ nhdsWithin_le_nhds rR (below_right w t))
  rw [e]
  refine @MeasurableSet.biInter _ _ (countField I) _ _ hT fun t ht => ?_
  exact @MeasurableSet.inter _ (countField I) _ _ (miss_measurable hI hp ht.1 _).1
    (miss_measurable hI hp ht.1 _).2

end TameBins.Long
