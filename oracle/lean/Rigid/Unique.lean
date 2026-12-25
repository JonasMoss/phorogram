module

public import Rigid.Interface
public import Rigid.SharedSmall
public import Rigid.UniqueConc
public import FreeCuts.TurningDraw

/-!
# The best histogram is unique

Between two neighbouring shared knots all best histograms agree (`Agreement`), if there are enough
observations. The distances of the shared knots of `SharedKnots` have a constant lower bound, and
all intervals of this length have enough observations by `count_intervals`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f f' f'' : ℝ → ℝ} {X : Fin n → ℝ} {s s' : List Knot}

/-- Two partitions with the same knots are equal. -/
theorem partition_ext (h : IsPartition X s) (h' : IsPartition X s') (hz : ∀ z, z ∈ s ↔ z ∈ s') :
    s = s' := by
  have : Std.Irrefl fun p q : Knot => p.1 < q.1 := ⟨fun p => lt_irrefl p.1⟩
  exact h.pairwise.eq_of_mem_iff h'.pairwise hz

/-- The step of a list that contains `x`. -/
theorem exists_step {R : Knot → Knot → Prop} {x : ℝ} {b : Knot} : ∀ {K : List Knot} {a : Knot},
    a.1 ≤ x → x ≤ b.1 → a ≠ b → (a :: K).getLast? = some b → (a :: K).IsChain R →
      ∃ p q, p ∈ a :: K ∧ q ∈ a :: K ∧ R p q ∧ p.1 ≤ x ∧ x ≤ q.1
  | [], a, _, _, hab, hl, _ => by simp at hl; exact (hab hl).elim
  | c :: K, a, ha, hb, _, hl, hc => by
    rw [List.isChain_cons_cons] at hc
    rcases le_or_gt x c.1 with h | h
    · exact ⟨a, c, by simp, by simp, hc.1, ha, h⟩
    · have hcb : c ≠ b := fun e => by rw [e] at h; exact h.not_ge hb
      obtain ⟨p, q, hp, hq, hr⟩ := exists_step h.le hb hcb (by simpa using hl) hc.2
      exact ⟨p, q, by simp [List.mem_cons.1 hp], by simp [List.mem_cons.1 hq], hr⟩

/-- A lower bound for `f`. -/
theorem Smooth2.lower (h : Smooth2 f f' f'') : ∃ m, 0 < m ∧ ∀ x ∈ Icc (0 : ℝ) 1, m ≤ f x := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (fun x hx => (h.one x hx).continuousWithinAt : ContinuousOn f (Icc (0 : ℝ) 1))
  exact ⟨f x, h.pos x hx, fun y hy => hm hy⟩

/-- Shared knots with enough observations between neighbours leave one best histogram. -/
theorem existsUnique_of_shared {δ a : ℝ} {K : List Knot} (hf : Smooth2 f f' f'') (hn : 0 < n)
    (ha : 0 < a) (hs : Monotonic f)
    (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) (hK : Shared f X a δ K)
    (hD : ∀ p q : Knot, p.1 < q.1 → q.1 ≤ p.1 + δ →
      (StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) →
      3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2 →
      (∀ s, IsOptimal f X s → p ∈ s ∧ q ∈ s) →
      ∀ s s', IsOptimal f X s → IsOptimal f X s' →
        ∀ z : Knot, p.1 ≤ z.1 → z.1 ≤ q.1 → (z ∈ s ↔ z ∈ s'))
    (hc : ∀ x y : ℝ, 0 ≤ x → x + a ≤ y → y ≤ 1 →
      3 / 4 * (n * ∫ t in x..y, f t) ≤ (below X y : ℝ) - upto X x) :
    ∃! s, IsOptimal f X s := by
  obtain ⟨s, h⟩ := exists_optimal hf.density hn hX
  refine ⟨s, h, fun s' h' => ?_⟩
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∀ z : Knot, z.1 = x → (z ∈ s' ↔ z ∈ s) := by
    intro x hx z hz
    obtain ⟨K', rfl⟩ : ∃ t, K = (0, 0) :: t := List.head?_eq_some_iff.1 hK.first
    obtain ⟨p, q, hp, hq, hr, h1, h2⟩ := exists_step (a := (0, 0)) (b := (1, n)) hx.1 hx.2
      (by simp) hK.last hK.step
    have ip := h.1.mem_Icc _ (hK.mem s h p hp)
    have iq := h.1.mem_Icc _ (hK.mem s h q hq)
    have sub : Icc p.1 q.1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ip.1 iq.2
    refine hD p q (by linarith [hr.1]) hr.2 (hs.imp (·.mono sub) (·.mono sub)) ?_
      (fun t ht => ⟨hK.mem t ht p hp, hK.mem t ht q hq⟩) s' s h' h z (hz ▸ h1) (hz ▸ h2)
    have k1 : (below X q.1 : ℝ) ≤ q.2 := by exact_mod_cast (h.1.count q (hK.mem s h q hq)).1
    have k2 : (p.2 : ℝ) ≤ upto X p.1 := by exact_mod_cast (h.1.count p (hK.mem s h p hp)).2
    linarith [hc p.1 q.1 ip.1 hr.1 iq.2]
  refine partition_ext h'.1 h.1 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · exact (key _ (h'.1.mem_Icc _ hz) z rfl).1 hz
  · exact (key _ (h.1.mem_Icc _ hz) z rfl).2 hz

/-- The bound of `count_intervals` is small. -/
theorem small_count (A : ℝ) {b : ℝ} (hb : 0 < b) : Small fun n => A * Real.exp (-(n * b)) := by
  refine ⟨|A|, b, hb, fun n => ?_⟩
  have h : (n : ℝ) ^ (1/6 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    · calc (n : ℝ) ^ (1/6 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
        _ = n := Real.rpow_one _
  change A * Real.exp (-(n * b)) ≤ _
  rw [mul_comm (n : ℝ) b]
  gcongr
  exact le_abs_self A

/-- **Uniqueness** from parts C and D. -/
theorem unique_of (hD : Agreement) (hC : SharedKnots) : UniqueBest := by
  intro f f' f'' hf hs
  obtain ⟨δ, hδ, hD⟩ := hD f f' f'' hf
  obtain ⟨a, C, c, ha, hc, hC⟩ := hC f f' f'' hf hs δ hδ
  obtain ⟨m, hm, hfm⟩ := hf.lower
  have hp := law_prob hf.density
  have hP (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => law f); infer_instance
  have h1 : Small fun n => (sampleLaw f n).real {X | ¬ ∃ K, Shared f X a δ K} := ⟨C, c, hc, hC⟩
  have h2 := small_count (32 / (m * a) + 4) (show 0 < (m * a) ^ 2 / 128 by positivity)
  refine (h1.add h2).of_eventually (fun n => measureReal_le_one) ?_
  filter_upwards [eventually_gt_atTop 0] with n n0
  have h3 := count_intervals hf.density n hm ha hfm
  rw [mul_div_assoc] at h3
  have hX : ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Icc (0 : ℝ) 1 :=
    ae_sample hf.density (by rw [ae_iff]; exact law_compl hf.density)
  have h4 : (sampleLaw f n).real {X | ¬ ∃! s, IsOptimal f X s} ≤ (sampleLaw f n).real
      ({X | ¬ ∃ K, Shared f X a δ K} ∪ {X | ¬ ∀ x y : ℝ, 0 ≤ x → x + a ≤ y → y ≤ 1 →
        3 / 4 * (n * ∫ t in x..y, f t) ≤ (below X y : ℝ) - upto X x}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hX, hD n n0] with X x1 x2 (x3 : ¬ _)
    by_contra hne
    simp only [Set.mem_union, not_or] at hne
    obtain ⟨⟨K, hK⟩, hy⟩ := And.intro (not_not.1 hne.1) (not_not.1 hne.2)
    exact x3 (existsUnique_of_shared hf n0 ha hs x1 hK x2 hy)
  exact h4.trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h3))

end Rigid
