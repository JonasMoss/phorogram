module

public import Rigid.Interface
public import Rigid.UniqueConc
public import FreeCuts.TurningDraw

/-!
# The best histogram is unique

Between two neighbouring shared knots all best histograms agree (`Agreement`), if there are enough
observations. The shared knots of `SharedKnots` have distances of at least `c n^(-1/3)`, and all
intervals of this length have enough observations by `count_intervals`.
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

/-- If `f'` has no zero, then `f` is strictly monotone. -/
theorem Smooth2.strict (h : Smooth2 f f' f'') (h0 : ∀ x ∈ Icc (0 : ℝ) 1, f' x ≠ 0) :
    StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1) := by
  have hc : ContinuousOn f (Icc 0 1) := fun x hx => (h.one x hx).continuousWithinAt
  have hd : ∀ x ∈ interior (Icc (0 : ℝ) 1), deriv f x = f' x := fun x hx =>
    ((h.one x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)).deriv
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc 0 1) h.one h0 with k | k
  · exact .inr (strictAntiOn_of_deriv_neg (convex_Icc 0 1) hc fun x hx => by
      rw [hd x hx]; exact k x (interior_subset hx))
  · exact .inl (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc fun x hx => by
      rw [hd x hx]; exact k x (interior_subset hx))

/-- A lower bound for `f`. -/
theorem Smooth2.lower (h : Smooth2 f f' f'') : ∃ m, 0 < m ∧ ∀ x ∈ Icc (0 : ℝ) 1, m ≤ f x := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (fun x hx => (h.one x hx).continuousWithinAt : ContinuousOn f (Icc (0 : ℝ) 1))
  exact ⟨f x, h.pos x hx, fun y hy => hm hy⟩

/-- The probability bound of `count_intervals` for lengths of order `n^(-1/3)` is smaller than any
power of `n`. -/
theorem count_bound_small {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    (32 / (m * (c * (n : ℝ) ^ (-(1/3) : ℝ))) + 4) *
      Real.exp (-(n * (m * (c * (n : ℝ) ^ (-(1/3) : ℝ))) ^ 2 / 128)) ≤ 1 / 2 * ((n : ℝ) ^ k)⁻¹ := by
  have hb : 0 < (m * c) ^ 2 / 128 := by positivity
  have t1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * k + 1) _ hb).const_mul
    (32 / (m * c))
  have t2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * k) _ hb).const_mul 4
  have t := t1.add t2
  simp only [mul_zero, add_zero] at t
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(t.comp hy).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_gt_atTop 0] with n hn n0
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  set y := (n : ℝ) ^ (1/3 : ℝ) with hyd
  have y0 : 0 < y := by positivity
  have e1 : (n : ℝ) ^ (-(1/3) : ℝ) = y⁻¹ := by rw [Real.rpow_neg n0'.le]
  have e2 : (n : ℝ) = y ^ 3 := by
    rw [hyd, ← Real.rpow_natCast, ← Real.rpow_mul n0'.le]; norm_num
  simp only [Function.comp_apply, ← hyd] at hn
  have p1 : y ^ (3 * (k : ℝ) + 1) = y ^ (3 * k) * y := by
    rw [Real.rpow_add y0, Real.rpow_one]; congr 1; exact_mod_cast Real.rpow_natCast y (3 * k)
  have p2 : y ^ (3 * (k : ℝ)) = y ^ (3 * k) := by exact_mod_cast Real.rpow_natCast y (3 * k)
  rw [p1, p2] at hn
  have e3 : (n : ℝ) * (m * (c * y⁻¹)) ^ 2 / 128 = (m * c) ^ 2 / 128 * y := by
    rw [e2]; field_simp
  have e4 : 32 / (m * (c * y⁻¹)) = 32 / (m * c) * y := by field_simp
  have e5 : (n : ℝ) ^ k = y ^ (3 * k) := by rw [e2, ← pow_mul]
  rw [e1, e3, e4, e5, ← neg_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- Shared knots with enough observations between neighbours leave one best histogram. -/
theorem existsUnique_of_shared {δ a : ℝ} {K : List Knot} (hf : Smooth2 f f' f'') (hn : 0 < n)
    (ha : 0 < a) (hs : StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1))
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

/-- **Uniqueness** from parts C and D. -/
theorem unique_of (hD : Agreement) (hC : SharedKnots) : UniqueBest := by
  intro f f' f'' hf h0 k
  obtain ⟨c, hc, hC⟩ := hC f f' f'' hf h0
  obtain ⟨δ, hδ, hD⟩ := hD f f' f'' hf
  obtain ⟨m, hm, hfm⟩ := hf.lower
  have hs := hf.strict h0
  have hp := law_prob hf.density
  filter_upwards [hC δ hδ (k + 1), count_bound_small hm hc k, eventually_ge_atTop 2]
    with n h1 h2 hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < n := by omega
  have ha : 0 < c * (n : ℝ) ^ (-(1/3) : ℝ) := by positivity
  have hP : IsProbabilityMeasure (sampleLaw f n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => law f); infer_instance
  have h3 := (count_intervals hf.density n hm ha hfm).trans h2
  have hX : ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Icc (0 : ℝ) 1 :=
    ae_sample hf.density (by rw [ae_iff]; exact law_compl hf.density)
  have h4 : (sampleLaw f n).real {X | ¬ ∃! s, IsOptimal f X s} ≤ (sampleLaw f n).real
      ({X | ¬ ∃ K, Shared f X (c * (n : ℝ) ^ (-(1/3) : ℝ)) δ K} ∪
        {X | ¬ ∀ x y : ℝ, 0 ≤ x → x + c * (n : ℝ) ^ (-(1/3) : ℝ) ≤ y → y ≤ 1 →
          3 / 4 * (n * ∫ t in x..y, f t) ≤ (below X y : ℝ) - upto X x}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hX, hD n n0] with X x1 x2 (x3 : ¬ _)
    by_contra hne
    simp only [Set.mem_union, not_or] at hne
    obtain ⟨⟨K, hK⟩, hy⟩ := And.intro (not_not.1 hne.1) (not_not.1 hne.2)
    exact x3 (existsUnique_of_shared hf n0 ha hs x1 hK x2 hy)
  refine h4.trans ((measureReal_union_le _ _).trans ((add_le_add h1 h3).trans ?_))
  have h5 : ((n : ℝ) ^ (k + 1))⁻¹ ≤ 1 / 2 * ((n : ℝ) ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, mul_comm]
    gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) hn'
  linarith

end Rigid
