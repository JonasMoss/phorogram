module

public import TameBins.LinksMove

/-!
# The unit interval: the best contents are those of the optimal histograms

On [0,1] the least loss is attained. A limit of histograms with the same contents and with losses
that tend to the least one is a histogram with these contents and the least loss. So `least` and
`greatest` are the numbers `mMin` and `mMax` of `FreeCuts`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss binLoss height IsTail IsPartition IsOptimal)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {s : List Knot}

/-! ## Partitions are histograms -/

theorem unit_density (hf : FreeCuts.IsDensity f) : Density f :=
  ⟨hf.meas, hf.nonneg, hf.integrable, by
    rw [← hf.total, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf.outside x hx).symm⟩

theorem unit_domain (hf : FreeCuts.IsDensity f) : IsDomain f (Icc 0 1) :=
  ⟨isClosed_Icc, ordConnected_Icc, hf.outside⟩

theorem steps_ge {s : List Knot} {p : Knot} (h : Steps (p :: s)) : ∀ q ∈ p :: s, p.1 ≤ q.1 := by
  induction s generalizing p with
  | nil => simp
  | cons r s ih =>
    have h1 := List.isChain_cons_cons.1 h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact le_rfl
    · exact h1.1.1.le.trans (ih h1.2 q hq)

theorem tail_le {s : List Knot} {p : Knot} (h : IsTail X p s) : ∀ q ∈ p :: s, q.1 ≤ 1 := by
  induction s generalizing p with
  | nil => intro q hq; simp at hq; subst hq; exact h.le.1
  | cons r s ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h.le.1
    · exact ih h.tail q hq

theorem partition_hist (h : IsPartition X s) : IsHist (Icc 0 1) X s := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
  exact ⟨h.chain, ⟨_, h.first, rfl⟩, ⟨_, h.last, rfl⟩,
    fun p hp => ⟨steps_ge h.chain p hp, tail_le ⟨h.chain, h.last, h.count⟩ p hp⟩, h.count⟩

theorem hist_partition (h : IsHist (Icc 0 1) X s) :
    ∃ t, IsPartition X t ∧ loss f n t = loss f n s ∧ contents t = contents s := by
  obtain ⟨t, h1, h2, h3, h4, h5, -⟩ := h.pad (f := f) (a := 0) (b := 1) (by simp) (by simp)
    fun x hx => hx
  exact ⟨t, ⟨h1.chain, h2, h3, h1.count⟩, h4, h5⟩

/-! ## Limits of histograms with given contents -/

/-- Pairs `(t, v)` such that the rest of the unit interval, from the knot `(t, i)` on, can be
divided with the contents `c` and a loss of at most `v`. -/
def reachWith (f : ℝ → ℝ) (X : Fin n → ℝ) (c : List ℕ) (i : ℕ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ ∃ s, IsTail X (x.1, i) s ∧ contents ((x.1, i) :: s) = c ∧
    loss f n ((x.1, i) :: s) ≤ x.2}

theorem tail_sum {p : Knot} (h : IsTail X p s) : (contents (p :: s)).sum + p.2 = n := by
  rw [contents_sum s p h.chain]
  have := h.last
  rw [List.getLast?_eq_some_getLast (by simp), Option.some_inj] at this
  rw [this]

theorem reachWith_sum {c : List ℕ} {i : ℕ} {x : ℝ × ℝ} (h : x ∈ reachWith f X c i) :
    c.sum + i = n := by
  obtain ⟨-, s, hs, rfl, -⟩ := h
  exact tail_sum hs

/-- Split off the first occupied bin. -/
theorem mem_reachWith {k : ℕ} {c : List ℕ} (hk : 0 < k) {i : ℕ} {t v : ℝ} :
    (t, v) ∈ reachWith f X (k :: c) i ↔
    0 ≤ t ∧ (below X t ≤ i ∧ i ≤ upto X t) ∧ ∃ a b : ℝ, t ≤ a ∧ a < b ∧
      b ≤ 1 ∧ (below X a ≤ i ∧ i ≤ upto X a) ∧
      (b, v - binLoss f n (a, i) (b, i + k)) ∈ reachWith f X c (i + k) := by
  constructor
  · rintro ⟨h0, s, hs, hc, hl⟩
    simp only at h0 hs hc hl
    refine ⟨h0, hs.count (t, i) (by simp), ?_⟩
    induction s generalizing t with
    | nil => simp [contents] at hc
    | cons q s ih =>
      obtain ⟨b, j⟩ := q
      have hh := (List.isChain_cons_cons.1 hs.chain).1
      simp only at hh
      rcases hh.2.eq_or_lt with rfl | hlt
      · obtain ⟨a, b', h1, h2⟩ := ih (h0.trans hh.1.le) hs.tail
          (by simpa [contents] using hc)
          (by rw [loss, FreeCuts.binLoss_empty (by rfl)] at hl; simpa using hl)
        exact ⟨a, b', hh.1.le.trans h1, h2⟩
      · rw [contents, ite_eq_left hlt, List.cons.injEq] at hc
        simp only at hc
        obtain rfl : j = i + k := by omega
        refine ⟨t, b, le_rfl, hh.1, hs.tail.le.1, hs.count (t, i) (by simp),
          h0.trans hh.1.le, s, hs.tail, hc.2, ?_⟩
        rw [loss] at hl; simp only; linarith
  · rintro ⟨h0, h1, a, b, h2, h3, h4, h5, h6, s, hs, hc, hl⟩
    simp only at hs hc hl
    have ha : IsTail X (a, i) ((b, i + k) :: s) := hs.cons h3 (Nat.le_add_right _ _) h5
    have hc' : contents ((a, i) :: (b, i + k) :: s) = k :: c := by
      rw [contents, hc]; simp [hk]
    have hl' : loss f n ((a, i) :: (b, i + k) :: s) ≤ v := by rw [loss]; linarith
    refine ⟨h0, ?_⟩
    rcases h2.eq_or_lt with rfl | hlt
    · exact ⟨_, ha, hc', hl'⟩
    · refine ⟨_, ha.cons hlt le_rfl h1, ?_, ?_⟩
      · rw [contents, hc']; simp
      · rw [loss, FreeCuts.binLoss_empty (by rfl)]; simpa using hl'

theorem tendsto_bin_seq (hf : Integrable f) {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (h : a < b) (i j : ℕ) :
    Tendsto (fun m => binLoss f n (u m, i) (v m, j)) atTop (𝓝 (binLoss f n (a, i) (b, j))) := by
  have h1 := tendsto_bin (n := n) (p := (a, i)) (q := (b, j)) hf h
  have h2 := h1.comp (hu.prodMk_nhds hv)
  exact h2

/-- **Compactness.** An occupied bin cannot become short, since its loss would tend to infinity. -/
theorem closed_reachWith (hf : FreeCuts.IsDensity f) (hn : 0 < n)
    (hX : below X 1 ≤ n ∧ n ≤ upto X 1) (c : List ℕ) (i : ℕ) :
    IsClosed (reachWith f X c i) := by
  obtain ⟨C, hC⟩ := FreeCuts.loss_lower (X := X) hf hn
  obtain ⟨δ, _, hδ, _, hb⟩ := FreeCuts.binLoss_lower hf hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction c generalizing i with
  | nil =>
    by_cases hi : i = n
    · subst hi
      have e : reachWith f X [] i = FreeCuts.reach f X i := by
        ext x
        refine ⟨fun ⟨h0, s, hs, _, hl⟩ => ⟨h0, s, hs, hl⟩, fun ⟨h0, s, hs, hl⟩ =>
          ⟨h0, s, hs, ?_, hl⟩⟩
        have h1 := tail_sum hs
        have h2 := List.length_le_sum_of_one_le _ (contents_pos ((x.1, i) :: s))
        exact List.length_eq_zero_iff.1 (by simp only at h1; omega)
      rw [e]
      exact FreeCuts.closed_reach hf hn hX i le_rfl
    · convert isClosed_empty
      refine eq_empty_of_forall_notMem fun x hx => hi ?_
      simpa using reachWith_sum hx
  | cons k c ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · convert isClosed_empty
    refine eq_empty_of_forall_notMem fun x ⟨_, s, _, hc, _⟩ => ?_
    exact (contents_pos _ 0 (by rw [hc]; simp)).false
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  have hik : i + k ≤ n := by have := reachWith_sum (hx 0); simp only [List.sum_cons] at this; omega
  have hx' := fun m => (mem_reachWith (f := f) (X := X) hk (t := (x m).1) (v := (x m).2)).1 (hx m)
  choose h0 hcount a b hta hab hb1 hac hr using hx'
  have ha0 : ∀ m, 0 ≤ a m := fun m => (h0 m).trans (hta m)
  obtain ⟨⟨a₀, b₀⟩, hz, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).tendsto_subseq
      (x := fun m => (a m, b m))
      fun m => ⟨⟨ha0 m, (hab m).le.trans (hb1 m)⟩, ⟨(ha0 m).trans (hab m).le, hb1 m⟩⟩
  have la : Tendsto (fun m => a (φ m)) atTop (𝓝 a₀) := (continuous_fst.tendsto _).comp hlim
  have lb : Tendsto (fun m => b (φ m)) atTop (𝓝 b₀) := (continuous_snd.tendsto _).comp hlim
  have hyφ := hy.comp hφ.tendsto_atTop
  have lt : Tendsto (fun m => (x (φ m)).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp hyφ
  have lv : Tendsto (fun m => (x (φ m)).2) atTop (𝓝 y.2) := (continuous_snd.tendsto y).comp hyφ
  -- the first occupied bin does not shrink
  let W := max 1 (y.2 + 1 + C)
  have hW : 0 < W := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hgap : ∀ᶠ m in atTop, min δ (1 / (2 * (n : ℝ) ^ 2 * W)) ≤ b (φ m) - a (φ m) := by
    filter_upwards [lv.eventually (gt_mem_nhds (lt_add_one y.2))] with m hv
    by_contra hc
    rw [not_le, lt_min_iff] at hc
    have h1 := (hb (a (φ m), i) (b (φ m), i + k) (ha0 _) (hab _) (hb1 _)
      (Nat.lt_add_of_pos_right hk) hik).2 hc.1
    obtain ⟨hb0, s, hs, _, hl⟩ := hr (φ m)
    have h2 := (hC s _ hb0 hs).trans hl
    simp only at h1 h2
    have hp : 0 < b (φ m) - a (φ m) := sub_pos.2 (hab _)
    have h3 : 1 / (2 * (n : ℝ) ^ 2 * (b (φ m) - a (φ m))) ≤ W :=
      h1.trans ((by linarith : _ ≤ y.2 + 1 + C).trans (le_max_right _ _))
    have h4 := hc.2
    rw [div_le_iff₀ (by positivity)] at h3
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith
  have hgap₀ : a₀ < b₀ := by
    have h1 := ge_of_tendsto (lb.sub la) hgap
    have h2 : 0 < min δ (1 / (2 * (n : ℝ) ^ 2 * W)) := lt_min hδ (by positivity)
    linarith
  have hcl : Tendsto (fun m => binLoss f n (a (φ m), i) (b (φ m), i + k)) atTop
      (𝓝 (binLoss f n (a₀, i) (b₀, i + k))) := tendsto_bin_seq hf.integrable la lb hgap₀ i (i + k)
  have cl (t : ℕ → ℝ) (t₀ : ℝ) (ht : Tendsto t atTop (𝓝 t₀))
      (h : ∀ m, below X (t m) ≤ i ∧ i ≤ upto X (t m)) : below X t₀ ≤ i ∧ i ≤ upto X t₀ :=
    ⟨(FreeCuts.closed_below X i).mem_of_tendsto ht (.of_forall fun m => (h m).1),
      (FreeCuts.closed_upto X i).mem_of_tendsto ht (.of_forall fun m => (h m).2)⟩
  exact (mem_reachWith hk).2 ⟨ge_of_tendsto lt (.of_forall fun m => h0 _),
    cl _ _ lt fun m => hcount _, a₀, b₀, le_of_tendsto_of_tendsto' lt la fun m => hta _,
    hgap₀, le_of_tendsto lb (.of_forall fun m => hb1 _), cl _ _ la fun m => hac _,
    (ih (i + k)).mem_of_tendsto (lb.prodMk_nhds (lv.sub hcl)) (.of_forall fun m => hr (φ m))⟩

/-! ## The best contents -/

theorem optimal_best (h : IsOptimal f X s) : contents s ∈ best f (Icc 0 1) X := by
  refine fun ε hε => ⟨s, ⟨partition_hist h.1, fun s' h' => ?_⟩, rfl⟩
  obtain ⟨t, h1, h2, -⟩ := hist_partition (f := f) h'
  linarith [h.2 t h1]

/-- **On [0,1] the best contents are those of the optimal histograms.** -/
theorem best_unit (hf : FreeCuts.IsDensity f) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
    best f (Icc 0 1) X = contents '' {s | IsOptimal f X s} := by
  refine Subset.antisymm (fun c hc => ?_) (by rintro _ ⟨s, hs, rfl⟩; exact optimal_best hs)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨s, hs, h⟩ := hc 1 one_pos
    obtain ⟨t, h1, -, h3⟩ := hist_partition (f := f) hs.1
    exact ⟨t, ⟨h1, fun _ _ => by simp [loss_zero]⟩, h3.trans h⟩
  obtain ⟨s₀, hs₀⟩ := FreeCuts.exists_optimal hf hn hX
  have b1 : below X 1 ≤ n ∧ n ≤ upto X 1 := by
    have := partition_hist hs₀.1
    exact hs₀.1.count (1, n) (List.mem_of_getLast? hs₀.1.last)
  have h1 : ((0 : ℝ), loss f n s₀) ∈ reachWith f X c 0 := by
    have hl : Tendsto (fun m : ℕ => ((0 : ℝ), loss f n s₀ + 1 / ((m : ℝ) + 1))) atTop
        (𝓝 (0, loss f n s₀)) :=
      tendsto_const_nhds.prodMk_nhds (by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    refine (closed_reachWith hf hn b1 c 0).mem_of_tendsto hl (.of_forall fun m => ?_)
    obtain ⟨s, hs, h⟩ := hc (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨t, h1, h2, h3⟩ := hist_partition (f := f) hs.1
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1.first
    exact ⟨le_rfl, t, ⟨h1.chain, h1.last, h1.count⟩, h3.trans h,
      h2.trans_le (hs.2 _ (partition_hist hs₀.1))⟩
  obtain ⟨-, s, hs, h, hl⟩ := h1
  exact ⟨_, hs₀.of_le ⟨hs.chain, rfl, hs.last, hs.count⟩ hl, h⟩

theorem lengths_unit (hf : FreeCuts.IsDensity f) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
    List.length '' best f (Icc 0 1) X = {m | ∃ s, IsOptimal f X s ∧ FreeCuts.bins s = m} := by
  rw [best_unit hf hX, image_image]
  simp only [contents_length]
  rfl

/-- **The least count on [0,1]** is that of `FreeCuts`. -/
theorem least_unit (hf : FreeCuts.IsDensity f) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
    least f (Icc 0 1) X = FreeCuts.mMin f X := by
  rw [least, lengths_unit hf hX, FreeCuts.mMin]

/-- **The greatest count on [0,1]** is that of `FreeCuts`. -/
theorem greatest_unit (hf : FreeCuts.IsDensity f) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
    greatest f (Icc 0 1) X = FreeCuts.mMax f X := by
  rw [greatest, lengths_unit hf hX, FreeCuts.mMax]

/-- Both hold for almost every sample. -/
theorem ae_unit (hf : FreeCuts.IsDensity f) (n : ℕ) : ∀ᵐ X ∂samples f n,
    least f (Icc 0 1) X = FreeCuts.mMin f X ∧ greatest f (Icc 0 1) X = FreeCuts.mMax f X := by
  filter_upwards [ae_mem (unit_density hf) (unit_domain hf) n] with X hX
  exact ⟨least_unit hf hX, greatest_unit hf hX⟩

end TameBins
