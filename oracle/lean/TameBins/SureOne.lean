module

public import TameBins.SureSparse
public import TameBins.SureFinal
import Mathlib.Tactic

/-!
# The formula and the sparse law, almost surely, for index 1

`far_regions`: the far regions of `ends_goal`, with a price for all other places. `one_sure`: the
number of bins and the shares off rare events. `one_holds`: the formula, off rare
events. `sure_contents`, `sure_ae`, `tame_sure_ae`: the contents law and the formula for all indices in
`[1, 3/2)`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Profile TameBins.Sparse TameBins.Sparse.Ends TameBins.Sparse.Step TameBins.Total
open OracleCount.SharpCount

variable {ρ : ℕ → ℝ → ℝ} {f ψ : ℝ → ℝ} {D : Set ℝ} {e : End} {a δ : ℝ} {q : ℕ → ℝ}

/-! ### The far regions -/

/-- The shells of an end of index one. -/
theorem slow_sum (h : Slow ψ a) {n : ℕ} {v : ℝ} (hv : a ≤ v) (h1 : n * ψ v = δ) (hδ : 0 < δ) :
    ∑ k ∈ Finset.range (shells a v), (n * ψ (a + k * Real.log 2)) ^ (3 / 4 : ℝ) ≤
      32 * δ ^ (3 / 4 : ℝ) * v := by
  have hv0 : 0 < v := one_pos.trans_le (h.one_le.trans hv)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := sum_shells (κ := 3 / 4) (q := 5 / 4) (B := δ * v ^ (5 / 4 : ℝ)) (V := v)
    (φ := fun u => n * ψ u) (by norm_num) h.one_le hv (by norm_num) (by norm_num) (by positivity)
    fun u hu => by
      have hu0 : 0 < u := one_pos.trans_le (h.one_le.trans hu.1)
      refine ⟨mul_nonneg hn (h.pos u hu.1).le, ?_⟩
      have h3 : u ^ (5 / 4 : ℝ) * ψ u ≤ v ^ (5 / 4 : ℝ) * ψ v := h.mono hu.1 hv hu.2
      rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← h1]
      calc _ = n * (u ^ (5 / 4 : ℝ) * ψ u) := by ring
        _ ≤ n * (v ^ (5 / 4 : ℝ) * ψ v) := by gcongr
        _ = _ := by ring
  refine h2.trans_eq ?_
  rw [Real.mul_rpow hδ.le (by positivity), ← Real.rpow_mul hv0.le]
  have h3 : v ^ (5 / 4 * (3 / 4) : ℝ) * v ^ (1 - 3 / 4 * (5 / 4) : ℝ) = v := by
    rw [← Real.rpow_add hv0]; norm_num
  calc _ = 2 / (1 - 3 / 4 * (5 / 4)) * δ ^ (3 / 4 : ℝ) *
        (v ^ (5 / 4 * (3 / 4) : ℝ) * v ^ (1 - 3 / 4 * (5 / 4) : ℝ)) := by ring
    _ = _ := by rw [h3]; norm_num

/-- `S n` has the price `o(Y n)`. -/
def FewV (D : Set ℝ) (f : ℝ → ℝ) (Y : ℕ → ℝ) (S : ℕ → Set ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, Price D f n (S n) univ (η * Y n) M

theorem FewV.union (hf : Density f) {Y : ℕ → ℝ} {S S' : ℕ → Set ℝ} (h : FewV D f Y S)
    (h' : FewV D f Y S') : FewV D f Y fun n => S n ∪ S' n := by
  obtain ⟨M, h1, h2⟩ := h
  obtain ⟨M', h1', h2'⟩ := h'
  refine ⟨M + M', by positivity, fun η hη => ?_⟩
  filter_upwards [h2 _ (half_pos hη), h2' _ (half_pos hη)] with n h h'
  exact (h.union hf h').weaken hf subset_rfl (by positivity) le_rfl (by linarith)

theorem FewV.biUnion {ι : Type*} (hf : Density f) (s : Finset ι) {Y : ℕ → ℝ} {S : ι → ℕ → Set ℝ}
    (h0 : FewV D f Y fun _ => ∅) (h : ∀ i ∈ s, FewV D f Y (S i)) :
    FewV D f Y fun n => ⋃ i ∈ s, S i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    simp only [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union hf
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem fewV_pow (hf : Density f) {Y : ℕ → ℝ} (hY : Big Y) {S : Set ℝ} {K M s : ℝ} (hs : s < 1)
    (hM : 0 ≤ M) (h : ∀ᶠ n : ℕ in atTop, Price D f n S univ (K * (n : ℝ) ^ s) M) :
    FewV D f Y fun _ => S := by
  refine ⟨M, hM, fun η hη => ?_⟩
  filter_upwards [h, (hY.pow_div hs K).eventually_le_const hη, hY 0 one_pos] with n h1 h2 h3
  rw [Real.rpow_zero] at h3
  exact h1.weaken hf subset_rfl hM le_rfl ((div_le_iff₀ (one_pos.trans_le h3)).1 h2)

/-- **The far regions**, with a small price for all other places. -/
theorem far_regions (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (hind : index f = 1) :
    ∃ (N : ℕ) (s z : Fin N → ℝ), 0 < N ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ (r₀ : Fin N → ℕ → ℝ) (r₁ : Fin N → ℕ → EReal) (Y : Fin N → ℕ → ℝ),
        (∀ i, ∀ᶠ n in atTop, Frame (fun x => f (s i * x)) {x | s i * x ∈ D} n δ (z i) (r₀ i n)
          (r₁ i n) (Y i n)) ∧
        (∀ᶠ n in atTop, Pairwise fun i j =>
          Disjoint (side (s i) (r₀ i n) (r₁ i n)) (side (s j) (r₀ j n) (r₁ j n))) ∧
        (∀ i, Tendsto (fun n => Y i n / n) atTop (𝓝 0)) ∧
        (∀ i, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y i n) ∧
        FewV D f (fun n => ∑ i, Y i n) fun n => (⋃ i, side (s i) (r₀ i n) (r₁ i n))ᶜ := by
  have hd := hf.density
  have := isProb hd
  obtain ⟨H, E, a, Q, R, hH, hE, hdis, hQ, hmild, hR, hcov⟩ := Ends.exists_cover hf hl hD
  obtain ⟨C, hC0, hC, -⟩ := id hmild
  have hne : H.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    refine index_ne_one hf E hE hQ hC hR (fun x => ?_) hind
    simpa [h0] using hcov x
  let g : Fin H.card ≃ H := H.equivFin.symm
  have hg : ∀ i, Arm f (g i).1 a ∧ Slow ((g i).1.psi f) a := fun i => hH _ (g i).2
  refine ⟨H.card, fun i => (g i).1.σ, fun i => (g i).1.σ * (g i).1.z, hne.card_pos,
    fun i => (g i).1.dir, fun δ hδ hδ2 => ?_⟩
  choose v hv using fun i => (hg i).2.exists_level hδ
  set Y : Fin H.card → ℕ → ℝ := fun i => beyond ((g i).1.psi f) (v i) with hY
  have hv' : ∀ᶠ n : ℕ in atTop, ∀ i, a ≤ v i n ∧ n * (g i).1.psi f (v i n) = δ :=
    eventually_all.2 hv
  have hY0 : ∀ i n, 0 ≤ Y i n := fun i n => mul_nonneg (Nat.cast_nonneg n)
    (setIntegral_nonneg measurableSet_Ioi fun u _ => psi_nonneg hd _ u)
  have hYle : ∀ i n, Y i n ≤ ∑ i, Y i n := fun i n =>
    Finset.single_le_sum (f := fun i => Y i n) (fun i _ => hY0 i n) (Finset.mem_univ i)
  have hBig : Big fun n => ∑ i, Y i n := fun β hβ => by
    let i₀ : Fin H.card := ⟨0, hne.card_pos⟩
    filter_upwards [(hg i₀).2.beyond_pow (hv i₀) hδ hβ] with n hn using hn.trans (hYle i₀ n)
  set A : ℕ → Set ℝ := fun n => ⋃ i, side (g i).1.σ (left (g i).1 (v i n)) (right (g i).1 (v i n))
    with hA
  have hAeq : ∀ n, A n = ⋃ i, (g i).1.arm (v i n) := fun n => iUnion_congr fun i => side_eq _ _
  have hκ : (2 / 3 : ℝ) < 3 / 4 := by norm_num
  have hthin : FewV D f (fun n => ∑ i, Y i n) fun n => (A n)ᶜ := by
    obtain ⟨K, M, -, hM, h1⟩ := cheap_rest hκ (by norm_num) hf hD hC0 hC hR
    have h1 := fewV_pow hd hBig (show (3 / 4 : ℝ) < 1 by norm_num) hM h1
    have h0 : FewV D f (fun n => ∑ i, Y i n) fun _ => ∅ := by
      obtain ⟨M, h2, h3⟩ := h1
      exact ⟨M, h2, fun η hη => (h3 η hη).mono fun n h => h.weaken hd (empty_subset _) h2 le_rfl
        le_rfl⟩
    have h2 := FewV.biUnion hd E (S := fun e _ => e.arm a) h0 fun e he => by
      obtain ⟨α, B, hα, hB, h2⟩ := (hE e he).2
      have ha1 := (hE e he).1.one_le
      have hm : 1 < min α (5 / 4) := lt_min hα (by norm_num)
      obtain ⟨K, h3⟩ := other_price (q := min α (5 / 4)) hκ (by norm_num) hd hD (hE e he).1 hB hm
        (by linarith [min_le_right α (5 / 4)]) fun u hu => (h2 u hu).trans (by
          have hu1 : 1 ≤ u := ha1.trans hu
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1
            (neg_le_neg (min_le_left _ _))) hB)
      exact fewV_pow hd hBig ((div_lt_one (by linarith)).2 hm) (by norm_num) h3
    obtain ⟨C₁, hC₁, h3⟩ := part_price hκ (by norm_num)
    have h3 := FewV.biUnion hd Finset.univ (S := fun i n => (g i).1.pt '' Ioc a (v i n)) h0
      fun i _ => ⟨3, by norm_num, fun η hη => by
        have hc : 0 < C₁ * (32 * δ ^ (3 / 4 : ℝ)) := by positivity
        filter_upwards [h3, hv i, (hg i).2.beyond_ge (hv i) hδ (div_pos hη hc)] with n h4 h5 h6
        refine (h4 D f _ a hd hD (hg i).1 (v i n)).weaken hd subset_rfl (by norm_num) le_rfl ?_
        calc _ ≤ C₁ * (32 * δ ^ (3 / 4 : ℝ) * v i n) := by
              gcongr; exact slow_sum (hg i).2 h5.1 h5.2 hδ
          _ ≤ C₁ * (32 * δ ^ (3 / 4 : ℝ) * (η / (C₁ * (32 * δ ^ (3 / 4 : ℝ))) * Y i n)) := by
              gcongr
          _ = η * Y i n := by field_simp
          _ ≤ _ := by gcongr; exact hYle i n⟩
    obtain ⟨M', hM', h4⟩ := (h1.union hd h2).union hd h3
    refine ⟨M', hM', fun η hη => (h4 η hη).mono fun n h5 => h5.weaken hd (fun x hx => ?_) hM' le_rfl
      le_rfl⟩
    rcases hcov x with h4 | ⟨e, he, u, hu, rfl⟩ | ⟨e, he, h4⟩
    · exact .inl (.inl h4)
    · refine .inr (mem_iUnion₂.2 ⟨g.symm ⟨e, he⟩, Finset.mem_univ _, ?_⟩)
      have h5 : (g (g.symm ⟨e, he⟩)).1 = e := by simp
      rw [h5]
      refine mem_image_of_mem _ ⟨hu, not_lt.1 fun h6 => hx ?_⟩
      rw [hAeq]
      refine mem_iUnion.2 ⟨g.symm ⟨e, he⟩, ?_⟩
      rw [h5]
      exact mem_image_of_mem _ h6
    · exact .inl (.inr (mem_iUnion₂.2 ⟨e, he, h4⟩))
  refine ⟨fun i n => left (g i).1 (v i n), fun i n => right (g i).1 (v i n), Y, fun i => ?_, ?_,
    fun i => (hg i).2.beyond_div (hv i), fun i => (hg i).2.beyond_pow (hv i) hδ (by norm_num), hthin⟩
  · filter_upwards [hv i, eventually_ge_atTop 1] with n hn h1
    exact Ends.frame hd hD (hg i).1 hn.1 hn.2.le h1
  · filter_upwards [hv'] with n hn i j hij
    simp only [side_eq]
    exact (hdis _ (g i).2 _ (g j).2 fun h => hij (g.injective (Subtype.ext h))).mono
      ((g i).1.arm_mono (hn i).1) ((g j).1.arm_mono (hn j).1)

/-! ### The law -/

/-- **The number and the contents of the bins, for index 1**, off rare events. -/
theorem one_sure (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (hi : index f = 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) : ∃ T : ℕ → ℝ, (∀ᶠ n in atTop, 0 < T n) ∧ Surely f D fun n c =>
      |(c.length : ℝ) / T n - √(Real.exp 1) / 2| ≤ ε₀ ∧
        ∑' k, |share c (k + 1) - sparse (k + 1)| ≤ ε₀ := by
  have hd := hf.density
  obtain ⟨N, s, z, hN, hs, hE⟩ := far_regions hf hl hD hi
  obtain ⟨ε, hε, hε0, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ 12 * ε ≤ ε₀ ∧ ε ≤ 1 / 10 :=
    ⟨min (ε₀ / 12) (1 / 10), by positivity, by linarith [min_le_left (ε₀ / 12) (1 / 10)],
      min_le_right _ _⟩
  obtain ⟨δ, hδ, hδ1, hA⟩ := sure_frame hε
  obtain ⟨r₀, r₁, Y, e1, e2, e3, e4, M, hM, e5⟩ := hE δ hδ hδ1
  have hA := fun i => hA _ _ (z i) (r₀ i) (r₁ i) (Y i) (e1 i) (e3 i) (e4 i)
  let i₀ : Fin N := ⟨0, hN⟩
  have hYi : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ ∑ i, Y i n := by
    filter_upwards [eventually_all.2 e4] with n hn
    exact (hn i₀).trans (Finset.single_le_sum (f := fun i => Y i n)
      (fun i _ => (Real.rpow_nonneg n.cast_nonneg _).trans (hn i)) (Finset.mem_univ _))
  have hY : Tendsto (fun n => ∑ i, Y i n) atTop atTop := TameBins.Sparse.Prob.tendsto_length hYi
  refine ⟨fun n => ∑ i, Y i n, hY.eventually_gt_atTop 0, ?_⟩
  -- the regions in the original coordinates
  have hR : ∀ i, AllBut f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ P,
      NearD {x | s i * x ∈ D} (fun x => f (s i * x)) (fun j => s i * X j) τ P →
        ∑' k, |(lastIn (r₀ i n) (r₁ i n) (fun j => s i * X j) P (k + 1) : ℝ) -
          √(Real.exp 1) / 2 * sparse (k + 1) * Y i n| ≤ ε * Y i n := fun i =>
    AllBut.of_bound (hA i) (.of_forall fun n => le_of_eq
      (congrArg ENNReal.toReal (samples_side hd (hs i) n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
        NearD {x | s i * x ∈ D} (fun x => f (s i * x)) X τ P →
          ∑' k, |(lastIn (r₀ i n) (r₁ i n) X P (k + 1) : ℝ) -
            √(Real.exp 1) / 2 * sparse (k + 1) * Y i n| ≤ ε * Y i n})))
  have hW := Price.allBut hd hM (e5 (ε / 8) (by positivity))
  refine ((AllBut.forall hd hR).and hd hW).transfer hd ?_
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (16 / 25 : ℝ) ≤ ε / 2 * ∑ i, Y i n := by
    have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (13 / 50 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hYi, hT.eventually_ge_atTop (2 / ε), eventually_gt_atTop 0] with n g1 g2 g3
    have hn : (0 : ℝ) < n := by exact_mod_cast g3
    rw [show (9 / 10 : ℝ) = 13 / 50 + 16 / 25 by norm_num, Real.rpow_add hn] at g1
    rw [div_le_iff₀ hε] at g2
    have g4 : 0 < (n : ℝ) ^ (16 / 25 : ℝ) := by positivity
    have g5 := mul_le_mul_of_nonneg_left g1 (half_pos hε).le
    nlinarith [mul_le_mul_of_nonneg_right g2 g4.le]
  filter_upwards [eventually_gt_atTop 0, e2, hY.eventually_gt_atTop 0,
    hY.eventually_ge_atTop ((N : ℝ) * N / ε), hsmall] with n hn e2 hY0 hYN hsmall
  filter_upwards [Finite.ae_links hd hD n, ae_not_first hd hD n, Finite.ae_not_last hd D n,
    ae_mem hd hD n] with X h1 h2 h3 h4 ⟨k1, k2⟩
  refine ⟨h1.1, fun c hc => good hn hs e2 hY0 hε hε1 hε0
    (F := ∑ i, Y i n) (by rw [div_self hY0.ne', sub_self, abs_zero]; exact hε.le) ?_ (fun i => ?_)
    (AtMost.mono k2 subset_rfl (by linarith)) (h1.2 c hc)⟩
  · rwa [div_le_iff₀' hε] at hYN
  · exact region_tol hd.integrable hD.interval h2 (fun j => h3 j (h4 j)) (hs i)
      (Q := fun u => ∑' k, |(u (k + 1) : ℝ) - √(Real.exp 1) / 2 * sparse (k + 1) * Y i n| ≤
        ε * Y i n) (k1 i)

/-- **One formula, almost surely, for index 1.** -/
theorem one_holds (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) (hi : index f = 1) : SureHolds ρ f D :=
  sure_holds_of hf.density (by positivity : 0 < √(Real.exp 1) / 2) (fun k => Greedy.sparse_nonneg _)
    Greedy.hasSum_sparse (fun _ hε => one_sure hf hl hD hi hε) (total_law ρ hρ f D hf hl hD hs)

/-! ### All indices below 3/2 -/

/-- **One formula off rare events, for index in `[1, 3/2)`.** -/
theorem sure_total (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) (hi : index f < 3 / 2) : SureHolds ρ f D := by
  rcases (show 1 ≤ index f from le_self_add).eq_or_lt with h | h
  · exact one_holds hρ hf hl hD hs h.symm
  · exact sure_holds hρ hf hl hD h hi

/-- **The contents law with a finite sum of the failure probabilities, for index in `[1, 3/2)`.** -/
theorem sure_contents : SureContentsOn (Ico 1 (3 / 2)) := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := contents_law
  obtain ⟨π', h1', h2', h3', h4', h5'⟩ := sure_low
  refine ⟨π, h1, h2, h3, h4, fun f D hf hl hD hs hi ε hε => ?_⟩
  have hπ := (h1 (index f) hi.1).2.summable
  rcases hi.1.eq_or_lt with h | h
  · refine surely_center hf.density Greedy.hasSum_sparse.summable hπ (fun ε hε => ?_)
      (h5 f D hf hl hD hs) hε
    obtain ⟨T, -, h6⟩ := one_sure hf hl hD h.symm hε
    exact h6.mono hf.density (.of_forall fun n X hX => ⟨hX.1, fun c hc => (hX.2 c hc).2⟩)
  · exact surely_center hf.density (h1' (index f) hi.1).2.summable hπ
      (fun ε hε => h5' f D hf hl hD hs ⟨h, hi.2⟩ ε hε) (h5 f D hf hl hD hs) hε

/-- **Along almost every sequence** the numbers of bins of all best histograms follow the formula. -/
theorem sure_ae (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) (hi : index f < 3 / 2) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  (sure_total hρ hf hl hD hs hi).ae hf.density

/-- **The same for tame densities.** -/
theorem tame_sure_ae.{u, v} (hρ : IsProfile ρ) (L : FirstOrder.Language.{u, v}) [L.Structure ℝ]
    (hL : OMinimal L) (he : DefinableFun L Real.exp) (hd : DefinableFun L f) (hf : Density f)
    (hD : IsDomain f D) (hs : ∃ x, deriv f x ≠ 0) (hi : index f < 3 / 2) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  sure_ae hρ (tame_shape L hL f hd hf) (tame_logShape L hL he f hd hf) hD hs hi

end TameBins.Sure
