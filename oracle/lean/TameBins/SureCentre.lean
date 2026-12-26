module

public import TameBins.SureBlocksMain
public import TameBins.SureWindow
public import TameBins.TotalAssembly
import Mathlib.Tactic

/-!
# Sums over the bins of the best histograms

If `∫ (f |f'|)^(1/3)` is finite, then for each bounded weight `g` there are numbers `c n` such that off
a rare event the sum of `g` over the bins is at most `c n`, for all best histograms, and nearly `c n`
for one of them, up to `θ n ^ (2/3)`: `central_all`. So a limit in probability of the sum divided by
`n ^ (2/3)` is a limit off rare events: `surely_tot`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {g : ℕ → ℝ}

theorem summable_cube (C : ℝ) : Summable fun n : ℕ => C / (n : ℝ) ^ 3 := by
  simp only [div_eq_mul_one_div C]
  exact (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left C

/-- **A flat interval meets few bins.** -/
theorem flat_few (hf : Shape f) (hD : IsDomain f D) {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (h : ∀ x ∈ Ioo a b, f x = c) {θ : ℝ} (hθ : 0 < θ) :
    AllBut f fun n X => AtMost D f (Ioo a b) (θ * scal n) X := by
  have hd := hf.density
  obtain ⟨C₁, hC₁, h1⟩ := mono_price hf
  obtain ⟨C₂, hC₂, h2⟩ := sharp_tail
  -- the length of the ends
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < (b - a) / 4 ∧
      C₁ * (2 * δ * c) ^ (2 / 3 : ℝ) < θ / 32 := by
    have t : Tendsto (fun δ : ℝ => C₁ * (2 * δ * c) ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun δ : ℝ => C₁ * (2 * δ * c) ^ (2 / 3 : ℝ)) 0 :=
        ((by fun_prop : ContinuousAt (fun δ : ℝ => 2 * δ * c) 0).rpow_const
          (.inr (by norm_num))).const_mul C₁
      have h3 := this.tendsto
      simp only [mul_zero, zero_mul] at h3
      rw [Real.zero_rpow (by norm_num), mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h3 := (t.eventually_lt_const (show 0 < θ / 32 by positivity)).and
      (Ioo_mem_nhdsGT (show 0 < (b - a) / 4 by linarith))
    obtain ⟨δ, h4, h5⟩ := h3.exists
    exact ⟨δ, h5.1, h5.2, h4⟩
  have hsm {s : Set ℝ} (hs : s ⊆ Ioo a b) : ContDiffOn ℝ 1 f s :=
    contDiffOn_const.congr fun x hx => h x (hs hx)
  have piece {u v : ℝ} (hs : Ioo u v ⊆ Ioo a b) : MonoPiece f u v :=
    ⟨fun x hx => by rw [h x (hs hx)]; exact hc, hsm hs,
      .inl fun x hx y hy _ => by rw [h x (hs hx), h y (hs hy)]⟩
  have ends {u v : ℝ} (hs : Ioo u v ⊆ Ioo a b) (huv : v - u = 2 * δ) :
      AllBut f fun n X => AtMost D f (Ioo u v) (θ / 4 * scal n) X := by
    have h3 : ∀ᶠ n : ℕ in atTop, Price D f n (Ioo u v) (Ioo u v)
        (C₁ * (n * ((v - u) * c)) ^ (2 / 3 : ℝ)) 3 := h1.mono fun n h1 =>
      h1 D hD u v c (by linarith) (piece hs) fun x hx => (h x (hs hx)).le
    refine (Price.allBut hd (by norm_num) h3).mono hd ?_
    filter_upwards [scal_small 0 (show 0 < θ / 8 by positivity), eventually_gt_atTop 0] with n h4 hn X hX
    refine hX.mono subset_rfl ?_
    rw [huv, Real.mul_rpow (Nat.cast_nonneg n) (by positivity)]
    change 4 * (C₁ * (scal n * _)) + _ ≤ _
    have := mul_le_mul_of_nonneg_right hδ2.le (scal_pos hn).le
    linarith
  -- the middle
  set u := a + δ with hu
  set w := b - a - 2 * δ with hw
  have hw0 : 0 < w := by linarith
  have hsub : Icc u (u + w) ⊆ Ioo a b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hG : Good f u w := ⟨hw0, ⟨a, b, by linarith, by linarith, hsm subset_rfl, fun x hx => by
    rw [h x hx]; exact hc⟩, ⟨.inl fun x hx y hy _ => by rw [h x (hsub hx), h y (hsub hy)],
    fun x hx y hy => by rw [h x (hsub hx), h y (hsub hy)]; linarith⟩⟩
  have hB : Bent f (Icc u (u + w)) :=
    .inl ((convexOn_const c (convex_Icc _ _)).congr fun x hx => (h x (hsub hx)).symm)
  have hq0 : 0 < ∫ x in u..u + w, f x := (hG.win hd).hq
  set q := ∫ x in u..u + w, f x
  set θ₁ := min 1 (θ / (2 * C₂ * q ^ (2 / 3 : ℝ))) with hθ₁
  have hθ1 : 0 < θ₁ := by positivity
  have mid : AllBut f fun n X => AtMost D f (Ico u (u + w)) (θ / 2 * scal n) X := by
    refine AllBut.of_bound (summable_cube 3) ?_
    have ev : ∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ q * (n : ℝ) ^ (1 : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (rpow_dom (by norm_num) 1 hq0)
    filter_upwards [h2 f hd θ₁ hθ1 (min_le_left _ _), ev] with n h2 h3
    have := hd.prob_samples n
    have hs : size f n u w = n * q := rfl
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (h2 D hD u w hG hB ?_ ?_)
    · refine fun X (hX : ¬_) h4 => hX (h4.mono subset_rfl ?_)
      rw [hs, Real.mul_rpow (Nat.cast_nonneg n) hq0.le]
      change C₂ * θ₁ * (scal n * _) ≤ _
      have h5 : θ₁ ≤ θ / (2 * C₂ * q ^ (2 / 3 : ℝ)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h5
      have h6 : 0 ≤ scal n := Real.rpow_nonneg (Nat.cast_nonneg n) _
      nlinarith
    · have hc' := h u (hsub ⟨le_rfl, by linarith⟩)
      rw [h _ (hsub ⟨by linarith, le_rfl⟩), hc', sub_self, abs_zero]; positivity
    · rw [hs, cut]; rw [Real.rpow_one] at h3; linarith
  have e1 := ends (u := a) (v := a + 2 * δ) (Ioo_subset_Ioo_right (by linarith)) (by ring)
  have e2 := ends (u := b - 2 * δ) (v := b) (Ioo_subset_Ioo_left (by linarith)) (by ring)
  refine ((e1.and hd mid).and hd e2).mono hd (.of_forall fun n X ⟨⟨k1, k2⟩, k3⟩ =>
    ((k1.union k2).union k3).mono (fun x hx => ?_) (by linarith))
  rcases lt_or_ge x (a + 2 * δ) with h3 | h3
  · exact .inl (.inl ⟨hx.1, h3⟩)
  · rcases lt_or_ge (b - 2 * δ) x with h4 | h4
    · exact .inr ⟨h4, hx.2⟩
    · exact .inl (.inr ⟨by linarith, by linarith⟩)

/-! ## The centre -/

theorem hit_mono {R R' : ℕ → Prop} (h : ∀ r, R r → R' r) : ∀ o c, hit R o c ≤ hit R' o c
  | _, [] => le_rfl
  | o, m :: c => by
    have ih := hit_mono h (o + m) c
    simp only [hit]
    by_cases h1 : ∃ r, o ≤ r ∧ r < o + m ∧ R r
    · have h2 : ∃ r, o ≤ r ∧ r < o + m ∧ R' r := by
        obtain ⟨r, a1, a2, a3⟩ := h1; exact ⟨r, a1, a2, h r a3⟩
      rw [ite_eq_left h1, ite_eq_left h2]; omega
    · rw [ite_eq_right h1]; omega

theorem hits_of {S S' : Set ℝ} {X : Fin n → ℝ} (h : ∀ k, X k ∈ S → X k ∈ S') (c : List ℕ) :
    hits X S c ≤ hits X S' c :=
  hit_mono (fun _ ⟨i, h1, h2⟩ => ⟨i, h i h1, h2⟩) 0 c

/-- **All best histograms have nearly the same sums from above, and one is nearly attained**, for the
scale `T`. -/
def Centred (f : ℝ → ℝ) (D : Set ℝ) (g : ℕ → ℝ) (T : ℕ → ℝ) : Prop := ∀ θ : ℝ, 0 < θ →
  ∃ c : ℕ → ℝ, AllBut f fun n X => (∀ c' ∈ best f D X, tot g c' ≤ c n + θ * T n) ∧
    ((best f D X).Nonempty → ∃ c' ∈ best f D X, c n - θ * T n ≤ tot g c')

/-- **A finite integral.** -/
theorem central_all (hf : Shape f) (hD : IsDomain f D) (hi : Integrable (rate f))
    (hg : ∀ k, |g k| ≤ 1) : Centred f D g scal := by
  intro θ hθ
  classical
  have hd := hf.density
  obtain ⟨C, hC, hrest⟩ := rest_few hf
  obtain ⟨W, F, S, M, hE⟩ := exhaust_goal f hf hi (θ / (3 * C)) (by positivity)
  have hR := hrest D hD _ W F S M (by positivity) hE
  have hF : AllBut f fun n X => ∀ p ∈ F, AtMost D f (Ioo p.1 p.2) (θ / (3 * (F.card + 1)) * scal n) X :=
    AllBut.forall_finset hd F fun p hp => by
      obtain ⟨h1, c, h2, h3⟩ := hE.flat p hp
      exact flat_few hf hD h1 h2 h3 (by positivity)
  -- the blocks
  have hW (p : ℝ × ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, p ∈ W → ∃ m : ℕ, 0 < m ∧ ∃ φ s : ℕ → ℝ,
      (∀ j < m, Blk f n (1 / 24) (φ j) (s j) (p.1 + j * (p.2 / m)) (p.1 + j * (p.2 / m) + p.2 / m) ∧
        esize n (φ j) (8 * s j) (p.1 + j * (p.2 / m)) (p.1 + j * (p.2 / m) + p.2 / m) ≤
          (n : ℝ) ^ (-(1 / 24) : ℝ) * scal n) ∧
      ∑ j ∈ Finset.range m, esize n (φ j) (8 * s j) (p.1 + j * (p.2 / m))
        (p.1 + j * (p.2 / m) + p.2 / m) ≤ A * scal n := by
    by_cases hp : p ∈ W
    · obtain ⟨h1, ρ, h2, h3, h4⟩ := hE.window p hp
      obtain ⟨A, hA, h⟩ := window_blocks hd h1 h2 h3 h4
      exact ⟨A, hA, h.mono fun n hn _ => hn⟩
    · exact ⟨1, one_pos, .of_forall fun n h => absurd h hp⟩
  choose A hA hW using hW
  have hA' : 0 < ∑ p ∈ W, A p + 1 := by
    have := Finset.sum_nonneg fun p (_ : p ∈ W) => (hA p).le
    linarith
  have hBl := blocks (g := g) hd hD hg (show (0 : ℝ) < 1 / 24 by norm_num) hA'
    (show 0 < θ / 3 by positivity)
  have key : ∀ᶠ n : ℕ in atTop, ∃ c, (samples f n).real {X | ¬Central f D g
      (⋃ p ∈ W, Ico p.1 (p.1 + p.2)) c (θ / 3 * scal n) X} ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [hBl, (Finset.eventually_all W).2 fun p _ => hW p, eventually_gt_atTop 0]
      with n hBl hW hn
    have hW' (p : ℝ × ℝ) : ∃ m : ℕ, ∃ φ s : ℕ → ℝ, p ∈ W → 0 < m ∧
        (∀ j < m, Blk f n (1 / 24) (φ j) (s j) (p.1 + j * (p.2 / m))
          (p.1 + j * (p.2 / m) + p.2 / m) ∧
          esize n (φ j) (8 * s j) (p.1 + j * (p.2 / m)) (p.1 + j * (p.2 / m) + p.2 / m) ≤
            (n : ℝ) ^ (-(1 / 24) : ℝ) * scal n) ∧
        ∑ j ∈ Finset.range m, esize n (φ j) (8 * s j) (p.1 + j * (p.2 / m))
          (p.1 + j * (p.2 / m) + p.2 / m) ≤ A p * scal n := by
      by_cases hp : p ∈ W
      · obtain ⟨m, hm, φ, s, h⟩ := hW p hp hp
        exact ⟨m, φ, s, fun _ => ⟨hm, h⟩⟩
      · exact ⟨0, 0, 0, fun h => absurd h hp⟩
    choose m φ s h using hW'
    let a (i : Σ _ : ℝ × ℝ, ℕ) : ℝ := i.1.1 + i.2 * (i.1.2 / m i.1)
    let b (i : Σ _ : ℝ × ℝ, ℕ) : ℝ := i.1.1 + i.2 * (i.1.2 / m i.1) + i.1.2 / m i.1
    let I : Finset (Σ _ : ℝ × ℝ, ℕ) := W.sigma fun p => Finset.range (m p)
    have hI (i) (hi : i ∈ I) : i.1 ∈ W ∧ i.2 < m i.1 := by simpa [I] using hi
    have sub (i) (hi : i ∈ I) : Ico (a i) (b i) ⊆ Ico i.1.1 (i.1.1 + i.1.2) := by
      obtain ⟨h1, h2⟩ := hI i hi
      have hm' : (0 : ℝ) < m i.1 := by exact_mod_cast (h _ h1).1
      have hl : 0 < i.1.2 / m i.1 := div_pos (hE.window _ h1).1 hm'
      have h0 : (i.2 : ℝ) + 1 ≤ m i.1 := by exact_mod_cast h2
      have h3 := mul_le_mul_of_nonneg_right h0 hl.le
      rw [mul_div_cancel₀ _ hm'.ne'] at h3
      exact Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) (by simp only [b]; linarith)
    have hU : (⋃ i ∈ I, Ico (a i) (b i)) = ⋃ p ∈ W, Ico p.1 (p.1 + p.2) := by
      refine subset_antisymm (iUnion₂_subset fun i hi x hx => mem_iUnion₂.2 ⟨i.1, (hI i hi).1,
        sub i hi hx⟩) (iUnion₂_subset fun p hp x hx => ?_)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (blocks_cover (hE.window p hp).1 (h p hp).1 hx)
      exact mem_iUnion₂.2 ⟨⟨p, j⟩, by simp [I, hp], hj⟩
    rw [← hU]
    refine hBl _ I (fun i => φ i.1 i.2) (fun i => s i.1 i.2) a b (fun i hi j hj hij => ?_)
      (fun i hi => ((h _ (hI i hi).1).2.1 _ (hI i hi).2).1)
      (fun i hi => ((h _ (hI i hi).1).2.1 _ (hI i hi).2).2) ?_
    · by_cases hp : i.1 = j.1
      · obtain ⟨p, i⟩ := i
        obtain ⟨p', j⟩ := j
        obtain rfl : p = p' := hp
        have := blocks_disjoint (u := p.1) (w := p.2) (K := m p) (hE.window p (hI _ hi).1).1
          (i := ⟨i, (hI _ hi).2⟩) (j := ⟨j, (hI _ hj).2⟩) (by
            intro h1; exact hij (by rw [show i = j from congrArg Fin.val h1]))
        exact this
      · refine Disjoint.mono (sub i hi) (sub j hj) (disjoint_left.2 fun x hx hy => ?_)
        rcases (hE.disjoint _ (hI i hi).1 _ (hI j hj).1).resolve_left hp with h1 | h1
        · linarith [hx.2, hy.1]
        · linarith [hx.1, hy.2]
    · rw [Finset.sum_sigma]
      refine (Finset.sum_le_sum fun p hp => (h p hp).2.2).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (scal_pos hn).le
  have key' : ∃ c : ℕ → ℝ, AllBut f fun n X => Central f D g (⋃ p ∈ W, Ico p.1 (p.1 + p.2)) (c n)
      (θ / 3 * scal n) X := by
    refine ⟨fun n => if h : ∃ c, (samples f n).real {X | ¬Central f D g
      (⋃ p ∈ W, Ico p.1 (p.1 + p.2)) c (θ / 3 * scal n) X} ≤ 2 * (n : ℝ) ^ (-2 : ℝ) then h.choose else 0,
      AllBut.of_bound ((Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1)).mul_left 2) ?_⟩
    filter_upwards [key] with n hn
    rw [dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨c, hc⟩ := key'
  refine ⟨c, ((hR.and hd hF).and hd hc).transfer hd ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [ae_samples hd n hE.cover, ae_fine hd D n, ae_best_nonempty hd hD n] with
    X hcov hX hne ⟨⟨k1, k2⟩, k3⟩
  have hD' : D.Nonempty := by obtain ⟨a, ha, -⟩ := hd.exists_lt hD; exact ⟨a, ha⟩
  have hT := scal_pos hn
  have k4 := k1.union (AtMost.sum F k2)
  have hy : ∀ c' ∈ best f D X, (hits X (⋃ p ∈ W, Ico p.1 (p.1 + p.2))ᶜ c' : ℝ) ≤
      2 * (θ / 3 * scal n) := by
    intro c' hc'
    refine (Nat.cast_le.2 (hits_of (fun k hk => ?_) c')).trans ((k4.best hd hD.interval hD' hX hc').trans ?_)
    · rcases hcov k with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | h1
      · exact absurd (mem_iUnion₂.2 ⟨p, h1, h2⟩) hk
      · exact .inr (mem_iUnion₂.2 ⟨p, h1, h2⟩)
      · exact .inl (mem_iUnion.2 h1)
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : C * (θ / (3 * C)) = θ / 3 := by field_simp
      have h2 : (F.card : ℝ) * (θ / (3 * (F.card + 1)) * scal n) ≤ θ / 3 * scal n := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hT.le
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [h1]; linarith
  have k5 := k3 _ hy
  exact ⟨fun c' hc' => (k5.1 c' hc').trans (by linarith), fun h => by
    obtain ⟨c', h1, h2⟩ := k5.2 h
    exact ⟨c', h1, by linarith⟩⟩

/-- **A limit in probability is a limit off rare events**, from above. -/
theorem surely_above (hd : Density f) (hD : IsDomain f D) {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (hC : Centred f D g T) {t : ℝ} (ht : ∀ ε : ℝ, 0 < ε → Likely f D fun n c => |tot g c / T n - t| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : Surely f D fun n c => tot g c ≤ (t + ε) * T n := by
  obtain ⟨c, hc⟩ := hC (ε / 4) (by positivity)
  have h1 : ∀ᶠ n : ℕ in atTop, c n ≤ (t + ε / 2) * T n := by
    have h2 := hc.tendsto.add (ht (ε / 4) (by positivity))
    rw [add_zero] at h2
    filter_upwards [h2.eventually_lt_const one_pos, hT] with n hn h0
    have := hd.prob_samples n
    by_contra h3
    refine hn.not_ge (((probReal_univ (μ := samples f n)).symm.trans_le
      (measureReal_mono (fun X _ => ?_) (measure_ne_top _ _))).trans (measureReal_union_le _ _))
    by_contra h4
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h4
    obtain ⟨⟨-, k1⟩, k2, k3⟩ := h4
    obtain ⟨c', k4, k5⟩ := k1 k2
    have k6 := (abs_le.1 (k3 c' k4)).2
    have k7 : tot g c' ≤ (t + ε / 4) * T n := by
      rw [← div_le_iff₀ h0]; linarith
    exact h3 (by linarith)
  refine hc.transfer hd ?_
  filter_upwards [h1, hT] with n h1 h0
  filter_upwards [ae_best_nonempty hd hD n] with X hne hX
  exact ⟨hne.1, fun c' hc' => (hX.1 c' hc').trans (by nlinarith)⟩

theorem tot_neg (g : ℕ → ℝ) (c : List ℕ) : tot (fun k => -g k) c = -tot g c := by
  induction c with
  | nil => simp [tot]
  | cons a c ih => simp only [tot, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem surely_tot (hd : Density f) (hD : IsDomain f D) {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (hC : ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1) → Centred f D g T) (hg : ∀ k, |g k| ≤ 1) {t : ℝ} (ht : ∀ ε : ℝ, 0 < ε → Likely f D fun n c => |tot g c / T n - t| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : Surely f D fun n c => |tot g c - t * T n| ≤ ε * T n := by
  have h1 := surely_above hd hD hT (hC g hg) ht hε
  have h2 := surely_above (g := fun k => -g k) (t := -t) hd hD hT
    (hC _ fun k => by rw [abs_neg]; exact hg k)
    (fun ε hε => by
      refine (ht ε hε).congr fun n => ?_
      congr 2; ext X
      simp only [tot_neg, neg_div, neg_sub_neg]
      simp only [abs_sub_comm]) hε
  refine (h1.and hd h2).mono hd (.of_forall fun n X ⟨k1, k2⟩ => ⟨k1.1, fun c hc => ?_⟩)
  have a1 : tot g c ≤ (t + ε) * T n := k1.2 c hc
  have a2 : tot (fun k => -g k) c ≤ (-t + ε) * T n := k2.2 c hc
  rw [tot_neg] at a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end TameBins.Sure
