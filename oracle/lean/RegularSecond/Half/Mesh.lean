module

public import RegularSecond.Half.Cell

/-! # From all grids to a mesh

A square mesh in (h, a) turns the bound for one cell into a bound for all grids. The set of bins may
depend on the mesh point, so no bin changes owner inside a cell. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

theorem gainBound_mono {s m m' L L' : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (h : m ≤ m') (hL : 0 ≤ L)
    (h' : L ≤ L') : gainBound s m L ≤ gainBound s m' L' := by
  unfold gainBound
  have := hm.trans h
  gcongr

/-- The mesh point below x. -/
theorem exists_mesh {p x δ T : ℝ} (hδ : 0 < δ) (h1 : p ≤ x) (h2 : x ≤ p + T) :
    ∃ k ∈ Finset.range (⌊T / δ⌋₊ + 1), p + k * δ ≤ x ∧ x ≤ p + k * δ + δ := by
  have h0 : 0 ≤ (x - p) / δ := div_nonneg (by linarith) hδ.le
  refine ⟨⌊(x - p) / δ⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)), ?_, ?_⟩
  · gcongr; linarith
  · have := (le_div_iff₀ hδ).mp (Nat.floor_le h0)
    linarith
  · have := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x - p) / δ))
    linarith

theorem card_le_of_abs {J : Finset ℤ} {M : ℝ} (hM : 1 ≤ M) (hJ : ∀ j ∈ J, |(j:ℝ)| ≤ M) :
    (J.card : ℝ) ≤ 3 * M := by
  have h1 : J ⊆ Finset.Icc (-⌊M⌋) ⌊M⌋ := fun j hj => by
    have h := abs_le.mp (hJ j hj)
    refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr h.2⟩
    rw [neg_le]
    exact Int.le_floor.mpr (by push_cast; linarith)
  have h2 := Finset.card_le_card h1
  have h3 : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr (by linarith)
  have h4 : ((Finset.Icc (-⌊M⌋) ⌊M⌋).card : ℝ) = 2 * ⌊M⌋ + 1 := by
    have : ((Finset.Icc (-⌊M⌋) ⌊M⌋).card : ℤ) = 2 * ⌊M⌋ + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have h5 : (J.card : ℝ) ≤ (Finset.Icc (-⌊M⌋) ⌊M⌋).card := by exact_mod_cast h2
  linarith [Int.floor_le M]

theorem mass_le_sup (hf : Density f f') {h a φ : ℝ} (hh : 0 < h) {j : ℤ}
    (hφ : ∀ x ∈ cell h a j, f x ≤ φ) : mass f h a j ≤ h * φ := by
  rw [← setIntegral_const_cell (a := a) hh φ j]
  exact setIntegral_mono_on hf.integrable.integrableOn (integrableOn_const (volume_cell_ne_top j))
    (measurableSet_cell h a j) hφ

/-- **The list bound for all grids.** The index κ runs over a finite list S of choices of bins. -/
theorem mesh_bound (hf : Density f f') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {F : ℝ}, 1 ≤ F → (∀ x, f x ≤ F) → ∀ {κ : Type} {S : Finset κ} {n : ℕ}
    {J : κ → ℝ → ℝ → Finset ℤ} {M H p s : ℝ} {φ Q : κ → ℝ}, 0 < n → 1 / (n:ℝ) ≤ H → 1 ≤ M →
    0 ≤ s → (∀ k ∈ S, 0 < φ k ∧ 0 < Q k) →
    (∀ k ∈ S, ∀ h a, ∀ j ∈ J k h a, |(j:ℝ)| ≤ M ∧ |(j:ℝ) + 1| ≤ M) →
    (∀ k ∈ S, ∀ h₀ a₀ h a, H ≤ h₀ → h₀ ≤ 1 → 0 < h → p ≤ a₀ → a₀ ≤ p + 3 →
      Near M (1 / (12 * n ^ 3 * M * F)) h₀ a₀ h a → ∀ j ∈ J k h₀ a₀, ∀ x ∈ cell h a j, f x ≤ φ k) →
    (∀ k ∈ S, ∀ h₀ a₀, H ≤ h₀ → h₀ ≤ 1 → p ≤ a₀ → a₀ ≤ p + 3 →
      ∑ j ∈ J k h₀ a₀, mass f h₀ a₀ j ≤ Q k) →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤
        S.card * (120 * n ^ 3 * M ^ 2 * F) ^ 2 * (K * √n * exp (-2 * s)) ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → p ≤ a → a ≤ p + 3 → ∃ h₀ a₀, H ≤ h₀ ∧ h₀ ≤ 1 ∧
        p ≤ a₀ ∧ a₀ ≤ p + 3 ∧ Near M (1 / (12 * n ^ 3 * M * F)) h₀ a₀ h a ∧ ∀ k ∈ S,
        ∑ j ∈ J k h₀ a₀, binGain (n * mass f h a j) (count h a X j) ≤
          gainBound s (2 * (n * h * φ k)) (n * Q k) + 2 / n := by
  classical
  obtain ⟨K, hK, near⟩ := near_bound hf
  refine ⟨K, hK, ?_⟩
  intro F hF1 hF κ S n J M H p s φ Q hn hnH hM hs hpos hJ hφ hQ
  have hs' := hf.isProbability_sample n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1:ℝ) ≤ (n:ℝ) ^ 3 := one_le_pow₀ hn'
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  set η := 1 / (12 * n ^ 3 * M * F) with hη
  set δ := 1 / (24 * n ^ 3 * M ^ 2 * F) with hδ
  have hη0 : 0 < η := by positivity
  have hδ0 : 0 < δ := by positivity
  have e1 : 2 * M * δ = η := by simp only [hη, hδ]; field_simp; norm_num
  have hηH : η ≤ H := by
    refine le_trans ?_ hnH
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (n:ℝ) ≤ n ^ 3 := le_self_pow₀ hn' (by norm_num)
    have h2 : 1 ≤ M * F := one_le_mul_of_one_le_of_one_le hM hF1
    nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
  let N := ⌊3 / δ⌋₊ + 1
  let hp : ℕ → ℝ := fun i => H + i * δ
  let ap : ℕ → ℝ := fun i => p + i * δ
  let good : κ × ℕ × ℕ → Prop := fun q => hp q.2.1 ≤ 1 ∧ ap q.2.2 ≤ p + 3
  have hcell (q : κ × ℕ × ℕ) (hq : q.1 ∈ S) (hg : good q) : ∃ E : Set (Fin n → ℝ),
      (sampleLaw f n).real E ≤ K * √n * exp (-2 * s) ∧
      ∀ X ∉ E, ∀ h a, 0 < h → Near M η (hp q.2.1) (ap q.2.2) h a →
        ∑ j ∈ J q.1 (hp q.2.1) (ap q.2.2), binGain (n * mass f h a j) (count h a X j) ≤
          gainBound s (2 * (n * hp q.2.1 * φ q.1)) (n * Q q.1) + 2 / n := by
    have h1 : H ≤ hp q.2.1 := le_add_of_nonneg_right (by positivity)
    have h2 : p ≤ ap q.2.2 := le_add_of_nonneg_right (by positivity)
    have h0 : 0 < hp q.2.1 := hH.trans_le h1
    obtain ⟨p1, p2⟩ := hpos q.1 hq
    refine near hF hn h0 hη0.le (hJ q.1 hq _ _) hs (by positivity) (by positivity) ?_ ?_ ?_
    · have hc := card_le_of_abs hM fun j hj => (hJ q.1 hq (hp q.2.1) (ap q.2.2) j hj).1
      calc _ ≤ n * (3 * M * (4 * η * F)) := by gcongr
        _ = 1 / (n:ℝ) ^ 2 := by simp only [hη]; field_simp; norm_num
    · intro h a hh hN j hj
      have h3 : h ≤ 2 * hp q.2.1 := by
        have h4 : |h - hp q.2.1| ≤ M * |h - hp q.2.1| :=
          le_mul_of_one_le_left (abs_nonneg _) hM
        have h5 : |h - hp q.2.1| ≤ η := by
          have := abs_nonneg (a - ap q.2.2)
          unfold Near at hN
          linarith
        linarith [(abs_le.mp h5).2]
      calc n * mass f h a j ≤ n * (h * φ q.1) := by
            gcongr
            exact mass_le_sup hf hh (hφ q.1 hq _ _ h a h1 hg.1 hh h2 hg.2 hN j hj)
        _ ≤ n * (2 * hp q.2.1 * φ q.1) := by gcongr
        _ = _ := by ring
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hQ q.1 hq _ _ h1 hg.1 h2 hg.2) (Nat.cast_nonneg n)
  choose! E hE1 hE2 using hcell
  let I := (S ×ˢ (Finset.range N ×ˢ Finset.range N)).filter good
  refine ⟨⋃ q ∈ I, E q, ?_, ?_⟩
  · have hI : (I.card : ℝ) ≤ S.card * (120 * n ^ 3 * M ^ 2 * F) ^ 2 := by
      have h1 : I.card ≤ S.card * (N * N) := (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (N:ℝ) ≤ 120 * n ^ 3 * M ^ 2 * F := by
        have h3 : 3 / δ = 72 * n ^ 3 * M ^ 2 * F := by simp only [hδ]; field_simp; norm_num
        have h4 : (N:ℝ) ≤ 3 / δ + 1 := by
          simp only [N]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 / δ by positivity)]
        have h5 : 1 ≤ n ^ 3 * M ^ 2 * F := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hn3 (one_le_pow₀ hM)) hF1
        linarith
      calc (I.card : ℝ) ≤ S.card * ((N:ℝ) * N) := by exact_mod_cast h1
        _ ≤ _ := by rw [sq]; gcongr
    calc _ ≤ ∑ q ∈ I, (sampleLaw f n).real (E q) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ I, K * √n * exp (-2 * s) := Finset.sum_le_sum fun q hq => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
          exact hE1 q (Finset.mem_product.mp h1).1 h2
      _ = I.card * (K * √n * exp (-2 * s)) := by simp
      _ ≤ _ := by gcongr
  · intro X hX h a h1 h2 h3 h4
    obtain ⟨i, hi, i1, i2⟩ := exists_mesh (T := 3) hδ0 h1 (by linarith)
    obtain ⟨l, hl, l1, l2⟩ := exists_mesh hδ0 h3 h4
    have hN : Near M η (hp i) (ap l) h a := by
      unfold Near
      have g1 : |h - hp i| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have g2 : |a - ap l| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have g3 : M * |h - hp i| ≤ M * δ := by gcongr
      nlinarith
    have hp1 : hp i ≤ 1 := i1.trans h2
    have ap1 : ap l ≤ p + 3 := l1.trans h4
    refine ⟨hp i, ap l, le_add_of_nonneg_right (by positivity), hp1,
      le_add_of_nonneg_right (by positivity), ap1, hN, fun k hk => ?_⟩
    have hq : (k, i, l) ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_product.mpr ⟨hi, hl⟩⟩, hp1, ap1⟩
    have hnot : X ∉ E (k, i, l) := fun hx => hX (mem_iUnion₂.mpr ⟨_, hq, hx⟩)
    refine (hE2 (k, i, l) hk ⟨hp1, ap1⟩ X hnot h a (hH.trans_le h1) hN).trans ?_
    obtain ⟨p1, p2⟩ := hpos k hk
    have hp0 : 0 ≤ hp i := by positivity
    gcongr
    exact gainBound_mono hs (by positivity) (by gcongr) (by positivity) le_rfl

end OracleCount.RegularSecond
