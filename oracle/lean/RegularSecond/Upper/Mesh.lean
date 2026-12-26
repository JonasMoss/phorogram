module

public import RegularSecond.Upper.Block

/-! # The union over the mesh -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

variable {f f' : ℝ → ℝ} {n : ℕ} {h a h₀ a₀ δ : ℝ} {M : ℕ} {I : Finset ℤ}

/-- The numbers behind the choice of the mesh, with E = eˢ. -/
theorem mesh_numbers {E x R F : ℝ} (hE : 2 ≤ E) (hx : 1 ≤ x) (hxE : x ≤ E)
    (hRE : R ≤ E) (hF : 0 ≤ F) (hFE : F ≤ E) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ (R + 2) * x + 1) :
    (E ^ 55)⁻¹ * (m + 2) ≤ (E ^ 50)⁻¹ ∧
    x * ((2 * m + 2) * (2 * (E ^ 50)⁻¹ * F)) ≤ (E ^ 41)⁻¹ ∧
    4 * (E ^ 50)⁻¹ * x ^ 2 ≤ (E ^ 41)⁻¹ ∧ (2 * x + 1) * (E ^ 41)⁻¹ + (E ^ 41)⁻¹ ≤ 1 := by
  have hE0 : 0 < E := by linarith
  have hp {i j : ℕ} (hij : i ≤ j) : E ^ i ≤ E ^ j := pow_le_pow_right₀ (by linarith) hij
  have h2 (i : ℕ) : (2:ℝ) ^ i ≤ E ^ i := pow_le_pow_left₀ (by norm_num) hE i
  have hinv (i : ℕ) : 0 < (E ^ i)⁻¹ := by positivity
  have hmul (i j k : ℕ) (h : k = i + j) : (E ^ k)⁻¹ * E ^ i = (E ^ j)⁻¹ := by
    rw [h, pow_add]; field_simp
  have m1 : m ≤ 2 * E ^ 2 + E := by
    have : (R + 2) * x ≤ (E + 2) * E := by gcongr
    nlinarith
  have m2 : m + 2 ≤ E ^ 5 := by
    have := h2 3
    have : E ^ 5 = E ^ 3 * E ^ 2 := by ring
    have : 0 ≤ E ^ 2 := by positivity
    nlinarith
  have m3 : 2 * m + 2 ≤ E ^ 6 := by
    have h6 : E ^ 6 = E * E ^ 5 := by ring
    have : 0 ≤ E ^ 5 := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hmul 5 50 55 rfl]
    gcongr
  · rw [← hmul 9 41 50 rfl]
    calc _ ≤ E * (E ^ 6 * (E * (E ^ 50)⁻¹ * E)) := by gcongr
      _ = _ := by ring
  · rw [← hmul 9 41 50 rfl]
    calc _ ≤ E ^ 2 * (E ^ 50)⁻¹ * E ^ 2 := by
          gcongr
          nlinarith
      _ = (E ^ 50)⁻¹ * E ^ 4 := by ring
      _ ≤ _ := by gcongr; · exact le_trans (by norm_num) hE
                  · norm_num
  · have h3 : (2 * x + 1) + 1 ≤ E ^ 41 := by
      have h4 := hp (show 3 ≤ 41 by norm_num)
      have h5 := h2 2
      have : E ^ 3 = E ^ 2 * E := by ring
      nlinarith
    calc _ = ((2 * x + 1) + 1) * (E ^ 41)⁻¹ := by ring
      _ ≤ E ^ 41 * (E ^ 41)⁻¹ := by gcongr
      _ = 1 := by field_simp

/-- **All grids at once.** -/
theorem block_weak (hf : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {n : ℕ} {I : Finset ℤ} {c R s Φ : ℝ}, 0 < n → 1 ≤ s → n ≤ exp s → 0 ≤ R → R ≤ exp s →
    F ≤ exp s → (∀ i ∈ I, c - R ≤ i ∧ (i:ℝ) + 1 ≤ c + R) → (∀ i ∈ I, peak f i ≤ Φ) → 0 ≤ Φ →
    ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧ (sampleLaw f n).real A ≤ C * exp (-s) ∧
      ∀ X ∉ A, ∀ h a, 1 / (n:ℝ) ≤ h → h ≤ 1 →
        shortfall f h a X (region I) ≤ C * h * √(s * spread f n I h) + 4 * n * h ^ 2 * Φ := by
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  obtain ⟨K, hK, hbad⟩ := bad_tail_weak hf
  refine ⟨17 + 2 * K, by linarith, ?_⟩
  intro n I c R s Φ hn hs hnE hR hRE hFE hI hΦ hΦ0
  have := hf.isProbability_sample n
  set E := exp s
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hE2 : 2 ≤ E := by
    have := exp_one_gt_d9
    have : exp 1 ≤ E := exp_le_exp.mpr hs
    linarith
  have hE0 : 0 < E := exp_pos s
  have hE1 : 1 ≤ E := by linarith
  have hF0 : 0 ≤ F := (hf.nonneg 0).trans (hF 0)
  have hEpow (k : ℕ) : exp (-(k * s)) = (E ^ k)⁻¹ := by rw [exp_neg, exp_natCast_mul]
  set M := ⌈(R + 2) * n⌉₊
  have hM1 : (R + 2) * n ≤ M := Nat.le_ceil _
  have hM2 : (M:ℝ) ≤ (R + 2) * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨e1, e2, e3, e4⟩ := mesh_numbers hE2 hn1 hnE hRE hF0 hFE (Nat.cast_nonneg M) hM2
  set δ := (E ^ 50)⁻¹
  set η := (E ^ 55)⁻¹
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  have hrim (h₀ a₀ : ℝ) : n * (dlaw f).real (rim h₀ a₀ δ M) ≤ (E ^ 41)⁻¹ :=
    le_trans (by gcongr; exact dlaw_rim_le_weak hf hF hδ.le) e2
  set N := ⌊E ^ 55⌋₊ + 1
  have hN : (N:ℝ) ≤ E ^ 56 := by
    have h1 : (⌊E ^ 55⌋₊:ℝ) ≤ E ^ 55 := Nat.floor_le (by positivity)
    have h2 : 1 ≤ E ^ 55 := one_le_pow₀ hE1
    have h3 : E ^ 56 = E * E ^ 55 := by ring
    simp only [N]
    push_cast
    nlinarith
  have hfl {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) : ⌊t / η⌋₊ ∈ Finset.range N := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    rw [div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ht
  let S := (Finset.range N ×ˢ Finset.range N).filter fun p => 0 < p.1 * η ∧ p.1 * η ≤ 1
  let D (p : ℕ × ℕ) := bad f n I s δ M (p.1 * η) (c + p.2 * η)
  refine ⟨⋃ p ∈ S, D p, Finset.measurableSet_biUnion _ fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    exact (hbad hn (by linarith) hδ.le h1 h2).1
  · have h1 (p : ℕ × ℕ) (hp : p ∈ S) : (sampleLaw f n).real (D p) ≤ 2 * K * (E ^ 119)⁻¹ := by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      refine (hbad hn (by linarith) hδ.le h1 h2).2.trans ?_
      have h3 : √n ≤ E := (sqrt_le_sqrt hnE).trans (sqrt_le_iff.mpr ⟨hE0.le, by nlinarith⟩)
      have h4 : (n * (dlaw f).real (rim (p.1 * η) (c + p.2 * η) δ M)) ^ 3 ≤ (E ^ 120)⁻¹ := by
        calc _ ≤ ((E ^ 41)⁻¹) ^ 3 := by gcongr; exact hrim _ _
          _ = (E ^ 123)⁻¹ := by rw [inv_pow, ← pow_mul]
          _ ≤ _ := by gcongr; norm_num
      have h5 := hEpow 120
      norm_num only [Nat.cast_ofNat] at h5
      rw [h5]
      calc _ ≤ K * E * ((E ^ 120)⁻¹ + (E ^ 120)⁻¹) := by gcongr
        _ = _ := by rw [show E ^ 120 = E * E ^ 119 by ring]; field_simp; ring
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (S.card:ℝ) ≤ E ^ 112 := by
      have h3 : S.card ≤ N * N := (Finset.card_filter_le _ _).trans (by simp)
      calc (S.card:ℝ) ≤ N * N := by exact_mod_cast h3
        _ ≤ E ^ 56 * E ^ 56 := by gcongr
        _ = _ := by ring
    calc _ ≤ E ^ 112 * (2 * K * (E ^ 119)⁻¹) := by gcongr
      _ = 2 * K * (E ^ 7)⁻¹ := by rw [show E ^ 119 = E ^ 112 * E ^ 7 by ring]; field_simp
      _ ≤ (17 + 2 * K) * (E ^ 1)⁻¹ := by
          gcongr
          · linarith
          · norm_num
      _ = _ := by rw [pow_one, exp_neg]
  · intro X hX h a hh hh1
    have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
    set k := -⌊(a - c) / h⌋
    set a' := a + k * h
    have ha1 : c ≤ a' := by
      have := Int.floor_le ((a - c) / h)
      rw [le_div_iff₀ hh0] at this
      simp only [a', k]; push_cast; linarith
    have ha2 : a' ≤ c + h := by
      have := (Int.lt_floor_add_one ((a - c) / h)).le
      rw [div_le_iff₀ hh0] at this
      simp only [a', k]; push_cast; linarith
    rw [← shortfall_shift hh0 k]
    have f1 {t : ℝ} (ht : 0 ≤ t) : ⌊t / η⌋₊ * η ≤ t := by
      have := Nat.floor_le (div_nonneg ht hη.le)
      rwa [le_div_iff₀ hη] at this
    have f2 (t : ℝ) : t ≤ ⌊t / η⌋₊ * η + η := by
      have := (Nat.lt_floor_add_one (t / η)).le
      rw [div_le_iff₀ hη] at this
      linarith
    have hηh : η < h := by
      refine lt_of_lt_of_le ?_ hh
      rw [one_div]
      refine inv_strictAnti₀ hn' (hnE.trans_lt ?_)
      calc E = E ^ 1 := (pow_one E).symm
        _ < E ^ 55 := pow_lt_pow_right₀ (by linarith) (by norm_num)
    have g0 : 0 < ⌊h / η⌋₊ * η := by have := f2 h; linarith
    have hmem : (⌊h / η⌋₊, ⌊(a' - c) / η⌋₊) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hfl hh0.le hh1, hfl (by linarith) (by linarith)⟩, g0,
        (f1 hh0.le).trans hh1⟩
    have hX' : X ∉ D (⌊h / η⌋₊, ⌊(a' - c) / η⌋₊) := fun h' =>
      hX (mem_biUnion (Finset.mem_coe.mpr hmem) h')
    have hfin := shortfall_of_node_weak (a := a') hf hn hs hR hδ.le e1 hM1 hI hΦ hΦ0 hh hh1 ha1 ha2 g0
      (f1 hh0.le) (f2 h) (by linarith [f1 (show 0 ≤ a' - c by linarith)])
      (by linarith [f2 (a' - c)]) ?_ hX'
    · refine hfin.trans ?_
      gcongr
      linarith
    · refine le_trans (add_le_add ?_ e3) e4
      gcongr
      exact hrim _ _

theorem block (hf : Density f f') {F : ℝ} (hF : ∀ x, f x ≤ F) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {n : ℕ} {I : Finset ℤ} {c R s Φ : ℝ}, 0 < n → 1 ≤ s → n ≤ exp s → 0 ≤ R → R ≤ exp s →
    F ≤ exp s → (∀ i ∈ I, c - R ≤ i ∧ (i:ℝ) + 1 ≤ c + R) → (∀ i ∈ I, peak f i ≤ Φ) → 0 ≤ Φ →
    ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧ (sampleLaw f n).real A ≤ C * exp (-s) ∧
      ∀ X ∉ A, ∀ h a, 1 / (n:ℝ) ≤ h → h ≤ 1 →
        shortfall f h a X (region I) ≤ C * h * √(s * spread f n I h) + 4 * n * h ^ 2 * Φ :=
  block_weak hf.weak hF

end OracleCount.RegularSecond.Upper
