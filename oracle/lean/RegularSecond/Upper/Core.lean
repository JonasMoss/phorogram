module

public import RegularSecond.Upper.Tail
public import RegularSecond.Shared.Slope

/-! # Comparison of nearby grids

Two grids whose edges differ by at most δ share the cores of their bins. The shortfall of one is at
most that of the cores of the other, plus a little for each observation off the cores. -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

variable {ι : Type*} {f f' : ℝ → ℝ} {n : ℕ} {h a h₀ a₀ δ : ℝ} {M : ℕ}

theorem countIn_disjoint {J : Finset ι} {S : ι → Set ℝ} {O : Set ℝ}
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) (hO : ∀ j ∈ J, S j ⊆ O) (w : Batch) :
    ∑ j ∈ J, countIn (S j) w ≤ countIn O w := by
  classical
  unfold countIn
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : ∃ j ∈ J, w.2 i ∈ S j
  · obtain ⟨j, hj, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj =>
      ite_eq_right fun hx' => Set.disjoint_left.mp (hd k hk j hj hkj) hx' hx]
    rw [ite_eq_left hx, ite_eq_left (hO j hj hx)]
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => ite_eq_right (h j hj)]
    exact Nat.zero_le _

theorem countIn_le (S : Set ℝ) (w : Batch) : countIn S w ≤ w.1 := by
  classical
  unfold countIn
  calc _ ≤ ∑ _i : Fin w.1, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = _ := by simp

theorem countIn_diff {S T : Set ℝ} (h : S ⊆ T) (w : Batch) :
    countIn T w = countIn S w + countIn (T \ S) w := by
  classical
  unfold countIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.2 i ∈ S
  · simp [h1, h h1]
  · simp [h1]

theorem count_eq (hh : 0 < h) (X : Fin n → ℝ) (j : ℤ) :
    count h a X j = countIn (cell h a j) (draw n X) := by
  classical
  unfold count countIn draw
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by simp only [bin_eq_iff hh]

/-- The law of one observation. -/
def dlaw (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

theorem dlaw_real_weak (hf : WeakDensity f) {s : Set ℝ} (hs : MeasurableSet s) :
    (dlaw f).real s = ∫ x in s, f x := hf.law_real hs

theorem dlaw_real (hf : Density f f') {s : Set ℝ} (hs : MeasurableSet s) :
    (dlaw f).real s = ∫ x in s, f x :=
  dlaw_real_weak hf.weak hs

/-- The bins considered. -/
def bins (M : ℕ) : Finset ℤ := Finset.Icc (-M) M

def core (h₀ a₀ δ : ℝ) (j : ℤ) : Set ℝ := Ioc (a₀ + j * h₀ + δ) (a₀ + (j + 1) * h₀ - δ)

/-- The points near an edge. -/
def rim (h₀ a₀ δ : ℝ) (M : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.Icc (-M : ℤ) (M + 1), Ioc (a₀ + j * h₀ - δ) (a₀ + j * h₀ + δ)

/-- All edges considered are within δ. -/
def Near (h₀ a₀ δ : ℝ) (M : ℕ) (h a : ℝ) : Prop :=
  ∀ j : ℤ, -M ≤ j → j ≤ M + 1 → |(a + j * h) - (a₀ + j * h₀)| ≤ δ

theorem measurableSet_core (h₀ a₀ δ : ℝ) (j : ℤ) : MeasurableSet (core h₀ a₀ δ j) :=
  measurableSet_Ioc

theorem measurableSet_rim (h₀ a₀ δ : ℝ) (M : ℕ) : MeasurableSet (rim h₀ a₀ δ M) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

theorem Near.edges (H : Near h₀ a₀ δ M h a) {j : ℤ} (hj : j ∈ bins M) :
    (|(a + j * h) - (a₀ + j * h₀)| ≤ δ) ∧ |(a + (j + 1) * h) - (a₀ + (j + 1) * h₀)| ≤ δ := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  have := H (j + 1) (by omega) (by omega)
  push_cast at this
  exact ⟨H j (by omega) (by omega), this⟩

theorem core_subset (H : Near h₀ a₀ δ M h a) {j : ℤ} (hj : j ∈ bins M) :
    core h₀ a₀ δ j ⊆ cell h a j := by
  obtain ⟨h1, h2⟩ := H.edges hj
  exact Ioc_subset_Ioc (by linarith [abs_le.mp h1]) (by linarith [abs_le.mp h2])

theorem cell_diff_subset (H : Near h₀ a₀ δ M h a) {j : ℤ} (hj : j ∈ bins M) :
    cell h a j \ core h₀ a₀ δ j ⊆ rim h₀ a₀ δ M := by
  obtain ⟨h1, h2⟩ := H.edges hj
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp hj
  have h1 := abs_le.mp h1
  have h2 := abs_le.mp h2
  rintro x ⟨hx, hxc⟩
  rcases le_or_gt x (a₀ + j * h₀ + δ) with h5 | h5
  · exact mem_biUnion (x := j) (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h3, by omega⟩))
      ⟨by linarith [hx.1], h5⟩
  · have h6 : a₀ + (j + 1) * h₀ - δ < x := by
      by_contra h7
      exact hxc ⟨h5, le_of_not_gt h7⟩
    refine mem_biUnion (x := j + 1) (Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩)) ⟨by push_cast; exact h6, ?_⟩
    push_cast
    linarith [hx.2]

theorem volume_cell_diff (H : Near h₀ a₀ δ M h a) (hδ : 0 ≤ δ) {j : ℤ} (hj : j ∈ bins M) :
    volume.real (cell h a j \ core h₀ a₀ δ j) ≤ 4 * δ := by
  obtain ⟨h1, h2⟩ := H.edges hj
  have h1 := abs_le.mp h1
  have h2 := abs_le.mp h2
  have h3 : cell h a j \ core h₀ a₀ δ j ⊆ Ioc (a₀ + j * h₀ - δ) (a₀ + j * h₀ + δ) ∪
      Ioc (a₀ + (j + 1) * h₀ - δ) (a₀ + (j + 1) * h₀ + δ) := by
    rintro x ⟨hx, hxc⟩
    rcases le_or_gt x (a₀ + j * h₀ + δ) with h5 | h5
    · exact .inl ⟨by linarith [hx.1], h5⟩
    · exact .inr ⟨by by_contra h7; exact hxc ⟨h5, le_of_not_gt h7⟩, by linarith [hx.2]⟩
  refine (measureReal_mono h3 (measure_union_lt_top measure_Ioc_lt_top
    measure_Ioc_lt_top).ne).trans ((measureReal_union_le _ _).trans ?_)
  rw [Real.volume_real_Ioc_of_le (by linarith), Real.volume_real_Ioc_of_le (by linarith)]
  linarith

theorem dlaw_rim_le_weak (hf : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) (hδ : 0 ≤ δ) :
    (dlaw f).real (rim h₀ a₀ δ M) ≤ (2 * M + 2) * (2 * δ * F) := by
  have : IsProbabilityMeasure (dlaw f) := hf.isProbability
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Finset.Icc (-M : ℤ) (M + 1), 2 * δ * F := Finset.sum_le_sum fun j _ => by
        rw [dlaw_real_weak hf measurableSet_Ioc]
        calc _ ≤ ∫ _ in Ioc (a₀ + j * h₀ - δ) (a₀ + j * h₀ + δ), F :=
              setIntegral_mono hf.integrable.integrableOn
                (integrableOn_const measure_Ioc_lt_top.ne) hF
          _ = _ := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
        congr 1
        have : ((M + 1 + 1 - -(M:ℤ)).toNat : ℤ) = 2 * M + 2 := by omega
        exact_mod_cast this

theorem dlaw_rim_le (hf : Density f f') {F : ℝ} (hF : ∀ x, f x ≤ F) (hδ : 0 ≤ δ) :
    (dlaw f).real (rim h₀ a₀ δ M) ≤ (2 * M + 2) * (2 * δ * F) :=
  dlaw_rim_le_weak hf.weak hF hδ

/-- **Comparison with the cores.** -/
theorem short_le_core_weak (hf : WeakDensity f) (hh : 0 < h) (H : Near h₀ a₀ δ M h a) (hδ : 0 ≤ δ)
    {B : Set ℝ} {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j ∈ bins M, (cell h a j ∩ B).Nonempty → n * mass f h a j ≤ Λ) (X : Fin n → ℝ) :
    ∑ j ∈ bins M, volume.real (cell h a j ∩ B) * short (n * mass f h a j) (count h a X j) ≤
      coreShort (dlaw f) n (bins M) (core h₀ a₀ δ)
        (fun j => volume.real (core h₀ a₀ δ j ∩ B)) (draw n X) +
      2 * h * Λ * countIn (rim h₀ a₀ δ M) (draw n X) +
      h * (2 * n + 1) * (n * (dlaw f).real (rim h₀ a₀ δ M)) + 4 * δ * n := by
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  set O := rim h₀ a₀ δ M
  let K := core h₀ a₀ δ
  let e (j : ℤ) := countIn (cell h a j \ K j) (draw n X)
  let q (j : ℤ) := (dlaw f).real (cell h a j \ K j)
  have hfin (j : ℤ) : volume (cell h a j) ≠ ⊤ := volume_cell_ne_top j
  have key : ∀ j ∈ bins M,
      volume.real (cell h a j ∩ B) * short (n * mass f h a j) (count h a X j) ≤
      volume.real (K j ∩ B) * short (n * (dlaw f).real (K j)) (countIn (K j) (draw n X)) +
        2 * h * Λ * e j + h * (2 * n + 1) * (n * q j) + 4 * δ * (n * mass f h a j) := by
    intro j hj
    have hsub : K j ⊆ cell h a j := core_subset H hj
    have hm : mass f h a j = (dlaw f).real (K j) + q j := by
      rw [mass, ← dlaw_real_weak hf (measurableSet_cell h a j)]
      have := measureReal_inter_add_sdiff (μ := dlaw f) (s := cell h a j) (measurableSet_core h₀ a₀ δ j)
      rw [inter_eq_self_of_subset_right hsub] at this
      exact this.symm
    have hq0 : 0 ≤ q j := measureReal_nonneg
    have hm0 := density_mass_nonneg_weak hf h a j
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have he0 : (0:ℝ) ≤ e j := Nat.cast_nonneg _
    rcases (cell h a j ∩ B).eq_empty_or_nonempty with h0 | h0
    · have h0' : K j ∩ B = ∅ := subset_empty_iff.mp (h0 ▸ inter_subset_inter_left B hsub)
      rw [h0, h0', measureReal_empty, zero_mul, zero_mul]
      positivity
    have hL := hΛ j hj h0
    set w := volume.real (cell h a j ∩ B)
    set w' := volume.real (K j ∩ B)
    have w0 : 0 ≤ w' := measureReal_nonneg
    have w1 : w' ≤ w := measureReal_mono (inter_subset_inter_left B hsub)
      (measure_ne_top_of_subset inter_subset_left (hfin j))
    have w2 : w ≤ h := by
      rw [← volume_cell (h := h) (a := a) hh j]
      exact measureReal_mono inter_subset_left (hfin j)
    have w3 : w ≤ w' + 4 * δ := by
      have : cell h a j ∩ B ⊆ (K j ∩ B) ∪ (cell h a j \ K j) := by
        rintro x ⟨hx, hxB⟩
        by_cases hxK : x ∈ K j
        · exact .inl ⟨hxK, hxB⟩
        · exact .inr ⟨hx, hxK⟩
      refine (measureReal_mono this ?_).trans ((measureReal_union_le _ _).trans ?_)
      · exact measure_ne_top_of_subset (union_subset (inter_subset_left.trans hsub) sdiff_subset)
          (hfin j)
      · gcongr
        exact volume_cell_diff H hδ hj
    have hc : count h a X j = countIn (K j) (draw n X) + e j := by
      rw [count_eq hh, countIn_diff hsub]
    have hN : (countIn (K j) (draw n X) : ℝ) ≤ n := by exact_mod_cast countIn_le (K j) (draw n X)
    set N := countIn (K j) (draw n X)
    set l := (n:ℝ) * mass f h a j
    set l' := (n:ℝ) * (dlaw f).real (K j)
    have l0 : 0 ≤ l' := by positivity
    have l1 : l = l' + n * q j := by simp only [l, l', hm]; ring
    have l2 : l' ≤ l := by rw [l1]; linarith [mul_nonneg hn hq0]
    have s1 := short_add_le l0 l2 N (e j)
    have s2 := short_le l (N + e j)
    rw [hc]
    calc w * short l (N + e j) = w' * short l (N + e j) + (w - w') * short l (N + e j) := by ring
      _ ≤ w' * (short l' N + 2 * l * e j + (l - l') * (2 * N + 1)) + (w - w') * l :=
          add_le_add (mul_le_mul_of_nonneg_left s1 w0)
            (mul_le_mul_of_nonneg_left s2 (sub_nonneg.mpr w1))
      _ = w' * short l' N + w' * (2 * l * e j + (n * q j) * (2 * N + 1)) + (w - w') * l := by
          rw [l1]; ring
      _ ≤ w' * short l' N + h * (2 * Λ * e j + (n * q j) * (2 * n + 1)) + 4 * δ * l := by
          have : w' ≤ h := w1.trans w2
          have : w - w' ≤ 4 * δ := by linarith
          have : 0 ≤ l := l0.trans l2
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum key).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have d1 : ∀ i ∈ bins M, ∀ j ∈ bins M, i ≠ j →
      Disjoint (cell h a i \ K i) (cell h a j \ K j) := fun i _ j _ hij =>
    (cell_disjoint hh hij).mono sdiff_subset sdiff_subset
  have h1 : (∑ j ∈ bins M, (e j : ℝ)) ≤ countIn O (draw n X) := by
    exact_mod_cast countIn_disjoint d1 (fun j hj => cell_diff_subset H hj) (draw n X)
  have h2 : ∑ j ∈ bins M, q j ≤ (dlaw f).real O := by
    rw [← measureReal_biUnion_finset (fun i hi j hj hij => d1 i hi j hj hij)
      fun j _ => (measurableSet_cell h a j).diff (measurableSet_core _ _ _ j)]
    exact measureReal_mono (iUnion₂_subset fun j hj => cell_diff_subset H hj)
  have h3 : ∑ j ∈ bins M, mass f h a j ≤ 1 := by
    rw [← hf.mass]
    exact sum_le_hasSum _ (fun j _ => density_mass_nonneg_weak hf h a j) (hasSum_mass hh hf.integrable)
  have h4 : 4 * δ * (n * ∑ j ∈ bins M, mass f h a j) ≤ 4 * δ * n := by
    gcongr
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) h3
  have h5 : 2 * h * Λ * ∑ j ∈ bins M, (e j : ℝ) ≤ 2 * h * Λ * countIn O (draw n X) := by gcongr
  have h6 : h * (2 * n + 1) * (n * ∑ j ∈ bins M, q j) ≤
      h * (2 * n + 1) * (n * (dlaw f).real O) := by gcongr
  rw [coreShort]
  linarith

theorem short_le_core (hf : Density f f') (hh : 0 < h) (H : Near h₀ a₀ δ M h a) (hδ : 0 ≤ δ)
    {B : Set ℝ} {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j ∈ bins M, (cell h a j ∩ B).Nonempty → n * mass f h a j ≤ Λ) (X : Fin n → ℝ) :
    ∑ j ∈ bins M, volume.real (cell h a j ∩ B) * short (n * mass f h a j) (count h a X j) ≤
      coreShort (dlaw f) n (bins M) (core h₀ a₀ δ)
        (fun j => volume.real (core h₀ a₀ δ j ∩ B)) (draw n X) +
      2 * h * Λ * countIn (rim h₀ a₀ δ M) (draw n X) +
      h * (2 * n + 1) * (n * (dlaw f).real (rim h₀ a₀ δ M)) + 4 * δ * n :=
  short_le_core_weak hf.weak hh H hδ hΛ0 hΛ X

end OracleCount.RegularSecond.Upper
