module

public import RegularSecond.Upper.Core

/-! # Unit pieces

A piece is a unit interval. Its mass and its peak are taken over a slightly larger interval, which
contains every bin that meets the piece. -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

variable {f f' : ℝ → ℝ} {n : ℕ} {h a h₀ a₀ δ : ℝ} {M : ℕ} {I : Finset ℤ}

def piece (i : ℤ) : Set ℝ := Ioc (i:ℝ) (i + 1)
def wide (i : ℤ) : Set ℝ := Ioc ((i:ℝ) - 1) (i + 2)
def region (I : Finset ℤ) : Set ℝ := ⋃ i ∈ I, piece i

/-- The mass near a piece. -/
def pm (f : ℝ → ℝ) (i : ℤ) : ℝ := ∫ x in wide i, f x

/-- The peak near a piece. -/
def peak (f : ℝ → ℝ) (i : ℤ) : ℝ := sSup (f '' Icc ((i:ℝ) - 1) (i + 2))

theorem measurableSet_piece (i : ℤ) : MeasurableSet (piece i) := measurableSet_Ioc
theorem measurableSet_wide (i : ℤ) : MeasurableSet (wide i) := measurableSet_Ioc
theorem measurableSet_region (I : Finset ℤ) : MeasurableSet (region I) :=
  Finset.measurableSet_biUnion _ fun i _ => measurableSet_piece i

theorem le_peak_weak (hf : WeakDensity f) {i : ℤ} {x : ℝ} (hx : x ∈ Icc ((i:ℝ) - 1) (i + 2)) :
    f x ≤ peak f i :=
  le_csSup (hf.bdd _ _) (mem_image_of_mem f hx)

theorem le_peak (hf : Density f f') {i : ℤ} {x : ℝ} (hx : x ∈ Icc ((i:ℝ) - 1) (i + 2)) :
    f x ≤ peak f i :=
  le_peak_weak hf.weak hx

theorem peak_nonneg_weak (hf : WeakDensity f) (i : ℤ) : 0 ≤ peak f i :=
  (hf.nonneg i).trans (le_peak_weak hf ⟨by linarith, by linarith⟩)

theorem peak_nonneg (hf : Density f f') (i : ℤ) : 0 ≤ peak f i :=
  peak_nonneg_weak hf.weak i

theorem pm_nonneg_weak (hf : WeakDensity f) (i : ℤ) : 0 ≤ pm f i :=
  setIntegral_nonneg (measurableSet_wide i) fun x _ => hf.nonneg x

theorem pm_nonneg (hf : Density f f') (i : ℤ) : 0 ≤ pm f i :=
  pm_nonneg_weak hf.weak i

theorem subset_wide {l r : ℝ} (hlr : r - l ≤ 1) {i : ℤ} (hx : (Ioc l r ∩ piece i).Nonempty) :
    Ioc l r ⊆ wide i := by
  obtain ⟨x, hx1, hx2⟩ := hx
  rintro y ⟨h1, h2⟩
  exact ⟨by linarith [hx1.2, hx2.1], by linarith [hx1.1, hx2.2]⟩

theorem setIntegral_le_peak_weak (hf : WeakDensity f) {l r : ℝ} (h0 : 0 ≤ h) (hrl : r - l ≤ h)
    {i : ℤ} (hs : Ioc l r ⊆ wide i) : ∫ x in Ioc l r, f x ≤ h * peak f i := by
  have hp := peak_nonneg_weak hf i
  calc _ ≤ ∫ _ in Ioc l r, peak f i := setIntegral_mono_on hf.integrable.integrableOn
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
        fun x hx => le_peak_weak hf (Ioc_subset_Icc_self (hs hx))
    _ = volume.real (Ioc l r) * peak f i := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
        gcongr
        rw [Real.volume_real_Ioc]
        exact max_le hrl h0

theorem setIntegral_le_peak (hf : Density f f') {l r : ℝ} (h0 : 0 ≤ h) (hrl : r - l ≤ h)
    {i : ℤ} (hs : Ioc l r ⊆ wide i) : ∫ x in Ioc l r, f x ≤ h * peak f i :=
  setIntegral_le_peak_weak hf.weak h0 hrl hs

theorem mass_le_peak_weak (hf : WeakDensity f) (hh : 0 < h) (h1 : h ≤ 1) {Φ : ℝ}
    (hΦ : ∀ i ∈ I, peak f i ≤ Φ) {j : ℤ} (hj : (cell h a j ∩ region I).Nonempty) :
    n * mass f h a j ≤ n * (h * Φ) := by
  obtain ⟨x, hx, hxI⟩ := hj
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxI
  have e : a + ((j:ℝ) + 1) * h - (a + j * h) = h := by ring
  have := setIntegral_le_peak_weak hf hh.le e.le (subset_wide (e.trans_le h1) ⟨x, hx, hxi⟩)
  have h2 := hΦ i hi
  gcongr
  exact this.trans (by gcongr)

theorem mass_le_peak (hf : Density f f') (hh : 0 < h) (h1 : h ≤ 1) {Φ : ℝ}
    (hΦ : ∀ i ∈ I, peak f i ≤ Φ) {j : ℤ} (hj : (cell h a j ∩ region I).Nonempty) :
    n * mass f h a j ≤ n * (h * Φ) :=
  mass_le_peak_weak hf.weak hh h1 hΦ hj

/-- The second moments of the core counts. -/
theorem core_var_weak (hf : WeakDensity f) (hh : 0 < h₀) (h1 : h₀ ≤ 1) (hδ : 0 ≤ δ) (J : Finset ℤ) :
    ∑ j ∈ J, volume.real (core h₀ a₀ δ j ∩ region I) ^ 2 *
      (6 * (n * (dlaw f).real (core h₀ a₀ δ j)) ^ 2 + 2 * (n * (dlaw f).real (core h₀ a₀ δ j))) ≤
      h₀ ^ 2 * (6 * n ^ 2 * h₀ * ∑ i ∈ I, peak f i * pm f i + 2 * n * ∑ i ∈ I, pm f i) := by
  let K := core h₀ a₀ δ
  let l (j : ℤ) : ℝ := n * (dlaw f).real (K j)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have l0 (j : ℤ) : 0 ≤ l j := mul_nonneg hn measureReal_nonneg
  have hK (j : ℤ) : K j ⊆ cell h₀ a₀ j := Ioc_subset_Ioc (by linarith) (by linarith)
  have hKlen (j : ℤ) : (a₀ + ((j:ℝ) + 1) * h₀ - δ) - (a₀ + j * h₀ + δ) ≤ h₀ := by linarith
  have hKfin (j : ℤ) (S : Set ℝ) : volume (K j ∩ S) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne
  have hvol (j : ℤ) (S : Set ℝ) : volume.real (K j ∩ S) ≤ h₀ := by
    rw [← volume_cell (h := h₀) (a := a₀) hh j]
    exact measureReal_mono (inter_subset_left.trans (hK j)) (volume_cell_ne_top j)
  have key (j i : ℤ) : volume.real (K j ∩ piece i) * (6 * l j ^ 2 + 2 * l j) ≤
      h₀ * (6 * n * h₀ * peak f i + 2) * (n * ∫ x in K j ∩ wide i, f x) := by
    have hp := peak_nonneg_weak hf i
    have h3 : 0 ≤ ∫ x in K j ∩ wide i, f x := integral_nonneg fun x => hf.nonneg x
    rcases (K j ∩ piece i).eq_empty_or_nonempty with h0 | h0
    · rw [h0, measureReal_empty, zero_mul]
      positivity
    have hs : K j ⊆ wide i := subset_wide ((hKlen j).trans h1) h0
    have e1 : l j = n * ∫ x in K j ∩ wide i, f x := by
      rw [inter_eq_self_of_subset_left hs]
      simp only [l]
      rw [dlaw_real_weak hf (measurableSet_core _ _ _ j)]
    have e2 : l j ≤ n * (h₀ * peak f i) := by
      simp only [l]
      rw [dlaw_real_weak hf (measurableSet_core _ _ _ j)]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_peak_weak hf hh.le (hKlen j) hs) hn
    rw [← e1]
    calc _ = volume.real (K j ∩ piece i) * ((6 * l j + 2) * l j) := by ring
      _ ≤ h₀ * ((6 * (n * (h₀ * peak f i)) + 2) * l j) := by
          have := l0 j
          gcongr
          exact hvol _ _
      _ = _ := by ring
  have hw (j : ℤ) : volume.real (K j ∩ region I) ≤ ∑ i ∈ I, volume.real (K j ∩ piece i) := by
    rw [region, inter_iUnion₂]
    exact measureReal_biUnion_finset_le _ _
  have hsum (i : ℤ) : ∑ j ∈ J, ∫ x in K j ∩ wide i, f x ≤ pm f i := by
    rw [← integral_biUnion_finset J (fun j _ => (measurableSet_core _ _ _ j).inter
      (measurableSet_wide i)) (fun j _ k _ hjk => ((cell_disjoint hh hjk).mono (hK j) (hK k)).mono
        inter_subset_left inter_subset_left) fun j _ => hf.integrable.integrableOn]
    exact setIntegral_mono_set hf.integrable.integrableOn (.of_forall hf.nonneg)
      (iUnion₂_subset fun j _ => inter_subset_right).eventuallySubset
  calc _ ≤ ∑ j ∈ J, h₀ * ∑ i ∈ I, h₀ * (6 * n * h₀ * peak f i + 2) *
        (n * ∫ x in K j ∩ wide i, f x) := by
        refine Finset.sum_le_sum fun j _ => ?_
        change volume.real (K j ∩ region I) ^ 2 * (6 * l j ^ 2 + 2 * l j) ≤ _
        have h2 : 0 ≤ 6 * l j ^ 2 + 2 * l j := by have := l0 j; positivity
        calc _ = volume.real (K j ∩ region I) * (volume.real (K j ∩ region I) *
              (6 * l j ^ 2 + 2 * l j)) := by ring
          _ ≤ h₀ * ((∑ i ∈ I, volume.real (K j ∩ piece i)) * (6 * l j ^ 2 + 2 * l j)) := by
              gcongr
              · exact hvol _ _
              · exact hw j
          _ ≤ _ := by
              rw [Finset.sum_mul]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => key j i) hh.le
    _ = h₀ * ∑ i ∈ I, h₀ * (6 * n * h₀ * peak f i + 2) *
        (n * ∑ j ∈ J, ∫ x in K j ∩ wide i, f x) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum]
    _ ≤ h₀ * ∑ i ∈ I, h₀ * (6 * n * h₀ * peak f i + 2) * (n * pm f i) := by
        gcongr with i _
        · have := peak_nonneg_weak hf i; positivity
        · exact hsum i
    _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem core_var (hf : Density f f') (hh : 0 < h₀) (h1 : h₀ ≤ 1) (hδ : 0 ≤ δ) (J : Finset ℤ) :
    ∑ j ∈ J, volume.real (core h₀ a₀ δ j ∩ region I) ^ 2 *
      (6 * (n * (dlaw f).real (core h₀ a₀ δ j)) ^ 2 + 2 * (n * (dlaw f).real (core h₀ a₀ δ j))) ≤
      h₀ ^ 2 * (6 * n ^ 2 * h₀ * ∑ i ∈ I, peak f i * pm f i + 2 * n * ∑ i ∈ I, pm f i) :=
  core_var_weak hf.weak hh h1 hδ J

/-- The shortfall over a region. -/
def shortfall (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) (B : Set ℝ) : ℝ :=
  ∫ x in B, short (n * mass f h a (bin h a x)) (count h a X (bin h a x))

theorem shortfall_eq (hh : 0 < h) (X : Fin n → ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    {J : Finset ℤ} (hJ : ∀ x ∈ B, bin h a x ∈ J) :
    shortfall f h a X B =
      ∑ j ∈ J, volume.real (cell h a j ∩ B) * short (n * mass f h a j) (count h a X j) := by
  let u (j : ℤ) : ℝ := short (n * mass f h a j) (count h a X j)
  have e : B = ⋃ j ∈ J, cell h a j ∩ B := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, exists_and_right, exists_prop]
    exact ⟨fun hx => ⟨⟨_, hJ x hx, (bin_eq_iff hh).mp rfl⟩, hx⟩, fun hx => hx.2⟩
  have e2 (j : ℤ) : EqOn (fun _ => u j) (fun x => u (bin h a x)) (cell h a j ∩ B) :=
    fun x hx => by simp only [(bin_eq_iff hh).mpr hx.1]
  have hfin (j : ℤ) : volume (cell h a j ∩ B) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (volume_cell_ne_top j)
  have hm (j : ℤ) : MeasurableSet (cell h a j ∩ B) := (measurableSet_cell h a j).inter hB
  change ∫ x in B, u (bin h a x) = _
  conv_lhs => rw [e]
  rw [integral_biUnion_finset J (fun j _ => hm j) (fun j _ k _ hjk =>
    (cell_disjoint hh hjk).mono inter_subset_left inter_subset_left)
    fun j _ => (integrableOn_const (hfin j)).congr_fun (e2 j) (hm j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← setIntegral_congr_fun (hm j) (e2 j), setIntegral_const, smul_eq_mul]

/-- The origin matters only up to multiples of h. -/
theorem shortfall_shift (hh : 0 < h) (k : ℤ) (X : Fin n → ℝ) (B : Set ℝ) :
    shortfall f h (a + k * h) X B = shortfall f h a X B := by
  have h1 (x : ℝ) : bin h (a + k * h) x = bin h a x - k := by
    rw [bin, bin, show (x - (a + k * h)) / h = (x - a) / h - k by field_simp; ring,
      Int.ceil_sub_intCast]
    ring
  have h2 (j : ℤ) : cell h (a + k * h) (j - k) = cell h a j := by
    ext x
    rw [← bin_eq_iff hh, ← bin_eq_iff hh, h1]
    omega
  unfold shortfall
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [count, h1, mass, h2, sub_left_inj]

end OracleCount.RegularSecond.Upper
