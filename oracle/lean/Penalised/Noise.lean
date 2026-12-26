module

public import Penalised.Basic
public import SharpRisk.Errors

/-! Simultaneous variance control for data-dependent partitions with a width floor.
A disjoint family of fine bins visits each cell at most once. It is therefore enough
to budget the expected squared maximum on a deterministic enlargement of each cell. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

private def slot (w : ℝ) (e : ℝ × ℝ) := ⌊e.1 / w⌋₊

private theorem slot_bounds {w : ℝ} (hw : 0 < w) {e : ℝ × ℝ} (he : 0 ≤ e.1) :
    (slot w e : ℝ) * w ≤ e.1 ∧ e.1 < ((slot w e : ℝ) + 1) * w :=
  ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg he hw.le)),
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩

private theorem slot_inj {w : ℝ} (hw : 0 < w) {B : Bins} (hB : Valid w B) :
    Set.InjOn (slot w) B := by
  intro e he d hd h
  obtain ⟨he₁, he₂⟩ := slot_bounds hw (hB.1.proper e he).1
  obtain ⟨hd₁, hd₂⟩ := slot_bounds hw (hB.1.proper d hd).1
  rw [h] at he₁ he₂
  rcases hB.1.sep e he d hd with h' | h' | h'
  · exact h'
  · linarith [hB.2 e he]
  · linarith [hB.2 d hd]

private theorem slot_sum {w : ℝ} (hw : 0 < w) {B : Bins} (hB : Valid w B)
    (hfine : ∀ e ∈ B, e.2 - e.1 ≤ 2*w)
    (E : ℝ → ℝ → ℝ) (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hbound : ∀ (i : ℕ) (l r : ℝ), min (i*w) 1 ≤ l → l ≤ r → r ≤ min (i*w + 3*w) 1 →
      E l r ^ 2 / w ≤ K i) :
    (∑ e ∈ B, E e.1 e.2 ^ 2 / (e.2 - e.1)) ≤
      ∑ i ∈ Finset.range (⌊1/w⌋₊+1), K i := by
  have hsub : B.image (slot w) ⊆ Finset.range (⌊1/w⌋₊+1) := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨-, h₁, h₂⟩ := hB.1.proper e he
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (h₁.le.trans h₂) hw.le)))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => hK i))
  rw [Finset.sum_image (slot_inj hw hB)]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h₀, h₁, h₂⟩ := hB.1.proper e he
  obtain ⟨hl, hr⟩ := slot_bounds hw h₀
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hw (hB.2 e he)).trans
    (hbound (slot w e) e.1 e.2 ((min_le_left _ _).trans hl) h₁.le
      (le_min (by linarith [hfine e he]) h₂))

private theorem grid_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w D : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) (hD : 0 ≤ D)
    {n : ℕ} {K : ℕ → Ω → ℝ} (hi : ∀ i, Integrable (K i) μ)
    (h : ∀ i, (∫ X, K i X ∂μ) ≤ D/(n:ℝ)^2) :
    let T := Finset.range (⌊1/w⌋₊+1)
    (∫ X, (T.card:ℝ) * ∑ i ∈ T, K i X ∂μ) ≤ (4*D)*(1/(n*w))^2 := by
  intro T
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i))
    (Nat.cast_nonneg T.card)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (T.card : ℝ) ≤ 2/w := by
    simp only [T, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have h₁ := Nat.floor_le (show 0 ≤ 1/w by positivity)
    have h₂ := (one_le_div hw).mpr hw₁
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  calc
    _ ≤ 2/w * (2/w * (D/(n:ℝ)^2)) := by gcongr
    _ = _ := by ring

private theorem cell_length {w : ℝ} (hw : 0 < w) (i : ℕ) :
    min (i*w + 3*w) 1 - min (i*w) 1 ≤ 3*w := by
  rcases le_total (i*w) 1 with h|h
  · rw [min_eq_left h]
    linarith [min_le_left (i*w + 3*w) 1]
  · rw [min_eq_right h]
    linarith [min_le_right (i*w + 3*w) 1]

/-- Assemble local empirical-process estimates. No independence of the locations of
the chosen bins from the data is required. -/
theorem fine_noise_of_windows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w D : ℝ} {n : ℕ} (hw : 0 < w) (hw₁ : w ≤ 1) (hD : 0 ≤ D)
    (E : Ω → ℝ → ℝ → ℝ)
    (hwindows : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ 3*w →
      ∃ K : Ω → ℝ, Integrable K μ ∧ (∀ X, 0 ≤ K X) ∧
        (∫ X, K X ∂μ) ≤ D/(n:ℝ)^2 ∧ ∀ᵐ X ∂μ, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
          (E X l r ^ 2 / w)^2 ≤ K X) :
    ∃ Y : Ω → ℝ, Integrable Y μ ∧ (∀ X, 0 ≤ Y X) ∧
      (∫ X, Y X ∂μ) ≤ (4*D)*(1/(n*w))^2 ∧
      ∀ᵐ X ∂μ, ∀ B : Bins, Valid w B → (∀ e ∈ B, e.2-e.1 ≤ 2*w) →
        (∑ e ∈ B, E X e.1 e.2 ^ 2 / (e.2-e.1)) ≤ √(Y X) := by
  choose K hi hp hmean hbound using fun i : ℕ =>
    hwindows (min (i*w) 1) (min (i*w + 3*w) 1)
      (le_min (by positivity) zero_le_one)
      (min_le_min (le_add_of_nonneg_right (by positivity)) le_rfl)
      (min_le_right _ _) (cell_length hw i)
  let T := Finset.range (⌊1/w⌋₊+1)
  refine ⟨fun X => (T.card:ℝ) * ∑ i ∈ T, K i X,
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul _,
    fun X => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hp i X),
    grid_mean hw hw₁ hD hi hmean, ?_⟩
  filter_upwards [ae_all_iff.mpr hbound] with X hX B hB hfine
  refine (slot_sum hw hB hfine (E X) (fun i => √(K i X)) (fun i => Real.sqrt_nonneg _)
    (fun i l r hl hlr hr => Real.le_sqrt_of_sq_le (hX i l r hl hlr hr))).trans ?_
  apply Real.le_sqrt_of_sq_le
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (hp _ X)] using
    Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => √(K i X))

private theorem noise_arith {u w M s v : ℝ} (hu : 0 < u) (hw : 0 < w) (hm : 0 ≤ M)
    (hv : 0 ≤ v) (h : v ≤ s*(3*w)) (huw : 1 ≤ u*w) :
    M*(u*v+1)^2/(u^2*w)^2 ≤ (M*(3*s+1)^2)/u^2 := by
  have hh : u*v + 1 ≤ (3*s+1)*(u*w) := by
    linarith [mul_le_mul_of_nonneg_left h hu.le]
  have h₂ := pow_le_pow_left₀ (by positivity) hh 2
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hm)
    (by positivity : 0 ≤ (u^2*w)^2)).trans_eq (by field_simp)

open SharpRisk

/-- Uniform variance envelope for arbitrary data-dependent fine partitions.
This uses the fourth-moment inequality for empirical windows, which is valid
even in windows where the density vanishes. Both the first and second moment
of the scaled envelope are bounded uniformly. -/
theorem noise_bound {f g : ℝ → ℝ} (h : Dens f g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (w : ℝ), 0 < w → w ≤ w₀ → 1 ≤ n*w →
        ∃ K : (Fin n → ℝ) → ℝ, Integrable K (iidLaw (densLaw f) n) ∧
          (∫ X, K X ∂iidLaw (densLaw f) n) ≤ A / (n*w) ∧
          (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B : Bins, Valid w B → (∀ e ∈ B, e.2-e.1 ≤ 2*w) →
            (∑ e ∈ B, massErr f X e.1 e.2 ^ 2 / (e.2-e.1)) ≤ K X) ∧
          Integrable (fun X => K X ^ 2) (iidLaw (densLaw f) n) ∧
          (∫ X, K X ^ 2 ∂iidLaw (densLaw f) n) ≤ A / (n*w)^2 := by
  have := h.prob
  obtain ⟨M, hM, hmax⟩ := window_pairs
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  let D := M*(3*S+1)^2
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max (√(4*D)) (4*D), by positivity, min 1 (1/(6*S)), by positivity, ?_⟩
  intro n hn w hw hw₀ hnw
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hw₁, hwS⟩ := le_min_iff.mp hw₀
  have hall := fine_noise_of_windows (n := n) (μ := iidLaw (densLaw f) n)
    hw hw₁ hD (massErr f)
  suffices hwin : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ 3*w →
      ∃ K : (Fin n → ℝ) → ℝ, Integrable K (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ K X) ∧
        (∫ X, K X ∂iidLaw (densLaw f) n) ≤ D/(n:ℝ)^2 ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
          (massErr f X l r ^ 2 / w)^2 ≤ K X by
    obtain ⟨Y, hi, hp, hm, ha⟩ := hall hwin
    obtain ⟨hi', hm'⟩ := mean_sqrt hi hp (by positivity) hm
    refine ⟨fun X => √(Y X), hi', ?_, ha, ?_, ?_⟩
    · rw [mul_one_div] at hm'
      exact hm'.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · simpa only [Real.sq_sqrt (hp _)] using hi
    · simp only [Real.sq_sqrt (hp _)]
      rw [div_pow, one_pow, mul_one_div] at hm
      exact hm.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  intro p q hp hpq hq hwid
  have hv : prim f q - prim f p ≤ S*(3*w) :=
    (dens_mass_le h hp hpq hq).trans (mul_le_mul_of_nonneg_left hwid hS.le)
  have hsmall : prim f q - prim f p ≤ 1/2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 6*S)).mp hwS]
  obtain ⟨V, -, hv₀, hi, hmean, hbound⟩ := hmax f g h n hn p q hp hpq hq hsmall
  have hmass : 0 ≤ prim f q - prim f p := sub_nonneg.mpr (h.mono hpq)
  refine ⟨fun X => V X / (n^2*w)^2, hi.div_const _,
    fun X => div_nonneg (hv₀ X) (sq_nonneg _), ?_, ?_⟩
  · rw [integral_div]
    exact (div_le_div_of_nonneg_right hmean (sq_nonneg _)).trans
      (noise_arith hn' hw hM₀ hmass hv hnw)
  filter_upwards [hbound] with X hX l r hl hlr hr
  refine le_trans ?_ (div_le_div_of_nonneg_right (hX l r hl hlr hr) (sq_nonneg _))
  exact le_of_eq (by field_simp)

end OracleCount.Penalised
