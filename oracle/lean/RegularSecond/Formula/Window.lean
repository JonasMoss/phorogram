module

public import RegularSecond.Formula.Cov
public import RegularSecond.Noise.WinCommon

/-! # The window around m₀, and the noise minus its average over the window (section 3) -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula
open Noise

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- The numbers of bins within a relative distance 1/T of m₀. -/
def win (f' : ℝ → ℝ) (T n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈bestCount f' n - bestCount f' n / T⌉₊ ⌊bestCount f' n + bestCount f' n / T⌋₊

theorem mem_win {T : ℕ} (hT : 0 < T) (hb : 0 < bestCount f' n) :
    m ∈ win f' T n ↔ Near f' T n m := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [win, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), Near, mul_comm,
    ← le_div_iff₀ hT', abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem win_card {T : ℕ} (hT : 2 ≤ T) (hb : 2 * (T:ℝ) ≤ bestCount f' n) :
    bestCount f' n / T ≤ (win f' T n).card ∧ ((win f' T n).card : ℝ) ≤ 3 * bestCount f' n := by
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have h1 : 2 ≤ b / T := by rw [le_div_iff₀ (by linarith)]; exact hb
  have h2 : b / T ≤ b / 2 := by gcongr
  have c1 := Nat.floor_le (show 0 ≤ b + b / T by linarith)
  have c2 := Nat.lt_floor_add_one (b + b / T)
  have c3 := Nat.le_ceil (b - b / T)
  have c4 := Nat.ceil_lt_add_one (show 0 ≤ b - b / T by linarith)
  have h5 : ⌈b - b / T⌉₊ ≤ ⌊b + b / T⌋₊ + 1 := by
    have : (⌈b - b / T⌉₊ : ℝ) ≤ (⌊b + b / T⌋₊ + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have h6 : ((win f' T n).card : ℝ) = ⌊b + b / T⌋₊ + 1 - ⌈b - b / T⌉₊ := by
    rw [win, Nat.card_Icc, Nat.cast_sub h5]; push_cast; rfl
  rw [h6]
  constructor <;> linarith

/-- Everything that is needed about the window for large n. -/
theorem win_facts (hf : UnitH1 f f') {T : ℕ} (hT : 2 ≤ T) : ∀ᶠ n : ℕ in atTop,
    (win f' T n).Nonempty ∧ (∀ m ∈ win f' T n, |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2 ∧
      Near f' T n m ∧ m ∈ menuF n ∧ 0 < m) := by
  filter_upwards [(best_tendsto hf).eventually_ge_atTop (2 * T), near_menu hf] with n h1 h2
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hb : 0 < bestCount f' n := by linarith
  refine ⟨Finset.card_pos.mp ?_, fun m hm => ?_⟩
  · have := (win_card hT h1).1
    exact_mod_cast (by positivity : 0 < bestCount f' n / T).trans_le this
  · have h3 := (mem_win (by omega) hb).mp hm
    have h4 := h3.half hT
    exact ⟨h4, h3, h2 m h4, (mem_menuF.mp (h2 m h4)).1.1⟩

/-- The matrix of the Gaussian noise minus its average over the window. -/
def cenL (f' f : ℝ → ℝ) (T n M m : ℕ) : Matrix (Fin M) (Fin M) ℝ := cenA (win f' T n) (lossA f n M) m

theorem cenB_zero {κ : Type*} (I : Finset ℕ) (m : ℕ) : cenB I (fun _ => (0 : κ → ℝ)) m = 0 := by
  simp [cenB]

theorem cen_gNoise {T n M m : ℕ} (hW : ∀ k ∈ win f' T n, k ∈ menuF n) (hm : m ∈ win f' T n)
    (w : Fin M → ℝ) : cen (win f' T n) (gNoise f n M w) m = gForm (cenL f' f T n M m) 0 w := by
  rw [cenL, ← cenB_zero (win f' T n) m, gForm_cen, cen]
  congr 1
  · simp only [gNoise, hW m hm, ite_true]
  · congr 1
    exact Finset.sum_congr rfl fun k hk => by simp only [gNoise, hW k hk, ite_true]

theorem cenL_op (hf : UnitH1 f f') : ∃ q : ℝ, 0 < q ∧ ∀ T : ℕ, 2 ≤ T → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
    0 < M → (∀ m ∈ menuF n, m ∣ M) → ∀ m ∈ win f' T n, (cenL f' f T n M m).IsSymm ∧
      OpBound (cenL f' f T n M m) (q / n) := by
  obtain ⟨q, hq, hop⟩ := lossA_op hf
  refine ⟨2 * q, by positivity, fun T hT => ?_⟩
  filter_upwards [win_facts hf hT, eventually_ge_atTop 1] with n ⟨_, h⟩ hn M hM hd m hm
  have hk (k) (hk : k ∈ win f' T n) := hop hn (h k hk).2.2.2 hM (hd k (h k hk).2.2.1)
  refine ⟨cenA_symm (fun k hk' => (hk k hk').1) hm, ?_⟩
  have := opBound_cen (I := win f' T n) (A := lossA f n M) (q := q / n) (fun k hk' => (hk k hk').2) hm
  rwa [← mul_div_assoc] at this

/-- **(8)** Without the average over the window the variances are V/3 and the covariances o(V). -/
theorem cen_cov (hf : UnitH1 f f') {δ : ℝ} (hδ : 0 < δ) : ∃ T : ℕ, 2 ≤ T ∧ ∀ᶠ n : ℕ in atTop,
    ∀ M : ℕ, 0 < M → n ≤ M → (∀ m ∈ menuF n, m ∣ M) → ∀ m ∈ win f' T n,
    |gVar (cenL f' f T n M m) 0 - vol f f' n / 3| ≤ δ * vol f f' n ∧ ∀ m' ∈ win f' T n,
      (T:ℝ) ≤ |(m:ℝ) - m'| → |gCov (cenL f' f T n M m) 0 (cenL f' f T n M m') 0| ≤ δ * vol f f' n := by
  set δ₁ := min 1 (δ / 7)
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨T₀, hcov⟩ := loss_cov hf δ₁ hδ₁
  set T := max 2 T₀
  have hT2 : 2 ≤ T := le_max_left _ _
  have hTT : T₀ ≤ T := le_max_right _ _
  have hTT' : (T₀:ℝ) ≤ T := by exact_mod_cast hTT
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT2
  refine ⟨T, hT2, ?_⟩
  filter_upwards [hcov, win_facts hf hT2, vol_pos hf,
    (best_tendsto hf).eventually_ge_atTop (2 * T), (best_tendsto hf).eventually_ge_atTop
      (T * (3 * (2 * T) / δ₁))] with n hcov ⟨hne, hw⟩ hV hb1 hb2 M hM hnM hd
  set W := win f' T n
  set V := vol f f' n
  have hδ1 : δ₁ ≤ 1 := min_le_left _ _
  have hδ7 : 7 * δ₁ ≤ δ := by have := min_le_right 1 (δ / 7); simp only [δ₁]; linarith
  have hvar {m} (hm : m ∈ W) := (hcov M hM hnM m (hd m (hw m hm).2.2.1) ((hw m hm).2.1.mono hTT))
  have hfar {m m'} (hm : m ∈ W) (hm' : m' ∈ W) (h : (T:ℝ) ≤ |(m:ℝ) - m'|) :=
    (hvar hm).2 m' (hd m' (hw m' hm').2.2.1) ((hw m' hm').2.1.mono hTT) (hTT'.trans h)
  have hbd {m k} (hm : m ∈ W) (hk : k ∈ W) :
      |gCov (lossA f n M m) 0 (lossA f n M k) 0 - 2 / 3 * V| ≤ 3 * V := by
    have a1 := (abs_le.mp (hvar hm).1).2
    have a2 := (abs_le.mp (hvar hk).1).2
    have a3 := gCov_abs_le (lossA f n M m) (lossA f n M k) 0 0
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (show 0 < 2 / 3 * V by positivity)]
    nlinarith
  have hcard : 3 * V * (2 * T) / W.card ≤ δ₁ * V := by
    have h1 := (win_card hT2 hb1).1
    have h2 : 3 * (2 * T) / δ₁ ≤ W.card := by
      refine le_trans ?_ h1
      rw [le_div_iff₀ (by linarith)]; linarith
    have h3 : (0:ℝ) < W.card := by exact_mod_cast Finset.card_pos.mpr hne
    rw [div_le_iff₀ hδ₁] at h2
    rw [div_le_iff₀ h3]
    nlinarith
  have key {m m'} (hm : m ∈ W) (hm' : m' ∈ W) := gCov_cen_close (I := W) (A := lossA f n M)
    (b := fun _ => 0) (g := fun m k => gCov (lossA f n M m) 0 (lossA f n M k) 0)
    (α := fun _ => 0) (c := 0) (o := 2 / 3 * V) (ε := δ₁ * V) (B := 3 * V) (T := T) hne
    (fun m _ k _ => by simp) (by positivity) (by positivity) (fun m hm k hk => hbd hm hk)
    (fun m hm k hk h => hfar hm hk h) hm hm'
  simp only [cenB_zero] at key
  intro m hm
  refine ⟨?_, fun m' hm' h => ?_⟩
  · have h1 := abs_le.mp (key hm hm)
    have h2 := abs_le.mp (hvar hm).1
    unfold gVar at h2 ⊢
    unfold cenL
    rw [abs_le]
    constructor <;> nlinarith
  · have h1 := abs_le.mp (key hm hm')
    have h2 := abs_le.mp (hfar hm hm' h)
    unfold cenL
    rw [abs_le]
    constructor <;> nlinarith

/-- **Transfer** for the noise minus its average over a set of numbers of bins. -/
theorem cen_transfer (hf : UnitH1 f f') : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ → ℕ, ∀ᶠ n : ℕ in atTop,
    0 < M n ∧ n ≤ M n ∧ (∀ m ∈ menuF n, m ∣ M n) ∧ ∀ W : Finset ℕ, (∀ m ∈ W, m ∈ menuF n) →
    ∀ P Q : Set (ℕ → ℝ), MeasurableSet P → MeasurableSet Q → (∀ x y : ℕ → ℝ,
      (∀ m ∈ W, |x m - y m| ≤ 2 * (log n ^ 5 / n)) → x ∈ P → y ∈ Q) →
    sampleLaw f n {X | cen W (fun m => noise f m X) ∈ P} ≤
      ENNReal.ofReal (C / n) + normalLaw (Fin (M n)) {w | cen W (gNoise f n (M n) w) ∈ Q} := by
  obtain ⟨C, hC, M, htr⟩ := noise_transfer hf
  refine ⟨C, hC, M, ?_⟩
  filter_upwards [htr] with n ⟨h1, h2, h3, h⟩
  refine ⟨h1, h2, h3, fun W hW P Q hP hQ hPQ => ?_⟩
  have hc : Measurable (cen W) := Measurable.of_eval fun m => measurable_cen _ m
  exact h (cen W ⁻¹' P) (cen W ⁻¹' Q) (hc hP) (hc hQ) fun z z' hz hE =>
    hPQ _ _ (fun m hm => cen_close (fun k hk => hz k (hW k hk)) hm) hE

end OracleCount.RegularSecond.Formula
