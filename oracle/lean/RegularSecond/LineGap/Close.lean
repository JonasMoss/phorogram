module

public import RegularSecond.LineGap.Cum

/-! # From a grid to a mesh grid and from the counts to the normal vector

A deterministic comparison: `alive` for a grid G and observations y against $\sum_kJ_k^2$ for a mesh
grid near G and a sequence H near the centred partial sums. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f f' g g' : ℝ → ℝ} {N M n : ℕ} {h a h₀ a₀ F : ℝ} {y : Fin N → ℝ} {j : ℤ}

/-- The mesh grid (h₀,a₀) is within η of (h,a) at the edges lo,...,hi, which cover [-1,2]. -/
structure Nearby (η : ℝ) (lo hi : ℤ) (h a h₀ a₀ : ℝ) : Prop where
  low : a₀ + lo * h₀ ≤ -1
  high : 2 ≤ a₀ + hi * h₀
  near : ∀ k ∈ Finset.Icc lo hi, |(a + k * h) - (a₀ + k * h₀)| ≤ η

theorem dev_close (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hM : 0 < M) (hh : 0 < h)
    (hm : OnMesh M h₀ a₀) (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) {η d : ℝ} (hsep : Apart η y) {H : ℕ → ℝ}
    (hH : ∀ t, |ecum g M y t - H t| ≤ d) {lo hi : ℤ} (hnb : Nearby η lo hi h a h₀ a₀) {k : ℤ}
    (hk : k ∈ Finset.Ico lo hi) :
    |dev g h a y k - jump M h₀ a₀ H k| ≤ 2 * (d + (1 + N * (F * η))) := by
  obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
  have key (l : ℤ) (hl : l ∈ Finset.Icc lo hi) :
      |cum g y (a + l * h) - H (tk M (a₀ + l * h₀))| ≤ d + (1 + N * (F * η)) := by
    obtain ⟨z, hz⟩ := hm l
    have h1 := cum_near hg hF hsep (hnb.near l hl)
    have h2 := hH (tk M (a₀ + l * h₀))
    rw [hz, ecum_tk hg hM hy, ← hz] at h2
    calc _ = |(cum g y (a + l * h) - cum g y (a₀ + l * h₀)) +
          (cum g y (a₀ + l * h₀) - H (tk M (a₀ + l * h₀)))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have h1 := key k (Finset.mem_Icc.2 ⟨k1, k2.le⟩)
  have h2 := key (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  push_cast at h2
  rw [dev_cum hg hh, jump]
  calc _ = |(cum g y (a + (k + 1) * h) - H (tk M (a₀ + (k + 1) * h₀))) -
        (cum g y (a + k * h) - H (tk M (a₀ + k * h₀)))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

theorem dev_zero (hg : UnitH1 g g') (hh : 0 < h) (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) {k : ℤ}
    (hk : a + (k + 1) * h ≤ 0 ∨ 1 ≤ a + k * h) : dev g h a y k = 0 := by
  have hle : a + k * h ≤ a + (k + 1) * h := by linarith
  rw [dev_cum hg hh]
  rcases hk with h1 | h1
  · rw [cum_low hg hy h1, cum_low hg hy (hle.trans h1), sub_zero]
  · rw [cum_high hg hy h1, cum_high hg hy (h1.trans hle), sub_zero]

theorem dev_out (hg : UnitH1 g g') (hh : 0 < h) (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) {η : ℝ} (hη : η ≤ 1)
    {lo hi : ℤ} (hlh : lo ≤ hi) (hnb : Nearby η lo hi h a h₀ a₀) {k : ℤ} (hk : k ∉ Finset.Ico lo hi) :
    dev g h a y k = 0 := by
  have h1 := abs_le.1 (hnb.near lo (Finset.mem_Icc.2 ⟨le_rfl, hlh⟩))
  have h2 := abs_le.1 (hnb.near hi (Finset.mem_Icc.2 ⟨hlh, le_rfl⟩))
  refine dev_zero hg hh hy ?_
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  rcases hk with hk | hk
  · left
    have : (k:ℝ) + 1 ≤ lo := by exact_mod_cast hk
    have : ((k:ℝ) + 1) * h ≤ lo * h := by gcongr
    linarith [hnb.low, h1.2]
  · right
    have : (hi:ℝ) ≤ k := by exact_mod_cast hk
    have : (hi:ℝ) * h ≤ k * h := by gcongr
    linarith [hnb.high, h2.1]

theorem mass_cdf (hg : UnitH1 g g') (hh : 0 < h) (k : ℤ) :
    mass g h a k = (∫ t in Iic (a + (k + 1) * h), g t) - ∫ t in Iic (a + k * h), g t := by
  rw [intervalIntegral.integral_Iic_sub_Iic hg.integrable.integrableOn hg.integrable.integrableOn,
    intervalIntegral.integral_of_le (by linarith)]; rfl

theorem cdf_near (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) {η x x' : ℝ} (hx : |x - x'| ≤ η) :
    |(∫ t in Iic x, g t) - ∫ t in Iic x', g t| ≤ F * η := by
  have hF0 : 0 ≤ F := (hg.nonneg 0).trans (hF 0)
  rw [intervalIntegral.integral_Iic_sub_Iic hg.integrable.integrableOn hg.integrable.integrableOn]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x') (b := x) (f := g) (C := F)
    fun t _ => by rw [Real.norm_of_nonneg (hg.nonneg t)]; exact hF t
  exact this.trans (by gcongr)

theorem mass_close (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hh : 0 < h) (hh₀ : 0 < h₀) {η : ℝ}
    {lo hi : ℤ} (hnb : Nearby η lo hi h a h₀ a₀) {k : ℤ} (hk : k ∈ Finset.Ico lo hi) :
    |mass g h a k - mass g h₀ a₀ k| ≤ 2 * (F * η) := by
  obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
  have h1 := cdf_near hg hF (hnb.near k (Finset.mem_Icc.2 ⟨k1, k2.le⟩))
  have h2 := hnb.near (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  push_cast at h2
  have h3 := cdf_near hg hF h2
  rw [mass_cdf hg hh, mass_cdf hg hh₀]
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

theorem mass_sum (hg : UnitH1 g g') (hh : 0 < h) (W : Finset ℤ) : ∑ k ∈ W, mass g h a k ≤ 1 := by
  have h1 := hasSum_mass (a := a) hh hg.integrable
  have h2 : ∫ x, g x = 1 := by rw [hg.integral_eq fun _ h => h, hg.mass]
  rw [h2] at h1
  exact sum_le_hasSum W (fun k _ => mass_nonneg hg.nonneg k) h1

/-- The comparison of the sums. -/
theorem sum_close {W : Finset ℤ} {U q q₀ D J : ℤ → ℝ} {L r ω δ Λ Λ' B : ℝ} (hL : (W.card : ℝ) ≤ L)
    (hδ : 0 ≤ δ) (hω : 0 ≤ ω) (hΛ : 0 ≤ Λ) (h1 : ∀ k ∈ W, |D k - J k| ≤ δ)
    (h2 : ∀ k ∈ W, |q k - q₀ k| ≤ ω) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k ∈ W, q k ≤ 1)
    (h3 : ∀ k ∈ W, |J k| ≤ Λ) (h4 : |∑ k ∈ W, q₀ k * J k| ≤ Λ') (h5 : |∑ k ∈ W, U k * D k| ≤ B) :
    |∑ k ∈ W, (2 * (U k + r * q k) * D k + D k ^ 2) - ∑ k ∈ W, J k ^ 2| ≤
      2 * B + 2 * (|r| * (Λ' + L * (ω * Λ) + δ)) + L * (2 * Λ * δ + δ ^ 2) := by
  have e : ∑ k ∈ W, (2 * (U k + r * q k) * D k + D k ^ 2) - ∑ k ∈ W, J k ^ 2 =
      2 * ∑ k ∈ W, U k * D k + 2 * (r * (∑ k ∈ W, q₀ k * J k + ∑ k ∈ W, (q k - q₀ k) * J k +
        ∑ k ∈ W, q k * (D k - J k))) + ∑ k ∈ W, (2 * J k * (D k - J k) + (D k - J k) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcard {b : ℝ} (hb : 0 ≤ b) : (W.card : ℝ) * b ≤ L * b := mul_le_mul_of_nonneg_right hL hb
  have a1 : |∑ k ∈ W, (q k - q₀ k) * J k| ≤ L * (ω * Λ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ω * Λ)
      fun k hk => ?_).trans ((nsmul_eq_mul _ _).le.trans (hcard (by positivity))))
    rw [abs_mul]; exact mul_le_mul (h2 k hk) (h3 k hk) (abs_nonneg _) hω
  have a2 : |∑ k ∈ W, q k * (D k - J k)| ≤ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ W, q k * δ := Finset.sum_le_sum fun k hk => by
            rw [abs_mul, abs_of_nonneg (hq0 k)]; exact mul_le_mul_of_nonneg_left (h1 k hk) (hq0 k)
      _ = (∑ k ∈ W, q k) * δ := by rw [Finset.sum_mul]
      _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  have a3 : |∑ k ∈ W, (2 * J k * (D k - J k) + (D k - J k) ^ 2)| ≤ L * (2 * Λ * δ + δ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * Λ * δ + δ ^ 2)
      fun k hk => ?_).trans ((nsmul_eq_mul _ _).le.trans (hcard (by positivity))))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_pow]
    have := h1 k hk
    have := h3 k hk
    gcongr
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) a3)
  · rw [abs_mul, abs_two]; gcongr
  · rw [abs_mul, abs_two, abs_mul]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h4 a1)) a2)

/-- What is asked of the partial sums H at the mesh grid (h₀,a₀). -/
structure Tame (g : ℝ → ℝ) (M : ℕ) (W : Finset ℤ) (Λ Λ' h₀ a₀ : ℝ) (H : ℕ → ℝ) : Prop where
  each : ∀ k ∈ W, |jump M h₀ a₀ H k| ≤ Λ
  sum : |∑ k ∈ W, mass g h₀ a₀ k * jump M h₀ a₀ H k| ≤ Λ'

theorem alive_close (hf : WeakDensity f) {Z : Fin n → ℝ}
    (hg : UnitH1 (bar f j (pj f j)) g')
    (hF : ∀ x, bar f j (pj f j) x ≤ F) (hM : 0 < M) (hh : 0 < h) (hh₀ : 0 < h₀)
    (hm : OnMesh M h₀ a₀) {y : Fin (num j Z) → ℝ} (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) {η d u : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hsep : Apart η y) {H : ℕ → ℝ}
    (hH : ∀ t, |ecum (bar f j (pj f j)) M y t - H t| ≤ d) {lo hi : ℤ} (hlh : lo ≤ hi)
    (hnb : Nearby η lo hi h (a - j) h₀ a₀) (hu : EndsGood f j h u Z) {Λ Λ' L : ℝ} (hΛ : 0 ≤ Λ)
    (hL : ((Finset.Ico lo hi).card : ℝ) ≤ L)
    (ht : Tame (bar f j (pj f j)) M (Finset.Ico lo hi) Λ Λ' h₀ a₀ H) {δ : ℝ}
    (hδ : 2 * (d + (1 + num j Z * (F * η))) ≤ δ) :
    (∀ k ∉ Finset.Ico lo hi, dev (bar f j (pj f j)) h (a - j) y k = 0) ∧
    |alive f j h a Z (Finset.Ico lo hi) y - ∑ k ∈ Finset.Ico lo hi, jump M h₀ a₀ H k ^ 2| ≤
      2 * (4 * u * (Λ + δ)) + 2 * (|excess f j Z| * (Λ' + L * (2 * (F * η) * Λ) + δ)) +
        L * (2 * Λ * δ + δ ^ 2) := by
  have hF0 : 0 ≤ F := (hg.nonneg 0).trans (hF 0)
  have hd : 0 ≤ d := (abs_nonneg _).trans (hH 0)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have h1 (k) (hk : k ∈ Finset.Ico lo hi) := (dev_close hg hF hM hh hm hy hsep hH hnb hk).trans hδ
  have h0 := fun k (hk : k ∉ Finset.Ico lo hi) => dev_out hg hh hy hη1 hlh hnb hk
  refine ⟨h0, ?_⟩
  refine sum_close hL hδ0 (by positivity) hΛ h1
    (fun k hk => mass_close hg hF hh hh₀ hnb hk) (fun k => mass_nonneg hg.nonneg k)
    (mass_sum hg hh _) ht.each ht.sum ?_
  refine outer_sum hf hh hu (by positivity) (fun k => ?_) (fun k hk => ?_) _
  · by_cases hk : k ∈ Finset.Ico lo hi
    · have h2 := h1 k hk
      have h3 := ht.each k hk
      rw [abs_le] at h2 h3 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · rw [h0 k hk, abs_zero]; positivity
  · refine dev_zero hg hh hy ?_
    rcases hk with hk | hk
    · left; linarith
    · right; linarith

end OracleCount.RegularSecond.LineGap
