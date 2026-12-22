module

public import Count.BufferParams

/-! Parameters for the lower bound, chosen before the sample size,
grid resolution and optimization tolerance. -/

noncomputable section
@[expose] public section
namespace OracleCount

structure LowerScale (n G : ℕ) (T ε d ρ β κ : ℝ) : Prop where
  size : 0 < n
  grid : 0 < G
  time : 0 < T
  cube : (n:ℝ) = T^3
  intensity : 1 ≤ (n:ℝ)*(d/T)
  fine : 2*T/(G:ℝ) ≤ ρ/2
  tol : (n:ℝ)*ε ≤ d^3
  beta : 0 < β
  split : 0 < κ
  gain : 2 * κ ≤ β ^ 2 / 72
  margin : 4 * (κ / n ^ 2) ≤ β / n
  mesh : 3 / (G : ℝ) ≤ κ / n ^ 2
  error : ε < β * κ / (6 * n ^ 3)

/-- A grid with at least D n² cells and an objective tolerance of at most
a/n³ suffice once the physical scale T passes a fixed threshold. -/
theorem lower_scale {d ρ β : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hβ : 0 < β) :
    ∃ D a κ N : ℝ, 0 < D ∧ 0 < a ∧ 0 < κ ∧ ∀ (n G : ℕ) (T ε : ℝ),
      N ≤ T → (n:ℝ) = T^3 → D*(n:ℝ)^2 ≤ G → ε ≤ a/(n:ℝ)^3 →
      LowerScale n G T ε d ρ β κ := by
  let κ := min (β^2/144) (β/4)
  let D := max (3/κ) (4/ρ)
  let a := min (β*κ/12) (d^3)
  have hκ : 0 < κ := by unfold κ; positivity
  have hD : 0 < D := by unfold D; positivity
  have ha : 0 < a := by unfold a; positivity
  refine ⟨D, a, κ, max 1 (1/d), hD, ha, hκ, ?_⟩
  intro n G T ε ht hn hg he
  obtain ⟨h1, h2⟩ := max_le_iff.mp ht
  have hT := zero_lt_one.trans_le h1
  have hn1 : 1 ≤ (n:ℝ) := hn.symm ▸ one_le_pow₀ h1
  have hn0 := zero_lt_one.trans_le hn1
  have hg0 : 0 < (G:ℝ) := lt_of_lt_of_le (by positivity) hg
  have hT2 : T ≤ T^2 := by nlinarith only [h1]
  have hTn : T ≤ (n:ℝ)^2 := by
    calc
      _ ≤ (n:ℝ) := by rw [hn, pow_succ]; exact le_mul_of_one_le_left hT.le (one_le_pow₀ h1)
      _ ≤ _ := by nlinarith only [hn1]
  refine ⟨by exact_mod_cast hn0, by exact_mod_cast hg0, hT, hn,
    ?_, ?_, ?_, hβ, hκ, ?_, ?_, ?_, ?_⟩
  · rw [hn, show T^3 * (d/T) = T^2*d by field_simp]
    exact (div_le_iff₀ hd).mp (h2.trans hT2)
  · have h : (4/ρ)*T ≤ G :=
      (mul_le_mul (le_max_right _ _) hTn hT.le hD.le).trans hg
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ] at h
    rw [div_le_div_iff₀ hg0 (by norm_num : (0:ℝ) < 2)]
    linarith only [h]
  · calc
      _ ≤ (n:ℝ) * (a / n^3) := mul_le_mul_of_nonneg_left he hn0.le
      _ = a / n^2 := by field_simp
      _ ≤ a := div_le_self ha.le (one_le_pow₀ hn1)
      _ ≤ _ := min_le_right _ _
  · linarith only [show κ ≤ β^2/144 from min_le_left _ _]
  · have h : 4 * κ ≤ β * (n:ℝ) :=
      (show 4 * κ ≤ β by linarith only [show κ ≤ β/4 from min_le_right _ _]).trans
        (le_mul_of_one_le_right hβ.le hn1)
    field_simp
    linarith only [h]
  · have h : (3/κ)*(n:ℝ)^2 ≤ G :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans hg
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ] at h
    rw [div_le_div_iff₀ hg0 (by positivity : 0 < (n:ℝ)^2)]
    exact h.trans_eq (mul_comm _ _)
  · apply he.trans_lt
    have h : a < β*κ/6 := (min_le_left _ _).trans_lt
      (by linarith only [mul_pos hβ hκ] : β*κ/12 < β*κ/6)
    rw [← div_div]
    exact div_lt_div_of_pos_right h (by positivity)

end OracleCount
