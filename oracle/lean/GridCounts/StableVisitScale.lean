module
public import GridCounts.StableLongBridgeChord
public import GridCounts.StableScale
public import GridCounts.JumpTruncate
import Mathlib.Tactic

/-! # Parameters for a visit to a predicted crossing edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Rounding a fixed small fraction of the cell length to mesh steps
gives enough Gaussian trials while controlling the endpoint drift.
The hypotheses hold for each sufficiently large fixed microscopic
width before passing to the mesh limit.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_scale_aux {K η κ : ℝ} (hK : 0 < K) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hκ : 0 < κ) (hκ₁ : κ ≤ η/4) (hκ₂ : κ*(8*K^2) ≤ η) :
    let M := √(8*π/(η^2*κ))
    ∀ u D : ℝ, 0 < u → 0 < D →
      u ≤ κ*D → M*u ≤ D^2*√D → D^2 ≤ κ*√u →
      ∃ N : ℕ, 0 < N ∧ (N:ℝ)*u ≤ η*D ∧ √(2*π*u) ≤ 2*η*(D^2/4)*√N ∧
        (κ*√u + D^2/4)^2 ≤ η/4*u ∧ (K*√D)^2*(N*u) ≤ η/4*D^2 := by
  intro M
  have hM : 0 < M := by unfold M; positivity
  intro u D hu hD h₁ h₂ h₃
  let N := ⌈κ*D/u⌉₊
  have h₄ : κ*D ≤ (N:ℝ)*u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have h₅ : (N:ℝ)*u ≤ 2*κ*D := by
    have h₆ : (N:ℝ) < κ*D/u+1 := Nat.ceil_lt_add_one (by positivity)
    have h₇ := mul_lt_mul_of_pos_right h₆ hu
    rw [add_mul,div_mul_cancel₀ _ hu.ne'] at h₇
    linarith only [h₁,h₇]
  have hn : 0 < (N:ℝ) := pos_of_mul_pos_left ((mul_pos hκ hD).trans_le h₄) hu.le
  refine ⟨N,Nat.cast_pos.mp hn,?_,?_,?_,?_⟩
  · linarith only [h₅,mul_le_mul_of_nonneg_right hκ₁ hD.le,mul_pos hη hD]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow _ (√(N:ℝ)),sq_sqrt hn.le]
    have h₆ := pow_le_pow_left₀ (mul_nonneg hM.le hu.le) h₂ 2
    unfold M at h₆
    rw [mul_pow,sq_sqrt (by positivity),mul_pow,sq_sqrt hD.le,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₆
    apply le_of_mul_le_mul_right _ hu
    linarith only [h₆,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ η^2*D^4)]
  · have h₆ : κ*√u + D^2/4 ≤ η/2*√u := by
      linarith only [h₃,mul_le_mul_of_nonneg_right hκ₁ (sqrt_nonneg u),
        mul_nonneg hη.le (sqrt_nonneg u)]
    refine (pow_le_pow_left₀ (by positivity) h₆ 2).trans ?_
    rw [mul_pow,sq_sqrt hu.le]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hη,hη']) hu.le
  rw [mul_pow,sq_sqrt hD.le]
  linarith only [mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ K^2*D),
    mul_le_mul_of_nonneg_right hκ₂ (sq_nonneg D)]

theorem visit_scale {K η : ℝ} (hK : 0 < K) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∃ κ > (0:ℝ), ∃ M > (0:ℝ), ∀ u D : ℝ, 0 < u → 0 < D →
      u ≤ κ*D → M*u ≤ D^2*√D → D^2 ≤ κ*√u →
      ∃ N : ℕ, 0 < N ∧ (N:ℝ)*u ≤ η*D ∧ √(2*π*u) ≤ 2*η*(D^2/4)*√N ∧
        (κ*√u + D^2/4)^2 ≤ η/4*u ∧ (K*√D)^2*(N*u) ≤ η/4*D^2 := by
  let κ := min (η/4) (η/(8*K^2))
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : κ ≤ η/4 := min_le_left _ _
  have hκ₂ : κ*(8*K^2) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let M := √(8*π/(η^2*κ))
  have hM : 0 < M := by unfold M; positivity
  exact ⟨κ,hκ,M,hM,visit_scale_aux hK hη hη' hκ hκ₁ hκ₂⟩

/-- The Gaussian trials still fit at microscopic width T⁶ as the
success tolerance decreases and the endpoint allowance grows. -/
theorem visit_scale_rate {C : ℝ} (hC : 0 < C) :
    ∀ᶠ T : ℝ in atTop, ∀ K : ℝ, 0 < K → K ≤ C*T^4 →
      let η := 1/T^4
      ∃ κ > (0:ℝ), ∃ M > (0:ℝ), M ≤ (T^6)^2 ∧ ∀ u D : ℝ, 0 < u → 0 < D →
        u ≤ κ*D → M*u ≤ D^2*√D → D^2 ≤ κ*√u →
        ∃ N : ℕ, 0 < N ∧ (N:ℝ)*u ≤ η*D ∧ √(2*π*u) ≤ 2*η*(D^2/4)*√N ∧
          (κ*√u + D^2/4)^2 ≤ η/4*u ∧ (K*√D)^2*(N*u) ≤ η/4*D^2 := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (8*C^2+C),
    eventually_ge_atTop (8*π)] with T hT h₁ h₂ K hK hK'
  intro η
  have hT₁ : 1 ≤ T := by linarith only [hT]
  have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
  have hT₂ : T ≤ T^2 := le_self_pow₀ hT₁ (by decide : 2 ≠ 0)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/2 := by
    unfold η
    field_simp
    linarith only [hT,le_self_pow₀ hT₁ (by decide : 4 ≠ 0)]
  let κ := 1/T^14
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : κ ≤ η/4 := by
    unfold κ η
    field_simp
    exact hT.trans (le_self_pow₀ hT₁ (by decide : 10 ≠ 0))
  have hκ₂ : κ*(8*K^2) ≤ η := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hK.le hK' 2) (by norm_num : (0:ℝ) ≤ 8)) hκ.le).trans ?_
    unfold κ η
    rw [mul_pow]
    field_simp
    linarith only [h₁,hC,hT₂]
  let M := √(8*π/(η^2*κ))
  have hM : 0 < M := by unfold M; positivity
  refine ⟨κ,hκ,M,hM,?_,visit_scale_aux hK hη hη' hκ hκ₁ hκ₂⟩
  unfold M η κ
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _,?_⟩
  field_simp
  exact h₂.trans hT₂

theorem visit_scale_mesh_rate {κ M B : ℝ} (hκ : 0 < κ) (hM : 0 < M)
    (hB : 1 ≤ B) (hm : M ≤ B^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (⌈(B/t^2)/u⌉₊ : ℝ)*u
      B/t^2 ≤ D ∧ D ≤ 2*(B/t^2) ∧ u ≤ κ*D ∧ M*u ≤ D^2*√D ∧ D^2 ≤ κ*√u := by
  have hB₀ : 0 < B := pos_of_mul_pos_left
    (by simpa [sq] using hM.trans_le hm : 0 < B*B) (zero_le_one.trans hB)
  filter_upwards [self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (1/κ),
    stable_large_scale.eventually_ge_atTop (16*B^4/κ^2)] with u hu ht ht' ht''
  change 0 < u at hu
  intro t D
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have ht₃ : t ≤ t^3 := le_self_pow₀ ht (by decide : 3 ≠ 0)
  have he : u = 1/t^5 := (eq_div_iff (by positivity)).mpr (jump_units hu rfl).1
  have hu' : u ≤ B/t^2 := by
    rw [he]
    field_simp
    exact one_le_mul_of_one_le_of_one_le (ht.trans ht₃) hB
  have hd : B/t^2 ≤ D := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have hd' : D ≤ 2*(B/t^2) := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ (B/t^2)/u)) hu
    rw [add_mul,div_mul_cancel₀ _ hu.ne'] at h
    unfold D
    linarith only [hu',h]
  refine ⟨hd,hd',?_,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hκ.le)
    rw [he]
    field_simp
    have h₁ : 1 ≤ t^3*κ := (div_le_iff₀ hκ).mp (ht'.trans ht₃)
    linarith only [one_le_mul_of_one_le_of_one_le h₁ hB]
  · refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2)
      (sqrt_le_sqrt hd) (sqrt_nonneg _) (sq_nonneg _))
    rw [he,sqrt_div hB₀.le,sqrt_sq ht₀.le]
    field_simp
    exact hm.trans (le_mul_of_one_le_right (sq_nonneg B) (by simpa using sqrt_le_sqrt hB))
  refine (pow_le_pow_left₀ ((by positivity : 0 ≤ B/t^2).trans hd) hd' 2).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow κ,sq_sqrt hu.le,he]
  field_simp
  have h₁ : 16*B^4 ≤ t^3*κ^2 := (div_le_iff₀ (by positivity)).mp (ht''.trans ht₃)
  linarith only [h₁]

theorem visit_scale_mesh {κ M : ℝ} (hκ : 0 < κ) (hM : 0 < M) :
    ∃ B₀ > (0:ℝ), ∀ B ≥ B₀, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (⌈(B/t^2)/u⌉₊ : ℝ)*u
      B/t^2 ≤ D ∧ D ≤ 2*(B/t^2) ∧ u ≤ κ*D ∧ M*u ≤ D^2*√D ∧ D^2 ≤ κ*√u := by
  refine ⟨max 1 M,by positivity,?_⟩
  intro B hB
  obtain ⟨hB₁,hB₂⟩ := max_le_iff.mp hB
  exact visit_scale_mesh_rate hκ hM hB₁
    (hB₂.trans (le_self_pow₀ hB₁ (by decide : 2 ≠ 0)))

end OracleCount.GridCone
