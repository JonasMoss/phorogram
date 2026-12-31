module
public import GridCounts.StableRevealDeep
import Mathlib.Tactic

/-! # Many trials inside a narrow cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the signed crossing margin after the physical cell width. The
number of trials is proportional to D/u while the reward radius uses
Q², with Q a larger fixed multiple of the microscopic scale.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

private theorem reveal_scale_aux {K η κ : ℝ} (hK : 0 < K) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hκ : 0 < κ) (hκ₁ : κ ≤ η/4) (hκ₂ : κ*(8*K^2) ≤ η) :
    let M := √(8*π/(η^2*κ))
    ∀ u D Q : ℝ, 0 < u → 0 < D → 0 < Q →
      u ≤ κ*D → M*u ≤ Q^2*√D → Q^2 ≤ κ*√u →
      ∃ N : ℕ, 0 < N ∧ (N:ℝ)*u ≤ η*D ∧ √(2*π*u) ≤ 2*η*(Q^2/4)*√N ∧
        (κ*√u + Q^2/4)^2 ≤ η/4*u ∧ (K*√D)^2*(N*u) ≤ η/4*D^2 := by
  intro M
  have hM : 0 < M := by unfold M; positivity
  intro u D Q hu hD hQ h₁ h₂ h₃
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
    linarith only [h₆,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ η^2*Q^4)]
  · have h₆ : κ*√u + Q^2/4 ≤ η/2*√u := by
      linarith only [h₃,mul_le_mul_of_nonneg_right hκ₁ (sqrt_nonneg u),
        mul_nonneg hη.le (sqrt_nonneg u)]
    refine (pow_le_pow_left₀ (by positivity) h₆ 2).trans ?_
    rw [mul_pow,sq_sqrt hu.le]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hη,hη']) hu.le
  rw [mul_pow,sq_sqrt hD.le]
  linarith only [mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ K^2*D),
    mul_le_mul_of_nonneg_right hκ₂ (sq_nonneg D)]

theorem reveal_scale {K d δ : ℝ} (hK : 0 < K) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hd : 0 < d) (hδ : 0 < δ) :
    ∃ κ > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let Q := M/t^2
      ∀ D : ℝ, d/t^2 ≤ D → D ≤ 2*(d/t^2) →
        u ≤ D ∧ D ≤ δ ∧ 2*D ≤ Q ∧ (∀ β : ℝ, |β| ≤ 1 → linePrice u β ≤ Q^3/4) ∧
        ∃ N : ℕ, 0 < N ∧ (N:ℝ)*u ≤ η*D ∧ √(2*π*u) ≤ 2*η*(Q^2/4)*√N ∧
          (κ*√u + Q^2/4)^2 ≤ η/4*u ∧ (K*√D)^2*(N*u) ≤ η/4*D^2 := by
  let κ := min (η/4) (η/(8*K^2))
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : κ ≤ η/4 := min_le_left _ _
  have hκ₂ : κ*(8*K^2) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let C := √(8*π/(η^2*κ))
  let M := max 2 (max (4*d) (√(C/√d)))
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨hM₂,hM₄,hM₅⟩ : 2 ≤ M ∧ 4*d ≤ M ∧ √(C/√d) ≤ M :=
    ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩
  refine ⟨κ,hκ,M,hM,?_⟩
  filter_upwards [self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop 1,
      stable_large_scale.eventually_ge_atTop (1/(κ*d)),
      stable_large_scale.eventually_ge_atTop (2*d/δ),
      stable_large_scale.eventually_ge_atTop (M^4/κ^2)]
    with u hu ht ht₁ ht₂ ht₃ t Q D hD hD'
  change 0 < u at hu
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have ht' : t ≤ t^3 := le_self_pow₀ ht (by decide : 3 ≠ 0)
  have he : u = 1/t^5 := (eq_div_iff (by positivity)).mpr (jump_units hu rfl).1
  have hD₀ := lt_of_lt_of_le (by positivity) hD
  have hQ : 0 < Q := by unfold Q; positivity
  have h₁ : u ≤ κ*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD hκ.le)
    rw [he]
    field_simp
    linarith only [(div_le_iff₀ (by positivity : 0 < κ*d)).mp (ht₁.trans ht')]
  refine ⟨h₁.trans (mul_le_of_le_one_left hD₀.le (by linarith)),?_,?_,?_,?_⟩
  · have ht'' : t ≤ t^2 := le_self_pow₀ ht (by decide : 2 ≠ 0)
    refine hD'.trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [(div_le_iff₀ hδ).mp (ht₂.trans ht'')])
  · unfold Q
    refine (mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro β hβ
    have hw : (u^3)^((2:ℝ)/5) = 1/t^6 := by
      obtain ⟨h₅,h₆,_⟩ := jump_units hu (show t = _ from rfl)
      apply (eq_div_iff (by positivity)).mpr
      rw [← h₆] at h₅
      convert h₅ using 1
      ring
    rw [linePrice,hw]
    refine (mul_le_mul_of_nonneg_right ((le_abs_self β).trans hβ) (by positivity : 0 ≤ 1/t^6)).trans ?_
    unfold Q
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hM₂ 3]
  refine reveal_scale_aux hK hη hη' hκ hκ₁ hκ₂ u D Q hu hD₀ hQ h₁ ?_ ?_
  · change C*u ≤ Q^2*√D
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hD) (sq_nonneg Q))
    rw [he,sqrt_div hd.le,sqrt_sq ht₀.le]
    unfold Q
    field_simp
    exact (div_le_iff₀ (by positivity : 0 < √d)).mp ((sqrt_le_iff.mp hM₅).2)
  apply le_of_sq_le_sq _ (by positivity)
  unfold Q
  rw [mul_pow κ,sq_sqrt hu.le,he]
  field_simp
  linarith only [(div_le_iff₀ (sq_pos_of_pos hκ)).mp (ht₃.trans ht')]

end OracleCount.GridCone
