module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Physical prices for the sample common knot

For oracle/notes/ratio-one-general.md, §1 and §3, Lemma 1. The price in
units of integrated squared error is the price in natural units divided
by n. After normalization its absolute value divided by the trial mesh
is bounded by a constant times (G/T)^(-1/5).
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def samplePrice (n : ℕ) (T G β : ℝ) : ℝ :=
  β * (G/T)^(-(6:ℝ)/5) / (n:ℝ)

theorem sample_prices {T G : ℕ → ℝ} {m M δ β₀ : ℝ}
    (hcube : ∀ᶠ n : ℕ in atTop, T n ^ 3 = (n:ℝ))
    (hT : ∀ᶠ n : ℕ in atTop, 0 < T n) (hG : ∀ᶠ n : ℕ in atTop, 0 < G n)
    (hlim : Tendsto (fun n => G n/T n) atTop atTop)
    (hm : 0 < m) (hM : 0 < M) (hδ : 0 < δ) (hβ₀ : 0 ≤ β₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {σ y h β : ℝ}, δ ≤ |σ| → m ≤ y → y ≤ M → 0 < h →
      (n:ℝ)*h^3*σ^2 = y → |β| ≤ β₀ →
      -((1/G n)/h/10^13) ≤ (n:ℝ)/y * samplePrice n (T n) (G n) β ∧
      (n:ℝ)/y * samplePrice n (T n) (G n) β ≤ 1/10^26 := by
  let H := 1 + M/δ^2
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' : 0 < H := by unfold H; positivity
  have hsmall : Tendsto (fun n => β₀/m * H * (G n/T n)^(-(1/5:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp hlim).const_mul (β₀/m * H)
  filter_upwards [hcube,hT,hG,hlim.eventually (eventually_ge_atTop 1),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10^26))]
    with n he ht hg hratio hbound σ y h β hs hy hy' hh hscale hβ
  have hn : 0 < (n:ℝ) := he ▸ pow_pos ht 3
  have hy₀ := hm.trans_le hy
  have hunits : T n*h ≤ H := by
    have hσ : δ^2 ≤ σ^2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ])
    have he' : (T n*h)^3 * δ^2 ≤ M := by
      rw [mul_pow,he]
      exact (mul_le_mul_of_nonneg_left hσ (by positivity)).trans (hscale.trans_le hy')
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hH'.le
    exact ((le_div_iff₀ (by positivity : 0 < δ^2)).mpr he').trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hH (by decide)))
  let p := |β|/y * (G n/T n)^(-(1/5:ℝ))
  have hp : 0 ≤ p := by unfold p; positivity
  have hlow : p * H ≤ 1/10^26 := by
    unfold p
    rw [mul_right_comm]
    apply le_trans _ hbound.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div₀ hβ₀ hβ hm hy) hH'.le) (by positivity)
  have habs : |(n:ℝ)/y * samplePrice n (T n) (G n) β| = p / (G n/T n) := by
    unfold samplePrice p
    rw [show -(6:ℝ)/5 = -(1/5:ℝ)-1 by norm_num,Real.rpow_sub_one (div_pos hg ht).ne',
      abs_mul,abs_of_pos (div_pos hn hy₀),abs_div,abs_mul,abs_of_pos (by positivity :
        0 < (G n/T n)^(-(1/5:ℝ))/(G n/T n)),abs_of_pos hn]
    field_simp
  constructor
  · apply (abs_le.mp (show |(n:ℝ)/y * samplePrice n (T n) (G n) β| ≤ (1/G n)/h/10^13 from ?_)).1
    rw [habs,div_div,div_div,← mul_assoc (G n) h,le_div_iff₀ (by positivity),← mul_assoc,
      show G n*h = (G n/T n)*(T n*h) by field_simp,
      ← mul_assoc,div_mul_cancel₀ _ (div_pos hg ht).ne']
    linarith only [(mul_le_mul_of_nonneg_left hunits hp).trans hlow]
  · apply le_trans (le_abs_self _)
    rw [habs]
    exact (div_le_self hp hratio).trans ((le_mul_of_one_le_right hp hH).trans hlow)

end OracleCount.GridCone
