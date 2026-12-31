module
public import GridCounts.StableTollTrimPath
import Mathlib.Tactic

/-! # Bounding both ends omitted from the cut sum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The loss is the sum of the two endpoint errors in the averaged savings.
All intermediate cut charges are counted at their full value.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}
variable {R u t h ε q ρ η μ c L : ℝ}

theorem toll_band_budget (ht : 0 < t) (hB : 0 < B) (hη : 0 < η)
    (hε : 0 < ε) (hh : 0 < h) (hu : 0 < u)
    (hj : (j:ℝ) ≤ B*t) (hN : η*t ≤ (N:ℝ)) (hm : (m:ℝ) ≤ 2*μ*t)
    (hμ : μ ≤ ε*η/(64*B)) {G : ℝ} (hg : G ≤ B*(2*h)*u)
    (hρ : ρ = ε*η/(8*(η+B))) :
    2*((N+j:ℝ)*(ρ*h*u)+2*m*G)/N ≤ ε*h*u/2 := by
  have hn := (mul_pos hη ht).trans_le hN
  have h₁ : (N+j:ℝ)*(ρ*h*u) ≤ N*(ε*h*u)/8 := by
    have ha : η*((N:ℝ)+j) ≤ (N:ℝ)*(η+B) := by
      linarith only [mul_le_mul_of_nonneg_left hj hη.le,mul_le_mul_of_nonneg_left hN hB.le]
    rw [hρ]
    field_simp
    linarith only [ha]
  have h₂ : (2:ℝ)*m*G ≤ N*(ε*h*u)/8 := by
    have h₃ : 32*m*B ≤ (N:ℝ)*ε := by
      have hm' := (le_div_iff₀ (by positivity : 0 < 64*B)).mp hμ
      linarith only [mul_le_mul_of_nonneg_right hm hB.le,
        mul_le_mul_of_nonneg_right hm' ht.le,mul_le_mul_of_nonneg_right hN hε.le]
    refine (mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 2*m by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ h*u by positivity)]
  apply (div_le_iff₀ hn).mpr
  linarith only [h₁,h₂]

theorem Route.toll_band_bound (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (hK : 0 < K) (hKN : K ≤ N) :
    0 ≤ tollBand j N (tollData S W x v) K N ∧
    tollBand j N (tollData S W x v) K N ≤ tollGain S 0 x (fee W id v) j := by
  constructor
  · exact sum_nonneg fun i _ => div_nonneg
      (mul_nonneg zero_le_two (hx.toll_splits_nonneg hs _ _ _ _)) (by positivity)
  rw [tollBand.eq (hx.toll_diag W v) hK hKN le_rfl]
  exact (sub_le_self _ (hx.toll_average_nonneg hs _ _ _ _)).trans
    (hx.toll_average_le hs (hK.trans_le hKN) le_rfl W v)

theorem Route.toll_band_loss (hx : Route S 0 r x j)
    (hw : tollTrim j N m (tollData S W x v) (tollGain S 0 x (fee W id v)) P)
    (hshort : tollShort S W x j K v e)
    (hm : m ≤ N) (hK : 0 < K) (hKN : K ≤ N) (he : 0 ≤ e)
    (hs : (S ∩ Icc 0 r).Finite) :
    let G := tollGain S 0 x (fee W id v) j
    G - tollBand j N (tollData S W x v) K N ≤
      2*((N+j:ℝ)*P+2*m*G)/N + 4*(e*|v|) := by
  intro G
  have hh := hw.average hm (hK.trans_le hKN)
    (by rw [hx.toll_gain_zero]; simpa using hx.toll_gain_nonneg hs (le_refl j) (fee W id v))
  rw [hx.toll_gain_zero,sub_zero] at hh
  rw [tollBand.eq (hx.toll_diag W v) hK hKN le_rfl]
  unfold G
  linarith only [hh,hshort.average hx he hK N]

end OracleCount.GridCone
