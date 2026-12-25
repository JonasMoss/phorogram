module

public import TameBins.EnvelopeScales
public import TameBins.EnvelopeCells
import Mathlib.Tactic

/-!
# The envelope for problems of every length

Proof of `EnvelopeNear` and `EnvelopeAny`. A window of a length ℓ ≥ b/T is divided into K cells of
lengths between b/T and 2b/T. Each cell has a bound of the order T with all moments, and the sum of
the bounds plus K is a bound for the window (`card_cells`). A window with nℓ < 1/lo has at most as
many bins as observations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount OracleCount.CLT OracleCount.GeneralPilot OracleCount.AlmostSure

/-- **The envelope for problems of every length**, for near-best partitions. -/
theorem envelopeNear : EnvelopeNear := by
  intro lo hi Λ ε hlo hε
  set b := max 1 (1/lo) with hb
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0 : 0 < b := by linarith
  have hlb : 1 ≤ lo*b := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1 (1/lo)) hlo.le
    rwa [mul_one_div_cancel hlo.ne'] at this
  obtain ⟨A, hA, hcell⟩ := exists_cell_bound hi Λ (κ := 8*b^3) hlo hε
  obtain ⟨B, hB, hcount⟩ := count_window (hi := hi) (show 0 ≤ |hi|/lo by positivity)
  set C : ℕ → ℝ := fun q => 1 + |hi| * B (q-1) with hC
  set L : ℕ → ℝ := fun q => 2^(q-1)*(√(2*b)^q * A q + 1) with hL
  have hC0 (q) : 0 ≤ C q := by have := hB (q-1); positivity
  have hL0 (q) : 0 ≤ L q := by have := hA q; positivity
  refine ⟨fun q => C q + A q + L q, fun f hbd hf hd n T hT hn x z hx hxz hz => ?_⟩
  have := hd.prob
  have hT0 : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  set ℓ := z-x with hℓ
  have hℓ0 : 0 ≤ ℓ := sub_nonneg.mpr hxz
  have hs0 : 0 ≤ size T ℓ := by unfold size; positivity
  have hN0 : 0 ≤ n*ℓ := by positivity
  have hw (q) (U V : ℝ) (hU : 0 ≤ U) (hUV : U ≤ C q + A q + L q) (hV : 0 ≤ V)
      (h : V ≤ size T ℓ ^ q) : V*U ≤ (C q + A q + L q)*(n*ℓ + size T ℓ ^ q) := by
    rw [mul_comm V]
    exact mul_le_mul hUV (h.trans (le_add_of_nonneg_left hN0)) hV (hU.trans hUV)
  rcases lt_or_ge (lo*(n*ℓ)) 1 with h1 | h1
  · -- few observations
    have h2 : (n:ℝ)*(hi*ℓ) ≤ |hi| * (n*ℓ) := by
      calc _ = hi*(n*ℓ) := by ring
        _ ≤ _ := by gcongr; exact le_abs_self hi
    have h3 : (n:ℝ)*(hi*ℓ) ≤ |hi|/lo := by
      refine h2.trans ?_
      rw [le_div_iff₀ hlo]
      calc |hi| * (n*ℓ)*lo = |hi| * (lo*(n*ℓ)) := by ring
        _ ≤ |hi| * 1 := by gcongr
        _ = _ := mul_one _
    refine ⟨_, (hcount f lo Λ hbd hf hd n x z hx hxz hz h3).weaken fun q => ?_,
      ae_of_all _ fun w a c h4 _ h6 P hP =>
        Nat.cast_le.mpr (card_window hP.part h4 h6 Ico_subset_Icc_self w)⟩
    have h4 : C q*(n*ℓ + size T ℓ ^ q) ≤ (C q + A q + L q)*(n*ℓ + size T ℓ ^ q) := by
      have := hA q; have := hL0 q
      gcongr; linarith
    refine le_trans ?_ h4
    have h5 := hB (q-1)
    have h6 : 0 ≤ |hi| * B (q-1) := by positivity
    split_ifs with hq
    · subst hq
      simp only [hC, pow_zero]
      nlinarith
    · have h7 : 0 ≤ size T ℓ ^ q := by positivity
      calc _ ≤ |hi| * (n*ℓ) * B (q-1) := by gcongr
        _ = |hi| * B (q-1) * (n*ℓ) := by ring
        _ ≤ C q*(n*ℓ + size T ℓ ^ q) := by
          simp only [hC]; gcongr <;> linarith
  have hκ {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 2*(b/T)) : n*r^3 ≤ 8*b^3 := by
    calc n*r^3 ≤ T^3*(2*(b/T))^3 := by rw [hn]; gcongr
      _ = _ := by field_simp; norm_num
  rcases lt_or_ge ℓ (b/T) with h2 | h2
  · -- one cell
    obtain ⟨Y, hY, h⟩ := hcell f hbd hf hd n T hT hn x z hx hz hxz h1
      (hκ hℓ0 (by have : 0 < b/T := by positivity
                  linarith))
    refine ⟨Y, hY.weaken fun q => hw q _ _ (hA q) (by linarith [hC0 q, hL0 q]) (by positivity) ?_, h⟩
    gcongr
    rw [hn]; exact le_add_of_nonneg_right (by positivity)
  -- many cells
  obtain ⟨K, r, hK, hKz, hr1, hr2⟩ := exists_grid hb0 hT0 h2
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  let y (j : ℕ) : ℝ := x + j*r
  have hys (j : ℕ) : y (j+1) = y j + r := by simp only [y]; push_cast; ring
  have key (j) (hj : j < K) : ∃ Y : Batch → ℝ, Moments (poissonSample (densLaw f) n) Y
      (fun q => √(n*r)^q * A q) ∧ ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, y j ≤ a → a < c →
        c ≤ y (j+1) → ∀ P, NearBest f n w a c ε P → ((occ w P).card : ℝ) ≤ Y w := by
    have h3 : y (j+1) - y j = r := by rw [hys]; ring
    have h4 : y (j+1) ≤ 1 := by
      have : ((j+1:ℕ):ℝ) ≤ K := by exact_mod_cast hj
      calc y (j+1) ≤ x + K*r := by simp only [y]; gcongr
        _ = z := hKz
        _ ≤ 1 := hz
    have h5 := hcell f hbd hf hd n T hT hn (y j) (y (j+1)) (by positivity) h4
      (by rw [hys]; linarith)
    rw [h3] at h5
    refine h5 ?_ (hκ hr0.le hr2)
    calc 1 ≤ lo*b*T^2 := by nlinarith [one_le_pow₀ (n := 2) hT]
      _ = lo*(T^3*(b/T)) := by field_simp
      _ ≤ _ := by rw [hn]; gcongr
  choose! Y hY hYw using key
  have hZ (j) (hj : j < K) : Moments (poissonSample (densLaw f) n) (fun w => Y j w + 1)
      (fun q => T^q * L q) := by
    refine ((hY j hj).add (Moments.const zero_le_one)).weaken fun q => ?_
    have h3 : √(n*r) ≤ T*√(2*b) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      calc n*r ≤ T^3*(2*(b/T)) := by rw [hn]; gcongr
        _ = _ := by field_simp
    have h4 := hA q
    have h5 : 1 ≤ T^q := one_le_pow₀ hT
    calc 2^(q-1)*(√(n*r)^q * A q + 1^q) ≤ 2^(q-1)*((T*√(2*b))^q * A q + T^q) := by
          rw [one_pow]; gcongr
      _ = _ := by simp only [hL]; rw [mul_pow]; ring
  refine ⟨_, (Moments.sum (by have := hA 0; simp [hL, this]) hZ).weaken fun q => ?_, ?_⟩
  · rw [← mul_assoc, ← mul_pow]
    refine hw q _ _ (hL0 q) (by linarith [hC0 q, hA q]) (by positivity) ?_
    gcongr
    have h3 : K*(b/T) ≤ ℓ := by nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
    calc K*T ≤ K*T*b := le_mul_of_one_le_right (by positivity) hb1
      _ = T^2*(K*(b/T)) := by field_simp
      _ ≤ T^2*ℓ := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  · have hall := (ae_ball_iff (to_countable (Iio K))).mpr hYw
    filter_upwards [hall] with w hw' a c hxa hac hcz P hP
    exact card_cells (y := y) (Z := fun j => Y j w) (fun j hj => (hY j hj).nonneg w)
      (fun j hj => hw' j hj) a c (by simpa [y] using hxa) hac (hcz.trans_eq hKz.symm) P hP

/-- **The envelope for problems of every length**, for the limiting counts. -/
theorem envelopeAny : EnvelopeAny := by
  intro lo hi Λ hlo
  obtain ⟨M, h⟩ := envelopeNear lo hi Λ 1 hlo zero_le_one
  refine ⟨M, fun f hb hf hd n T hT hn x z hx hxz hz => ?_⟩
  obtain ⟨Y, hY, hw⟩ := h f hb hf hd n T hT hn x z hx hxz hz
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hw] with w hw a c h1 h2 h3 m hm
  obtain ⟨P, hP, h4, rfl⟩ := hm 1 one_pos
  exact hw a c h1 h2 h3 P ⟨hP, h4⟩

end TameBins.Envelope
