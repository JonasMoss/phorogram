module
public import GridCounts.WindowAdjacent
public import GridCounts.ConeSamplePrice
import Mathlib.Tactic

/-! # Adjacent slopes in natural units

For oracle/notes/ratio-one-general.md, §3, Lemma 2, (3.1).
The per-bin price in integrated squared error is β p / n. In coordinates
with lengths multiplied by T and heights by T² it contributes β p.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def naturalChord (T : ℝ) (Y : ℝ → ℝ) (a b : ℝ) : ℝ :=
  T^2*(Y b-Y a)/(T*(b-a))

variable {T G β p : ℝ}

theorem naturalChord_eq (hT : 0 < T) (Y : ℝ → ℝ) (a b : ℝ) :
    naturalChord T Y a b = T*chordSlope Y a b := by
  rw [naturalChord,chordSlope,sq,mul_assoc,mul_div_mul_left _ _ hT.ne',mul_div_assoc]

private theorem scale_radical (hT : 0 < T) (hp : 0 ≤ p) (β l r u : ℝ) :
    T*√(max (-(β*p/T^3)) 0*u/(l*r)) =
      √(max (-β) 0*p*(T*u)/((T*l)*(T*r))) := by
  have hm : max (-(β*p/T^3)) 0 = max (-β) 0*p/T^3 := by
    rcases le_total β 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hp) (by positivity))),
        max_eq_left (neg_nonneg.mpr h),neg_mul,neg_div]
    · rw [max_eq_right (neg_nonpos.mpr (by positivity)),max_eq_right (neg_nonpos.mpr h),
        zero_mul,zero_div]
  rw [hm,← Real.sqrt_sq hT.le,← Real.sqrt_mul (sq_nonneg T),Real.sqrt_sq hT.le]
  congr 1
  field_simp

variable {S : Set ℝ} {x : ℕ → ℝ} {i k n : ℕ} {M Y f q : ℝ → ℝ} {A B D E : ℝ}

/-- For any adjacent pair of bins contained in the interval of the
derivative bounds, with the sample price of §1, for every real β. -/
theorem BestPath.adjacent_natural
    (hx : BestPath S (histogramFee M q (samplePrice n T G β)) x k)
    (hi : i+2 ≤ k) (ha : A ≤ x i) (hc : x (i+2) ≤ B)
    (h : CentredOn (S ∩ Icc A B) M f Y)
    (hf : BoundedSlope A B E f) (hq : BoundedSlope A B D q)
    (hT : 0 < T) (hG : 0 < G) (hn : T^3 = (n:ℝ)) :
    let a := x i
    let b := x (i+1)
    let c := x (i+2)
    let p := (G/T)^(-(6:ℝ)/5)
    |naturalChord T Y a b-naturalChord T Y b c| ≤
      (2*D+E)*(T*(c-a))+√(max (-β) 0*p*(T*(c-a))/((T*(b-a))*(T*(c-b)))) := by
  have hs := mul_le_mul_of_nonneg_left (hx.adjacent_chord hi ha hc h hf hq) hT.le
  dsimp only at hs ⊢
  rw [naturalChord_eq hT,naturalChord_eq hT,← mul_sub,abs_mul,abs_of_pos hT]
  refine hs.trans_eq ?_
  rw [samplePrice,← hn,mul_add,scale_radical hT (by positivity),mul_left_comm]

end OracleCount.GridCone
