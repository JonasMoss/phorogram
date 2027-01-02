module
public import GridCounts.VisitFit
public import GridCounts.VisitGeometryClock
import Mathlib.Tactic

/-! # Sample energy of both fits on a fixed window

For oracle/notes/ratio-one-general.md, §5, Step 3a(a). We need only a
comparison with one bin for the sample cost. This applies even to a
Gaussian minimizer once the cost comparison gives a small excess.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n j : ℕ} {T G R A B D E m M W : ℝ} {x : ℕ → ℝ}
  {S : Set ℝ} {F : ℝ → ℝ → ℝ} {f q : ℝ → ℝ} {z X : Fin n → ℝ}

private theorem endpoint_noise {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hw : |batchZ n T (sampleTimes n X) (T*b) - batchZ n T (sampleTimes n X) (T*a)| ≤
      W * √(T*(b-a))) :
    |((countIn (Ioc 0 b) (sampleTimes n X):ℝ)-n*b) -
      ((countIn (Ioc 0 a) (sampleTimes n X):ℝ)-n*a)| ≤ W*√((n:ℝ)*(b-a)) := by
  rw [visit_batchZ_shift hT hn _ (ha.trans hab),visit_batchZ_shift hT hn _ ha,
    ← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hT]
  refine (mul_le_mul_of_nonneg_left hw hT.le).trans_eq ?_
  rw [mul_left_comm,← sqrt_sq hT.le,← sqrt_mul (sq_nonneg _),sqrt_sq hT.le,hn,
    show T^2*(T*(b-a)) = T^3*(b-a) by ring]

theorem VisitData.tie_curve (h : VisitData f n T G A B m M E R) (hab : A < B)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, countIn (Ioc 0 (visitClock f t)) (sampleTimes n X) =
      countIn (Ioc 0 t) (draw n z))
    (hinj : Function.Injective (sampleTimes n X).2) (hpos : ∀ i, 0 < (sampleTimes n X).2 i)
    (hw : let a := visitClock f A
          let b := visitClock f B
          |batchZ n T (sampleTimes n X) (T*b) - batchZ n T (sampleTimes n X) (T*a)| ≤
            W * √(T*(b-a)))
    (hx : BestPath S F x j) (hl : x 0 = A) (hr : x j = B) (hq : BoundedSlope A B D q)
    (he : (n:ℝ)*(pathCost (histogramFee (observedMass n (draw n z)) q 0) x 0 j -
      histogramFee (observedMass n (draw n z)) q 0 A B) ≤ 1) :
    ∃ v : ℝ → ℝ, HasEnergyOn v 0 1 ((M*W^2 + (2*D^2+2*E^2)*R^3 + 2)/m) ∧
      ∀ y ∈ clockKnots f x j A B, VisitContact (sampleTimes n X) v y := by
  have hn : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (h.cube ▸ pow_pos h.time 3)
  have hp := fun t ht => h.pos.le.trans (h.lower t ht)
  have hA : A ∈ Icc (0:ℝ) 1 := ⟨h.start,h.ordered.trans h.stop⟩
  have hB : B ∈ Icc (0:ℝ) 1 := ⟨h.start.trans h.ordered,h.stop⟩
  have hs (i : ℕ) (hi : i ≤ j) : x i ∈ Icc (0:ℝ) 1 :=
    ⟨(h.start.trans hl.ge).trans (hx.ordered (Nat.zero_le i) hi),
      (hx.ordered hi le_rfl).trans (hr.le.trans h.stop)⟩
  let Y := visitNoise n f (draw n z)
  have hclock := (visitClock_strict h.cont h.pos h.lower hA hB hab).le
  have hchord := visit_scaled_chord (W := W) (y := Y B - Y A) hn hab hclock
    (visitClock_upper h.cont hp h.upper h.start h.ordered h.stop) (by
      unfold Y
      rw [mul_sub,visit_prefix_eq hn hc hB,visit_prefix_eq hn hc hA]
      exact endpoint_noise measureReal_nonneg hclock h.time h.cube.symm hw)
  have henergy := mul_le_mul_of_nonneg_left (hx.visit_energy_path (visitNoise_centred h.cont hp
    (inter_subset_right.trans (Icc_subset_Icc h.start h.stop)) n (draw n z)) h.slope hq hl.ge hr.le)
    (Nat.cast_nonneg n)
  rw [hl,hr] at henergy
  have hsize : (n:ℝ)*((2*D^2+2*E^2)*(B-A)^3) ≤ (2*D^2+2*E^2)*R^3 := by
    rw [mul_left_comm,← h.cube,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg h.time.le (sub_nonneg.mpr h.ordered)) h.size _) (by positivity)
  obtain ⟨v,hv,hmatch,_,_⟩ := visit_density_curve Y hx.inc hs h.cont h.pos h.lower (Nat.cast_nonneg n)
  refine ⟨v,(hv 0 1).mono le_rfl le_rfl (div_le_div_of_nonneg_right ?_ h.pos.le),?_⟩
  · unfold Y at hchord ⊢
    linarith only [henergy,hchord,hsize,he]
  intro y hy
  obtain ⟨i,hi,_,rfl⟩ := clockKnots_mem.mp hy
  exact visitContact_of_count hinj hpos ((hmatch i hi).trans (visit_prefix_eq hn hc (hs i hi)))

end OracleCount.GridCone
