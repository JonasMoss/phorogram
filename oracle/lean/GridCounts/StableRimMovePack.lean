module
public import GridCounts.StableRimMove
public import GridCounts.StableRimMeas
public import GridCounts.StablePack
public import GridCounts.StableTransfer
import Mathlib.Tactic

/-! # Gaussian packing of contacts near a bin endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Changing two increments shifts one site by a multiple of three strip
heights. Every shift enters the same larger pool test or forces use of
the site, and the images of the smaller test are disjoint.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem rimSource_prob {u : ℝ} (k : ℕ) (hu : 0 < u) {s H H' B D X : ℝ} {n : ℕ}
    (hH : 0 < H) (hX : 0 < X) (hD : 0 < D) (hn : n*(3*H) ≤ D) (hh : H+D ≤ H')
    (hsmall : 10*D*X + 20*D^2 ≤ u) (z : ℝ) (sel : RimChoice := rimFull) :
    (n:ℝ)*lineLaw.real {p | rimSource hu (u*k) s H H' B z (linePath p) sel} ≤
      exp 1 * lineLaw.real {p | rimTarget hu (u*k) s H' B z (linePath p) sel} +
        n*(32*u^2/X^4) := by
  by_cases hn' : 0 < n
  · by_cases hz : z ∈ latticeSites 0 u ∩ Ioo 0 (u*k)
    · obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
      let W := fun v : Fin k → ℝ => readGrid (1/u) (gridPath v)
      have hm : ∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), Measurable (fun v => W v a) :=
        fun a _ => (by unfold W readGrid; fun_prop)
      have he := measurableSet_rimSource hu hm s H H' B z sel
      have hf := measurableSet_rimTarget hu hm s H' B z sel
      rw [stable_read hu _ he (fun h => rimSource_congr hu h s H H' B z sel),
        stable_read hu _ hf (fun h => rimTarget_congr hu h s H' B z sel)]
      have hp := stable_pack hu hD hX hn' hij he hf (d:=3*H)
        (by rwa [abs_of_pos (by positivity : 0 < 3*H)]) (by
          intro v hv a ha han
          have hd := le_mul_of_one_le_left (by positivity : 0 ≤ 3*H)
            (show (1:ℝ) ≤ a by exact_mod_cast ha)
          have hd' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr han)
            (by positivity : 0 ≤ 3*H)).trans hn
          exact rimSource.shift ⟨k,by simp⟩ hv
            (V:=W (v + stableShift i j (a*(3*H)))) (hshift v (a*(3*H)))
            (by linarith only [hd,hH]) (by positivity) ((add_le_add le_rfl hd').trans hh))
        hsmall
      refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq ?_
      rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    · have he : {p | rimSource hu (u*k) s H H' B z (linePath p) sel} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hz h.1
      rw [he,measureReal_empty,mul_zero]
      positivity
  · rw [show n = 0 by omega,Nat.cast_zero,zero_mul]
    positivity

end OracleCount.GridCone
