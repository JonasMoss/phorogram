module
public import GridCounts.RatioLocal
public import GridCounts.LongCover
import Mathlib.Tactic

/-! # A common centre for both global counts

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 1.
Both extremal knot counts in Corollary 3 are attained. Applying the
window comparison to each extreme places the global count near the
same Gaussian reference sum plus one endpoint per window.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem GuardedCover.ratio_bound {n k m p : ℕ} {G δ ζ R : ℝ} {f q : ℝ → ℝ}
    (v : GuardedCover n k m p (cubeTime n) G 0 δ ζ R f)
    {w : Fin k → CountWindow (cubeTime n) (G/cubeTime n) (R+1)}
    {X : Fin n → ℝ} {ε err : ℝ} {B D : ℕ}
    (ht : 0 < cubeTime n) (hg : 0 < G)
    (hw : ∀ i, (w i).l = (v.W i).L ∧ (w i).r = (v.W i).U)
    (hb : v.bracket X f B err) (hd : v.bracket X q D err)
    (hf : WindowAccurate f G w f ε X) (hq : WindowAccurate f G w q ε X) :
    |(D:ℝ) - B| ≤ 2*ε*(cubeTime n*(G/cubeTime n)^((1:ℝ)/5)) + 2*|err| := by
  have hΛ := div_pos hg ht
  have hp := rpow_pos_of_pos hΛ ((1:ℝ)/5)
  let C := (k:ℝ) + (∑ i, (w i).reference f)*(G/cubeTime n)^((1:ℝ)/5)
  have centre {g : ℝ → ℝ} {N : ℕ} (hn : v.bracket X g N err)
      (ha : WindowAccurate f G w g ε X) :
      |(N:ℝ) - C| ≤ ε*(cubeTime n*(G/cubeTime n)^((1:ℝ)/5)) + |err| := by
    have he (i : Fin k) :
        sInf ((v.W i).counts X g 0) ∈ (v.W i).counts X g 0 ∧
        sSup ((v.W i).counts X g 0) ∈ (v.W i).counts X g 0 :=
      optimalCounts_attained _ (v.W i).start (v.W i).stop (v.W i).ordered
        (sampleSites_finite _ _ _ (one_div_pos.mpr hg))
    have hlo := ha (fun i => sInf ((v.W i).counts X g 0)) fun i => by
      rw [(hw i).1,(hw i).2]
      exact (he i).1
    have hhi := ha (fun i => sSup ((v.W i).counts X g 0)) fun i => by
      rw [(hw i).1,(hw i).2]
      exact (he i).2
    rw [neg_div,rpow_neg hΛ.le,inv_mul_eq_div,Fintype.card_fin,abs_le] at hlo hhi
    have hl := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp hlo.1)
    have hu := (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp hhi.2)
    unfold C
    exact abs_le.mpr ⟨by linarith only [hl,hn.1,le_abs_self err],
      by linarith only [hu,hn.2,le_abs_self err]⟩
  refine (abs_sub_le (D:ℝ) C B).trans ?_
  rw [abs_sub_comm C]
  exact (add_le_add (centre hd hq) (centre hb hf)).trans_eq (by ring)

end OracleCount.GridCone
