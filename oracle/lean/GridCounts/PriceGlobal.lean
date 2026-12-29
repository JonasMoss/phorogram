module
public import GridCounts.PriceAccurateMean
public import GridCounts.LongCover
import Mathlib.Tactic

/-! # Global counts between the two population references

For oracle/notes/ratio-one-general.md §5, conclusions of Theorems 2
and 3. The lower and upper reference sums are deterministic. The
endpoint correction is common to both fits, so it cancels when
taking their difference.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.GuardedCover

variable {n k m p : ℕ} {G δ ζ R : ℝ} {f q : ℝ → ℝ}
  (v : GuardedCover n k m p (cubeTime n) G 0 δ ζ R f)
  {w : Fin k → CountWindow (cubeTime n) (G/cubeTime n) (R+1)}
  {X : Fin n → ℝ} {h ε err : ℝ} {B D : ℕ}

theorem price_bracket (ht : 0 < cubeTime n) (hg : 0 < G)
    (hw : ∀ i, (w i).l = (v.W i).L ∧ (w i).r = (v.W i).U)
    (hd : v.bracket X q D err) (hq : PriceAccurate f G w q h ε X) :
    let Q := (G/cubeTime n)^((1:ℝ)/5)
    let e := ε*(cubeTime n*Q) + |err|
    (k:ℝ) + Q*(∑ i, (w i).priceReference f (2*h)) - e ≤ D ∧
      (D:ℝ) ≤ (k:ℝ) + Q*(∑ i, (w i).priceReference f (-2*h)) + e := by
  have hΛ := div_pos hg ht
  have hp := rpow_pos_of_pos hΛ ((1:ℝ)/5)
  have he (i : Fin k) :
      sInf ((v.W i).counts X q 0) ∈ (v.W i).counts X q 0 ∧
      sSup ((v.W i).counts X q 0) ∈ (v.W i).counts X q 0 :=
    optimalCounts_attained _ (v.W i).start (v.W i).stop (v.W i).ordered
      (sampleSites_finite _ _ _ (one_div_pos.mpr hg))
  have hlo := (hq (fun i => sInf ((v.W i).counts X q 0)) fun i => by
    rw [(hw i).1,(hw i).2]
    exact (he i).1).1
  have hhi := (hq (fun i => sSup ((v.W i).counts X q 0)) fun i => by
    rw [(hw i).1,(hw i).2]
    exact (he i).2).2
  rw [neg_div,rpow_neg hΛ.le,inv_mul_eq_div,Fintype.card_fin] at hlo hhi
  dsimp only
  exact ⟨by linarith only [(le_div_iff₀ hp).mp hlo,hd.1,le_abs_self err],
    by linarith only [(div_le_iff₀ hp).mp hhi,hd.2,le_abs_self err]⟩

theorem price_bound (ht : 0 < cubeTime n) (hg : 0 < G)
    (hw : ∀ i, (w i).l = (v.W i).L ∧ (w i).r = (v.W i).U)
    (hb : v.bracket X f B err) (hd : v.bracket X q D err)
    (hf : PriceAccurate f G w f h ε X) (hq : PriceAccurate f G w q h ε X) :
    |(D:ℝ) - B| ≤ (G/cubeTime n)^((1:ℝ)/5) *
      |(∑ i, (w i).priceReference f (-2*h)) - (∑ i, (w i).priceReference f (2*h))| +
      2*ε*(cubeTime n*(G/cubeTime n)^((1:ℝ)/5)) + 2*|err| := by
  obtain ⟨hl,hu⟩ := v.price_bracket ht hg hw hb hf
  obtain ⟨hl',hu'⟩ := v.price_bracket ht hg hw hd hq
  have hh := mul_le_mul_of_nonneg_left (le_abs_self
    ((∑ i, (w i).priceReference f (-2*h)) - (∑ i, (w i).priceReference f (2*h))))
    (rpow_pos_of_pos (div_pos hg ht) ((1:ℝ)/5)).le
  exact abs_le.mpr ⟨by linarith only [hh,hu,hl'],by linarith only [hh,hl,hu']⟩

end OracleCount.GridCone.GuardedCover
