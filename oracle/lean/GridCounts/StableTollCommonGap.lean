module
public import GridCounts.StableTollCommon
import Mathlib.Tactic

/-! # A bound on savings between any two common knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the zero-price excess of the rival stretch is small we can
substitute it. Otherwise charge the cutoff to this excess.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {A : Finset ℝ} {p q H : ℝ}

theorem visitTurnCover.common_gap {D : ℝ} (hc : visitTurnCover S l r 0 s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 ≤ γ) (hD : 0 ≤ D)
    (hx : Route S l r x j) (ox : BestPath S (fee W id 0) x j)
    (hy : Route S l r y m) (ha : UsesSite x j p) (hb : UsesSite x j q)
    (hc' : UsesSite y m p) (hd : UsesSite y m q) (hpq : p ≤ q) (v : ℝ) :
    let M := N ∪ visitFaultTimes W s R x j ∪ visitFaultTimes W s R y m
    let G := tollMeter S l W x j v
    let Z := tollMeter S l W y m 0
    let Y := tollMeter S l W y m v
    min (D*γ) (G q - G p) ≤
      ((visitInside M p q).card:ℝ)*|v| + D*(Z q - Z p) + (Y q - Y p) := by
  intro M G Z Y
  have h₀ := sub_nonneg.mpr (hy.toll_meter_mono hs W 0 hc' hd hpq)
  have hv := sub_nonneg.mpr (hy.toll_meter_mono hs W v hc' hd hpq)
  rcases le_total γ (Z q - Z p) with hu|hu
  · exact (min_le_left ..).trans ((mul_le_mul_of_nonneg_left hu hD).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hv)))
  obtain ⟨a,haj,rfl⟩ := ha
  obtain ⟨b,hbj,rfl⟩ := hb
  obtain ⟨c,hcm,hl⟩ := hc'
  obtain ⟨d,hdm,hr⟩ := hd
  have hab := (hx.mono.le_iff_le haj hbj).mp hpq
  have hcd := (hy.mono.le_iff_le hcm hdm).mp (hl.trans_le (hpq.trans_eq hr.symm))
  have he : Z (x b) - Z (x a) =
      pathCost (fee W id 0) y c d - pathCost (fee W id 0) x a b := by
    simpa only [Z,hr,hl,mul_zero,add_zero,← hx.optimum_segment hs ox hab hbj] using
      hy.toll_meter_gap hcd hdm W 0
  have hy' : Route S (x a) (x b) (fun i => y (c+i)) (d-c) := by
    refine ⟨hl,by simp [Nat.add_sub_of_le hcd,hr],fun i hi => hy.mem _ (by omega),?_⟩
    intro i hi
    exact hy.inc _ (by omega)
  have hdrop : pathCost (fee W id 0) (fun i => y (c+i)) 0 (d-c) ≤
      pathCost (fee W id 0) x a b + γ := by
    have heq := pathCost_shift (fee W id 0) (x:=fun i => y (c+i)) (y:=y)
      (a:=0) (b:=c) (m:=d-c) (fun i _ => by simp)
    rw [zero_add,Nat.add_sub_of_le hcd] at heq
    rw [heq]
    linarith only [he,hu]
  have hm := hc.toll_count hs hg hx ox hab hbj hcd hdm hy' hdrop
  have hm' := (le_abs_self ((↑(b-a)-↑(d-c):ℝ)*v)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hm (abs_nonneg v)))
  have hyv := hy.toll_meter_gap hcd hdm W v
  rw [hl,hr] at hyv
  apply le_trans (min_le_right ..)
  dsimp only [G,Y,Z,M] at *
  linarith only [hx.toll_meter_gap hab hbj W v,hyv,hm',he,h₀,mul_nonneg hD h₀]

/-- Savings clipped separately between consecutive prescribed sites.
The left endpoint belongs to A, the right endpoint is implicit. -/
def tollClip (A : Finset ℝ) (r H : ℝ) (G : ℝ → ℝ) :=
  ∑ z ∈ A, min H (G (pinNext A r z) - G z)

theorem visitTurnCover.common_sum {D : ℝ} (hc : visitTurnCover S l r 0 s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 ≤ γ) (hD : 0 ≤ D)
    (hx : Route S l r x j) (ox : BestPath S (fee W id 0) x j)
    (hy : Route S l r y m) (hl : l ∈ A) (ha : viaSites A x j) (hb : viaSites A y m) (v : ℝ) :
    let M := (N.card:ℝ) + (badTriple W s R x j).card + (badTriple W s R y m).card
    tollClip A r (D*γ) (tollMeter S l W x j v) ≤
      2*M*|v| + D*tollMeter S l W y m 0 r + tollMeter S l W y m v r := by
  intro M
  let U := N ∪ visitFaultTimes W s R x j ∪ visitFaultTimes W s R y m
  let G := tollMeter S l W x j v
  let Z := tollMeter S l W y m 0
  let Y := tollMeter S l W y m v
  have hA (z) (hz : z ∈ A) : l ≤ z ∧ z ≤ r := by
    obtain ⟨i,hi,rfl⟩ := ha z hz
    exact (hx.site hi).2
  have hh (z) (hz : z ∈ A) : min (D*γ) (G (pinNext A r z) - G z) ≤
      ((visitInside U z (pinNext A r z)).card:ℝ)*|v| +
        D*(Z (pinNext A r z) - Z z) + (Y (pinNext A r z) - Y z) := by
    rcases pinNext_mem A r z with h|⟨h,he⟩
    · rw [h]
      exact hc.common_gap hs hg hD hx ox hy (ha _ hz) ⟨j,le_rfl,hx.right⟩
        (hb _ hz) ⟨m,le_rfl,hy.right⟩ (hA z hz).2 v
    exact hc.common_gap hs hg hD hx ox hy (ha _ hz) (ha _ h) (hb _ hz) (hb _ h) he.le v
  have ht := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,pinNext_sum Z hl hA,
    pinNext_sum Y hl hA,show Z l = 0 from hy.toll_meter_start W 0,
    show Y l = 0 from hy.toll_meter_start W v,sub_zero,sub_zero] at ht
  have hU₀ : U.card ≤ N.card + (badTriple W s R x j).card + (badTriple W s R y m).card :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  have hU : (U.card:ℝ) ≤ M := by unfold M; exact_mod_cast hU₀
  exact ht.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    ((pinNext_inside A U r).trans (mul_le_mul_of_nonneg_left hU (by norm_num)))
    (abs_nonneg v)) le_rfl) le_rfl)

end OracleCount.GridCone
