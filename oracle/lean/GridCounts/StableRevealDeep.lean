module
public import GridCounts.StableRevealNear
import Mathlib.Tactic

/-! # A deep signed crossing supplies the predicted bridge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The physical margin Q for splitting a long signed edge is independent
of the shorter trial cell width D. This allows narrow reference bins.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : RevealPlan v} {p : Path × Path}

private theorem reveal_split_lt {A B z D v : ℝ} (hD : 0 < D) (hv : v ≤ D^3/4)
    (hl : D ≤ z-A) (hr : D ≤ B-z) :
    D^2/4 < splitRadius z A B ∧
      v + (B-A)/((z-A)*(B-z))*((D^2/4)^2 - (splitRadius z A B)^2) < 0 := by
  let P := (z-A)*(B-z)
  have hp : D^2 ≤ P := (sq D).trans_le (mul_le_mul hl hr hD.le (hD.le.trans hl))
  have hp' := (sq_pos_of_pos hD).trans_le hp
  have hb : 2*D ≤ B-A := by linarith
  change D^2/4 < P/2 ∧ v + (B-A)/P*((D^2/4)^2-(P/2)^2) < 0
  refine ⟨by linarith,?_⟩
  have hs : P^2/8 < (P/2)^2-(D^2/4)^2 := by
    linarith only [pow_le_pow_left₀ (sq_nonneg D) hp 2,sq_pos_of_pos hp']
  have he : v < (B-A)/P*((P/2)^2-(D^2/4)^2) := by
    calc
      _ ≤ D^3/4 := hv
      _ = (2*D)*D^2/8 := by ring
      _ ≤ (B-A)*P/8 := by gcongr; linarith
      _ = (B-A)/P*(P^2/8) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hs (div_pos (by linarith) hp')
  linarith only [he]

theorem reveal_ready {D Q : ℝ} (hu : 0 < u) (hD : 0 < D) (hQ : 0 < Q)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hN : (N:ℝ)*u ≤ η*D)
    (hb : b ∈ latticeSites 0 u) (hc : D ≤ c-b) (hl : A+Q ≤ b) (hr : c+Q ≤ B)
    (hv : v ≤ Q^3/4) : signedReady (latticeSites 0 u) b c u (Q^2/4) η v N b A B := by
  refine ⟨le_rfl,by linarith, hN.trans (mul_le_mul_of_nonneg_left hc hη.le),
    by linarith,by linarith,?_⟩
  intro k hk
  constructor
  · obtain ⟨m,hm⟩ := hb
    refine ⟨m+k+1,?_⟩
    rw [← hm]
    push_cast
    ring
  have hk' : (k+1:ℝ)*u ≤ N*u := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu.le
  have hg : (k+1:ℝ)*u ≤ D := hk'.trans (hN.trans
    (mul_le_of_le_one_left hD.le (by linarith only [hη'])))
  exact reveal_split_lt hQ hv (by linarith only [hl,show 0 < (k+1:ℝ)*u by positivity])
    (by linarith only [hr,hc,hg])

theorem Route.reveal_deep {k : ℕ} {D Q κ K P : ℝ}
    (hu : 0 < u) (hD : 0 < D) (hQ : 2*D ≤ Q) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hN : (N:ℝ)*u ≤ η*D) (hv : v ≤ Q^3/4)
    (h₁ : (κ*√u + Q^2/4)^2 ≤ η/4*u)
    (h₂ : ((K+3)*√D)^2*(N*u) ≤ η/4*D^2)
    (hx : Route (latticeSites 0 u) 0 L x j) (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hi : i+2 ≤ j) (he : x (i+1) = b)
    (hb : b ∈ Set.Ico a (a+D)) (hl : x i < a) (hr : a+2*D ≤ x (i+2))
    (hw : x (i+1)-x i ≤ s) (hw' : x (i+2)-x (i+1) ≤ s)
    (hm : ¬ visitAvoid (latticeSites 0 u) 0 L b 0 g (linePath p))
    (hrule : rule.test (latticeSites 0 u) (linePath p) b e x j)
    (he' : e ≤ L) (hy : Route (latticeSites 0 u) 0 e y m)
    (oy : BestPath (latticeSites 0 u) (fee (linePath p) id v) y m)
    (hk : k < m) (hyl : y k + (Q+2*D) ≤ b) (hyr : b + (Q+2*D) ≤ y (k+1))
    (hslope : |linePath p (y (k+1))-linePath p (y k)| ≤ P*|y (k+1)-y k|)
    (hp : P*√D ≤ 1)
    (hclose : |splitChord (linePath p) b (y k) (y (k+1)) - linePath p b| ≤ min (κ*√u) (√D))
    (hnoise : |linePath p (a+2*D) - linePath p b| ≤ K*√D) :
    p ∈ revealCell (latticeSites 0 u) L a (a+2*D) s g u (Q^2/4) η v N rule := by
  have hb' : b ∈ latticeSites 0 u := he ▸ hx.mem (i+1) (by omega)
  have hQ' : 0 < Q := by linarith
  have hbc : D ≤ a+2*D-b := by linarith only [hb.2]
  have ht := reveal_ready hu hD hQ' hη hη' hN hb' hbc
    (show y k + Q ≤ b by linarith) (show a+2*D+Q ≤ y (k+1) by linarith only [hb.1,hyr]) hv
  apply hx.reveal_cell (sampleSites_finite 0 0 L hu) ox hf hi he
    ⟨hb.1,by linarith only [hb.2,hD]⟩ hl hr hw hw' hm hrule he' hy oy hk ht
  · exact (pow_le_pow_left₀ (by positivity) (add_le_add_left
      (hclose.trans (min_le_left ..)) _) 2).trans h₁
  have he' := visit_drift hD (show y k+D ≤ a by linarith only [hD,hQ,hyl,hb.2])
    (show a+2*D+D ≤ y (k+1) by linarith only [hD,hQ,hyr,hb.1]) hb.1 hb.2 hslope hp
    (hclose.trans (min_le_right ..)) hnoise
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hbc 2) (by positivity)))
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) he' 2)

end OracleCount.GridCone
