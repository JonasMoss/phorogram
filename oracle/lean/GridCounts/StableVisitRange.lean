module
public import GridCounts.StableVisitBudget
public import GridCounts.StableVisitCover
public import GridCounts.StableVisitScale
public import GridCounts.StableCellSlope
public import GridCounts.StableRampWhole
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Deep visits at intermediate widths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the excess coefficient before the mesh. Any admissible width has
one exceptional set for all near routes and all avoiding optima.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_range {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∃ κ > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {D : ℝ} {l : ℕ}, u ≤ D → D = l*u → u ≤ κ*D → M*u ≤ D^2*√D → D^2 ≤ κ*√u →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath p) y m →
            (((occupiedCells D y m).filter (deepVisitOpt u (u*k) D (linePath p))).card:ℝ)
              ≤ ε/√D := by
  have hq' : 0 < q/4 := by positivity
  obtain ⟨K,hK,d,hd,hn⟩ := stable_visit_noise hR hq' (half_pos hε)
  obtain ⟨η,hη,hη',hb⟩ := stable_visit_budget hR (half_pos hε) hq'
  obtain ⟨P,hP,g,hg,hs⟩ := stable_cell_slope hR hq'
  obtain ⟨C,hC,hramp⟩ := stable_ramp_whole hR hq'
  obtain ⟨κ,hκ,M,hM,htrial⟩ := visit_scale (by positivity : 0 < K+3) hη hη'
  obtain ⟨δ,hδ,hδ',hprec⟩ := visit_precision hC hκ
  refine ⟨δ,hδ,κ,hκ,M,hM,?_⟩
  let r := min d (min (1/2) ((1/P)^2))
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [hn,hb,hs,hramp,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show 0 < (r^2/κ)^2 by positivity))]
    with u hn hb hs hramp hu hu' hu'' k hk hL hL' D l hD hDu h₁ h₂ h₃
  change 0 < u at hu
  have hD' := hu.trans_le hD
  have hdr : D ≤ r := by
    have ht : √u ≤ r^2/κ := (sqrt_le_sqrt hu'').trans_eq (sqrt_sq (by positivity))
    have := h₃.trans ((le_div_iff₀' hκ).mp ht)
    nlinarith
  obtain ⟨hd₁,hd₂,hd₃⟩ := (show D ≤ d ∧ D ≤ 1/2 ∧ D ≤ (1/P)^2 by
    simpa only [r,le_min_iff] using hdr)
  have hp : P*√D ≤ 1 := (le_div_iff₀' hP).mp
    ((sqrt_le_sqrt hd₃).trans_eq (sqrt_sq (by positivity)))
  have hγ : δ*u ≤ 1/4 := (mul_le_of_le_one_left hu.le hδ').trans hu'
  obtain ⟨N,hN,ht,hc,he,hf⟩ := htrial u D hu hD' h₁ h₂ h₃
  obtain ⟨A,hA,ha⟩ := hn k hk hL hL' hD' hd₁ hDu
  obtain ⟨B,hB,huB⟩ := hb k hk hL hL' hD' (by linarith) hN hc (range (⌊(u*k)/D⌋₊+1))
  obtain ⟨H,hH,hh⟩ := hs k hk hL hL'
  obtain ⟨F,hF,hf'⟩ := hramp k hk hL hL' (δ*u) (by positivity) (by linarith)
  refine ⟨(A ∪ B) ∪ (H ∪ F),?_,?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hA hB))
      ((measureReal_union_le _ _).trans (add_le_add hH hF))).trans_eq (by ring))
  intro p hpp y m hy
  refine visit_cover hu hD' hp hη hη' ht he hf hy.1 ?_
    (ha p (fun h => hpp (.inl (.inl h))) (hy.mono hγ))
    (huB p (fun h => hpp (.inl (.inr h))))
  intro x j hx hbest
  have hx' {g : ℝ} (hg : 0 ≤ g) := hx.turnNear_of_best (sampleSites_finite 0 0 (u*k) hu) hbest hg
  refine ⟨hh p (fun h => hpp (.inr (.inl h))) (hx' (by positivity)),?_⟩
  intro z hz
  exact (hf' p (fun h => hpp (.inr (.inr h))) (hx' (by positivity)) hy z hz).trans
    (le_min_iff.mpr (hprec u D hu hD))

end OracleCount.GridCone
