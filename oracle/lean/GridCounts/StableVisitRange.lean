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


theorem stable_visit_range_rate {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ H > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ δ > (0:ℝ), ∃ κ > (0:ℝ), ∃ M > (0:ℝ), M ≤ (T^6)^2 ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {D : ℝ} {l : ℕ}, u ≤ D → D = l*u → u ≤ κ*D → M*u ≤ D^2*√D → D^2 ≤ κ*√u →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath p) y m →
            (((occupiedCells D y m).filter (deepVisitOpt u (u*k) D (linePath p))).card:ℝ)
              ≤ H/T^4/√D := by
  have hq' : 0 < q/4 := by positivity
  obtain ⟨U,hU,hnoise⟩ := stable_visit_noise_rate hR hq'
  obtain ⟨V,hV,hbudget⟩ := stable_visit_budget_rate hR hq'
  obtain ⟨P,hP,g,hg,hs⟩ := stable_cell_slope hR hq'
  obtain ⟨C,hC,hramp⟩ := stable_ramp_whole hR hq'
  let H := 2*(U+V)
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [visit_scale_rate (by positivity : 0 < U+3),eventually_ge_atTop (2:ℝ)]
    with T hrate hT
  have ht : 1 ≤ T := by linarith
  have hT' := hT.trans (le_self_pow₀ ht (by decide : 4 ≠ 0))
  have ht' : 1 ≤ T^4 := by linarith
  let η := 1/T^4
  have hη : 0 < η := by unfold η; exact div_pos zero_lt_one (by linarith)
  have hη' : η ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hT'
  obtain ⟨K,hK,hK',d,hd,hn⟩ := hnoise _ ht'
  have hb := hbudget η hη hη'
  obtain ⟨κ,hκ,M,hM,hM',htrial⟩ := hrate (K+3) (by positivity) (by linarith)
  have hn' : U/T^4 ≤ H/T^4/2 := by
    rw [div_right_comm H]
    exact div_le_div_of_nonneg_right (by unfold H; linarith) (by linarith)
  have hb' : V*η ≤ H/T^4/2 := by
    rw [div_right_comm H,show V*η = V/T^4 by unfold η; ring]
    exact div_le_div_of_nonneg_right (by unfold H; linarith) (by linarith)
  obtain ⟨δ,hδ,hδ',hprec⟩ := visit_precision hC hκ
  refine ⟨δ,hδ,κ,hκ,M,hM,hM',?_⟩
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
    ((ha p (fun h => hpp (.inl (.inl h))) (hy.mono hγ)).trans
      (div_le_div_of_nonneg_right hn' (sqrt_nonneg D)))
    ((huB p (fun h => hpp (.inl (.inr h)))).trans
      (div_le_div_of_nonneg_right hb' (sqrt_nonneg D)))
  intro x j hx hbest
  have hx' {g : ℝ} (hg : 0 ≤ g) := hx.turnNear_of_best (sampleSites_finite 0 0 (u*k) hu) hbest hg
  refine ⟨hh p (fun h => hpp (.inr (.inl h))) (hx' (by positivity)),?_⟩
  intro z hz
  exact (hf' p (fun h => hpp (.inr (.inr h))) (hx' (by positivity)) hy z hz).trans
    (le_min_iff.mpr (hprec u D hu hD))

theorem stable_visit_range {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∃ κ > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {D : ℝ} {l : ℕ}, u ≤ D → D = l*u → u ≤ κ*D → M*u ≤ D^2*√D → D^2 ≤ κ*√u →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath p) y m →
            (((occupiedCells D y m).filter (deepVisitOpt u (u*k) D (linePath p))).card:ℝ)
              ≤ ε/√D := by
  obtain ⟨H,hH,h⟩ := stable_visit_range_rate hR hq
  obtain ⟨T,hT,hT',he⟩ := (eventually_ge_atTop (1:ℝ) |>.and
    ((eventually_ge_atTop (H/ε)).and h)).exists
  obtain ⟨δ,hδ,κ,hκ,M,hM,_,hf⟩ := he
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hb : H/T^4 ≤ ε := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀' hε).mp (hT'.trans (le_self_pow₀ hT (by decide : 4 ≠ 0))))
  refine ⟨δ,hδ,κ,hκ,M,hM,?_⟩
  filter_upwards [hf] with u hu k hk hl hr D l hD hd h₁ h₂ h₃
  obtain ⟨E,hE,hf⟩ := hu k hk hl hr hD hd h₁ h₂ h₃
  exact ⟨E,hE,fun p hp _ _ hy => (hf p hp hy).trans (div_le_div_of_nonneg_right hb (sqrt_nonneg D))⟩

end OracleCount.GridCone
