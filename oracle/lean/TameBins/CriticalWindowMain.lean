module

public import TameBins.CriticalWindowDet
import Mathlib.Tactic

/-!
# Block D: Theorem A with explicit constants (`WindowCut`)

`window_cut_of`: `WindowCut` from `UnitUnif` and `LeastUnif`. The constants depend on `φ, ε, δ, K`
only. The bad event of the window is the bad event of the cuts, plus the events that the number of
observations in the window is far from its mean (`count_event`) and that the observations in the
window are bad for the law on [0,1] or for the least loss (`sub_event`). On the good events
`window_det` gives the law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open OracleCount OracleCount.LineCount GeneralPilot SharpRisk SharpCount CritD

theorem CritD.c1Near_mono {φ g : ℝ → ℝ} {σ σ' : ℝ} (h : C1Near φ g σ) (hσ : σ ≤ σ') :
    C1Near φ g σ' :=
  fun x hx => ⟨(h x hx).1.trans hσ, (h x hx).2.trans hσ⟩

/-- **Theorem A** with explicit constants, from the law on [0,1] and the bound for the least loss,
both uniform in the density. -/
theorem window_cut_of (h : UnitUnif) (h' : LeastUnif) : WindowCut := by
  intro φ hφ ε δ hε hδ K
  obtain ⟨σ₀, c₀, F₀, L, hσ₀, hc₀, hbd⟩ := unit_bounds hφ
  set ε₁ := ε*c₀/16 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨d, e, σU, NU, hd, hd1, he, hσU, hlaw⟩ := h φ hφ ε₁ (δ/4) hε₁ (by positivity) K
  obtain ⟨M, hM, hleast⟩ := h' L (δ/4) (by positivity)
  obtain ⟨ε₀, hε₀, hexc⟩ := excess_unif hM he
  obtain ⟨ρ, σ₁, hρ, hσ₁, hends⟩ := ends_bound hφ hd (by linarith)
  set κ := ε₀/16 with hκdef
  set σ := min σ₀ (min σU σ₁) with hσdef
  set η := min (1/2) (ε/(4*countC)) with hηdef
  have hC := countC_pos
  have hη : 0 < η := by positivity
  have hηε : countC*η ≤ ε/4 := by
    have h1 : η ≤ ε/(4*countC) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((cube_atTop.eventually_ge_atTop 1).and
    ((cube_atTop.eventually_ge_atTop (8*F₀/(δ*ε₀))).and
      (cube_atTop.eventually_gt_atTop ((M+e)/ρ))))
  set N₀ := max (max N₁ NU) 1 with hN₀def
  set A := 16/(ε*c₀)+1 with hAdef
  set Λ := max (2*(N₀:ℝ)) (max (4/(δ*η^2)) (A^(3/2:ℝ))) with hΛdef
  refine ⟨κ, σ, Λ, by positivity, by positivity,
    fun f D hf hD n u w q hw huD hvD hm hq hgs hgn hΛ hcutP => ?_⟩
  have hW := win_of_unit hf hw hq hm hgs
  have hσ0 : σ ≤ σ₀ := min_le_left _ _
  have hσU' : σ ≤ σU := (min_le_right _ _).trans (min_le_left _ _)
  have hσ1' : σ ≤ σ₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hJ, hF, hLg⟩ := hbd _ σ hgs hgn hσ0
  have hends' := hends _ σ hgs hgn hσ1'
  have hlaw' := hlaw _ hgs (c1Near_mono hgn hσU')
  choose! E hE1 hE2 hE3 using hlaw'
  -- what the size of the window gives
  have l1 : 2*(N₀:ℝ) ≤ n*q := (le_max_left _ _).trans hΛ
  have l2 : 4/(δ*η^2) ≤ n*q := ((le_max_left _ _).trans (le_max_right _ _)).trans hΛ
  have l3 : A^(3/2:ℝ) ≤ n*q := ((le_max_right _ _).trans (le_max_right _ _)).trans hΛ
  have hN₀1 : 1 ≤ N₀ := le_max_right _ _
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have : (1:ℝ) ≤ N₀ := by exact_mod_cast hN₀1
      rw [h0, Nat.cast_zero, zero_mul] at l1; linarith
    · exact h0
  have h4 : 4 ≤ ε/4*c₀*((n:ℝ)*q)^(2/3:ℝ) := by
    have hA : 0 < A := by positivity
    have t1 : A ≤ ((n:ℝ)*q)^(2/3:ℝ) := by
      calc A = (A^(3/2:ℝ))^(2/3:ℝ) := by rw [← Real.rpow_mul hA.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) l3 (by norm_num)
    have t2 : ε/4*c₀*A = 4 + ε*c₀/4 := by rw [hAdef]; field_simp; ring
    have t3 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ ε/4*c₀ by positivity)
    nlinarith [mul_pos hε hc₀]
  -- the good samples on [0,1]
  set g := unitFun f u w q
  let Bad (k : ℕ) : Set (Fin k → ℝ) := toMeasurable (GeneralPilot.sampleLaw g k)
    {Y : Fin k → ℝ | ¬ (k:ℝ)*oracleLoss g Y ≤ M*cube k}
  let G (k : ℕ) : Set (Fin k → ℝ) := if NU ≤ k then E k ∩ (Bad k)ᶜ else univ
  have hG : ∀ k, MeasurableSet (G k) := fun k => by
    by_cases hk : NU ≤ k
    · simp only [G, hk, ite_true]
      exact (hE1 k hk).inter (measurableSet_toMeasurable _ _).compl
    · simp only [G, hk, ite_false]; exact MeasurableSet.univ
  have hGm : ∀ k ≥ N₀, (GeneralPilot.sampleLaw g k).real (G k)ᶜ ≤ δ/2 := fun k hk => by
    have hk1 : NU ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    have hk2 : 1 ≤ k := hN₀1.trans hk
    have := sampleLaw_prob hgs.h1 k
    simp only [G, hk1, ite_true, compl_inter, compl_compl]
    have b1 := hE2 k hk1
    have b2 : (GeneralPilot.sampleLaw g k).real (Bad k) ≤ δ/4 := by
      rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
      exact hleast g hgs.h1 hLg k hk2
    linarith [measureReal_union_le (μ := GeneralPilot.sampleLaw g k) (E k)ᶜ (Bad k)]
  have hsub := sub_event hf hW (by positivity) N₀ G hG hGm n
  have hcnt := count_event hf hW hδ hn
  -- the union bound
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hcutP hcnt)) hsub).trans ?_))
  · intro X hX
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have k1 := not_not.mp h1
    have k2 := not_not.mp h2
    have k3 := not_not.mp h3
    refine hX (window_det hf hD.interval hW huD hvD X hd hd1 hε₀ hρ hc₀ hδ hε hε₁.le hη
      (min_le_left _ _) hκdef (hexc _ hgs.h1) hends' hF hJ (fun N hN => ?_) l1 l2 hηε
      (by rw [hε₁def]; linarith) h4 k2 (fun hk => ?_) k1)
    · obtain ⟨a1, a2, a3⟩ := hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
      exact ⟨a1, a2, a3⟩
    · have hY := k3 hk
      have hk1 : NU ≤ tally X (Ico u (u+w)) := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
      have hk1' : NU ≤ (inside X (Ico u (u+w))).card := hk1
      dsimp only [G] at hY
      rw [ite_eq_left hk1'] at hY
      refine ⟨?_, hE3 _ hk1 _ hY.1⟩
      by_contra hbad
      exact hY.2 (subset_toMeasurable _ _ hbad)
  · rw [← ENNReal.ofReal_add hδ.le (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end TameBins.Profile.Tails
