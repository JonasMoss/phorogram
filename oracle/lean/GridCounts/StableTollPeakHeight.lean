module
public import GridCounts.StableTollBendProb
import Mathlib.Tactic

/-! # Whole-prefix height control at the selected price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Extend by the original suffix. The second difference controls the
whole excess, so one ramp estimate suffices for every endpoint.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h t A B ε q R η : ℝ} {k j N K i b m : ℕ} {p : Path × Path}
    {x y : ℕ → ℝ}

theorem Route.rampHeight_prefix {S : Set ℝ} {r d z : ℝ} {W : ℝ → ℝ}
    (hx : Route S 0 r x j) (hy : Route S 0 d y m)
    (hm : m ≤ j) (he : ∀ k ≤ m, x k = y k) (hz : z ∈ Icc 0 d) :
    rampHeight W x j z = rampHeight W y m z := by
  rcases hz.2.eq_or_lt with rfl|hlt
  · have h : x m = z := (he m le_rfl).trans hy.right
    conv_lhs => rw [← h,hx.rampHeight_knot W hm]
    conv_rhs => rw [← hy.right,hy.rampHeight_knot W le_rfl]
    rw [he m le_rfl]
  obtain ⟨k,hk,h₁,h₂⟩ := hy.reveal_bracket hz.1 hlt
  rw [hy.rampHeight_chord W hk h₁ h₂.le,hx.rampHeight_chord W (hk.trans_le hm)
    (by rwa [he _ hk.le]) (by rw [he _ hk]; exact h₂.le),he _ hk.le,he _ hk]

theorem stable_toll_peak_height (hR : 1 ≤ R) (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) → ∀ ⦃i b : ℕ⦄,
          tollPeak (tollGain S 0 x (fee (linePath p) id w)) j (A*v/8) i b →
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route S 0 (x b) y m →
            BestPath S (fee (linePath p) id w) y m → ∀ z ∈ Icc 0 (x b),
            (rampHeight (linePath p) x j z - rampHeight (linePath p) y m z)^2 ≤ ε*h*u := by
  have hq' : 0 < q/2 := by positivity
  obtain ⟨C,hC,hramp⟩ := stable_ramp_whole hR hq'
  let e := min 1 (ε/C^2)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨n,hn,hbend⟩ := stable_toll_bend hR hA he hq'
  refine ⟨n,hn,?_⟩
  filter_upwards [hbend,hramp,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds one_pos)]
    with u hbend hramp hu hu' k hk hl hr a ha ha'
  change 0 < u at hu
  obtain ⟨f,hf,hf'⟩ := hbend k hk hr a ha ha'
  refine ⟨f,hf,?_⟩
  intro h S v
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := ((div_le_self ha.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans ha').trans (by norm_num)
  have hγ : 0 < e*h*u := by positivity
  have hγ' : e*h*u ≤ 1 := by
    have he' : e ≤ 1 := min_le_left ..
    exact (mul_le_of_le_one_right (by positivity) hu').trans
      ((mul_le_of_le_one_right he.le hh').trans he')
  obtain ⟨E,hE,h₁⟩ := hf'
  obtain ⟨F,hF,h₂⟩ := hramp k hk hl hr _ hγ hγ'
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox w hw i b hpeak y m hy oy z hz
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  have hs := sampleSites_finite 0 0 (u*k) hu
  obtain ⟨y',hy',he'⟩ := hx.toll_bend_near hs ox hpeak.2.1 hy oy (h₁ p hpE hx ox hw hpeak)
  have h₃ := h₂ p hpF (hx.turnNear_of_best hs ox hγ.le) hy' z
    ⟨hz.1,hz.2.trans (hx.site hpeak.2.1).2.2⟩
  rw [hy'.1.rampHeight_prefix hy (by omega) he' hz] at h₃
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs,mul_pow,sq_sqrt hγ.le] at h₄
  have h₅ : C^2*e ≤ ε := (le_div_iff₀' (by positivity : 0 < C^2)).mp (min_le_right ..)
  exact h₄.trans (by rw [← mul_assoc,← mul_assoc]; gcongr)

end OracleCount.GridCone
