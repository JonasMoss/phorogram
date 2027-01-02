module
public import GridCounts.StableSlideLimit
public import GridCounts.StableSlideShift
import Mathlib.Tactic

/-! # The uniform slide estimate without a position restriction

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At the long-bin scale, using all possible offsets costs a factor 2^d. The position of each eligible knot and the path used to witness its dispute may depend on the entire Brownian sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_slide_knots_many {R G q : ℝ} (hR : 1 ≤ R) (hG : 0 < G) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*d)/t^2
      let γ := G/t^6
      ∃ h > (0:ℝ),
        let L := 2^d*h
        1/(2^(6*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(6*d)*t^2) ∧ L ≤ D ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          ∀ I : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
              ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
                turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
                ((I.biUnion fun a => slideKnots (latticeSites 0 u) (u*k) D γ h L
                  (fun i W => v i W+a) w x j).card:ℝ) ≤ K*(I.card+1)*t/2^(5*d) := by
  obtain ⟨K,hK,h₁⟩ := stable_slide_shift_many hR hq
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [slide_scale hG,eventually_ge_atTop (2:ℕ),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (64*G+2)] with d hd hd' hG'
  filter_upwards [hd,h₁,self_mem_nhdsWithin] with u hs hc hu
  change 0 < u at hu
  intro t D γ
  have ht : 0 < t := by unfold t; positivity
  have hγ : 0 ≤ γ := by unfold γ; positivity
  let n : ℕ := 2^(9*d)
  obtain ⟨m,hg,hsmall,hb,hgap,hJ,hl,hr⟩ := hs
  let g := (m:ℝ)*u
  let h := n*g
  have hn : 0 < n := by unfold n; positivity
  have hh : 0 < h := mul_pos (by positivity) hg
  refine ⟨h,hh,?_⟩
  intro L
  have hD : L ≤ D := by
    refine hr.trans ?_
    unfold D
    calc
      _ ≤ (64*G+2)/t^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))
      _ ≤ _ := div_le_div_of_nonneg_right (hG'.trans
        (pow_le_pow_right₀ (by norm_num) (by omega : d ≤ 8*d))) (sq_nonneg t)
  have hN : 3 ≤ (2:ℕ)^d :=
    le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hd')
  have hL : L = ((2^d:ℕ):ℝ)*h := by push_cast; rfl
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₀ hk' I v hv
  obtain ⟨E,hE,he⟩ := hc k hk h₀ hk' hg hγ hn (m:=m) rfl (h:=h) rfl hN hL
    hsmall hb hD hgap hJ I v hv
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  have hrate := slide_rate (show 0 < K*(I.card+1)*2^d by positivity) ht (d:=d) (L:=L) hl
  refine (he w hw hx).trans ?_
  rw [show (n:ℝ) = 2^(9*d) by unfold n; push_cast; rfl]
  push_cast
  refine (add_le_add hrate hrate).trans_eq ?_
  rw [show 6*d = 5*d+d by omega,pow_add]
  field_simp
  ring

theorem stable_slide_knots {R G q : ℝ} (hR : 1 ≤ R) (hG : 0 < G) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*d)/t^2
      let γ := G/t^6
      ∃ h > (0:ℝ),
        let L := 2^d*h
        1/(2^(6*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(6*d)*t^2) ∧ L ≤ D ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
              ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
                turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
                ((slideKnots (latticeSites 0 u) (u*k) D γ h L v w x j).card:ℝ) ≤ K*t/2^(5*d) := by
  obtain ⟨K,hK,h⟩ := stable_slide_knots_many hR hG hq
  refine ⟨K*2,by positivity,?_⟩
  filter_upwards [h] with d hd
  filter_upwards [hd] with u hu
  intro t D γ
  obtain ⟨h,hh,hl,hr,hD,he⟩ := hu
  refine ⟨h,hh,?_⟩
  intro L
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₀ hk' v hv
  simpa [D,γ,L,t,one_add_one_eq_two] using he k hk h₀ hk' {0} v hv

end OracleCount.GridCone
