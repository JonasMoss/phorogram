module
public import GridCounts.StableScaleTail
import Mathlib.Tactic

/-! # A common count gap for the residual tail on an interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The price can range over any prescribed multiplicative factor, selected
before the mesh. At each price the surviving tail divided by the fee
agrees to the prescribed tolerance with the same finite-window gap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {n : ℕ} {u h b ε q r R ρ : ℝ} {p : Path × Path}

theorem scaleLoss_gain (hn : 0 < n) (hu : 0 < u) (hh : 0 < h)
    (hr : 0 < r) (hε : 0 < ε)
    (hp : scaleLoss n u h ρ p ≤ (r*ε)*((n:ℝ)*u*(1/u)^((1:ℝ)/5)))
    (hb : b ∈ Icc (r*h) h) :
    0 ≤ linePrice u b * lineBinsGap n u h p - priceGain n u b p ∧
    linePrice u b * lineBinsGap n u h p - priceGain n u b p ≤ b*ε*((n:ℝ)*u)*u := by
  have hb₀ := (mul_pos hr hh).trans_le hb.1
  have hm := scale_count_anti hn hu p
  have he : lineBinsGap n u b p ≤ lineBinsGap n u h p :=
    sub_le_sub (hm (neg_le_neg hb.2)) (hm hb.2)
  have hv : 0 < linePrice u b := by unfold linePrice; positivity
  have hw : 0 < linePrice u h := by unfold linePrice; positivity
  refine ⟨(priceGain_bounds hn hu b ρ p).1.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left he hv.le) le_rfl),?_⟩
  have h₁ := (priceGain_bounds hn hu h ρ p).2.trans (mul_le_mul_of_nonneg_left hp hw.le)
  rw [← mul_assoc (r*ε),linePrice_window hu] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hb.1 (by positivity : 0 ≤ ε*((n:ℝ)*u)*u)
  linarith only [priceGain_support hn hu p h b,h₁,h₂]

theorem stable_scale_profile (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q)
    (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) r, ∃ N : ℕ, ∃ c > (0:ℝ), ∀ B > (0:ℝ), ∀ C ≥ B,
      ∃ a₀ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
        0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R → ∀ a ∈ Set.Ioc (0:ℝ) a₀, ∃ i < N,
        let h := ρ^i*a
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∀ b ∈ Icc (r*h) h,
              let v := linePrice u b
              let U := tollTail S 0 (u*n) (linePath p) (B/t^2) (C/t^2) x j v (c*√B*v)
              0 ≤ lineBinsGap n u h p - U/v ∧ lineBinsGap n u h p - U/v ≤ ε*L*t := by
  obtain ⟨ρ,hρ,N,hs⟩ := stable_scale_pick (mul_pos hr (half_pos hε)) (half_pos hq) hr
  rw [min_eq_left hr'] at hρ
  obtain ⟨c,hc,hg⟩ := stable_toll_gain hR (half_pos hε) (half_pos hq)
  refine ⟨ρ,hρ,N,c,hc,?_⟩
  intro B hB C hC
  obtain ⟨a₀,ha₀,hw⟩ := hg B hB C hC
  refine ⟨min a₀ 1,lt_min ha₀ one_pos,?_⟩
  filter_upwards [hw,hs,self_mem_nhdsWithin] with u hw hs hu n hn hl hL a ha
  change 0 < u at hu
  obtain ⟨i,hi,hf⟩ := hs n hn hl a ⟨ha.1,ha.2.trans (min_le_right _ _)⟩
  refine ⟨i,hi,?_⟩
  intro h L t S
  obtain ⟨E,hE,he⟩ := hw n hn hl hL
  refine ⟨E ∪ _,(measureReal_union_le _ _).trans ((add_le_add hE hf).trans_eq
    (add_halves q)),?_⟩
  intro p hp x j hx hx' b hb v U
  have hh := mul_pos (pow_pos hρ.1 i) ha.1
  have hb₀ := (mul_pos hr hh).trans_le hb.1
  have hv : 0 < v := by unfold v linePrice; positivity
  have hb' : b ≤ a₀ := hb.2.trans ((mul_le_of_le_one_left ha.1.le
    (pow_le_one₀ hρ.1.le (hρ.2.le.trans hr'))).trans (ha.2.trans (min_le_left _ _)))
  have h₁ := he p (fun h => hp (.inl h)) hx hx' b ⟨hb₀.le,hb'⟩
  have h₂ := scaleLoss_gain (ρ:=ρ) (p:=p) hn hu hh hr (half_pos hε)
    (not_lt.mp fun h => hp (.inr h)) hb
  have hc' : 0 ≤ v*lineBinsGap n u h p-U ∧ v*lineBinsGap n u h p-U ≤ v*(ε*L*t) := by
    dsimp only [v,U,L,t,S]
    rw [linePrice_window hu]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  rw [← mul_div_cancel_left₀ (lineBinsGap n u h p) hv.ne',← sub_div]
  exact ⟨div_nonneg hc'.1 hv.le,(div_le_iff₀ hv).mpr (hc'.2.trans_eq (mul_comm _ _))⟩

end OracleCount.GridCone
