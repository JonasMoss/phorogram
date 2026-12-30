module
public import GridCounts.StableTollCurve
import Mathlib.Tactic

/-! # Any fixed microscopic cutoff between imposed visits

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Select a scale before sampling. The cost of requiring a set of knots
controls the sum of the clipped savings between them, for both signs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h b ε q r R ρ : ℝ} {n j : ℕ} {p : Path × Path} {x : ℕ → ℝ}

theorem stable_toll_clip (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∃ a₀ > (0:ℝ), ∀ H > (0:ℝ),
      ∃ ρ ∈ Set.Ioo (0:ℝ) (min r 1), ∃ N : ℕ,
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        ∀ a ∈ Set.Ioc (0:ℝ) a₀, ∃ i < N,
        let h := ρ^i*a
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∀ b ∈ Icc (r*h) (h/2), ∀ v : ℝ, v = -linePrice u b ∨ v = linePrice u b →
            ∀ A : Finset ℝ, 0 ∈ A → viaSites A x j →
              let W := linePath p
              tollClip A (u*n) (H/t^6) (tollMeter S 0 W x j v) ≤
                b*ε*L*u + (c*H+1)*tollThrough S 0 (u*n) W v A := by
  obtain ⟨a₀,ha₀,g,hg,hw⟩ := stable_toll_cover hR (show 0 < ε/4 by positivity) (half_pos hq)
  refine ⟨2/g,by positivity,min a₀ 1,by positivity,?_⟩
  intro H hH
  let D := H/g
  have hD : 0 < D := by unfold D; positivity
  let δ := ε/4/D
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ,hρ,N,hs⟩ := stable_scale_pick (mul_pos hr hδ) (half_pos hq) hr
  refine ⟨ρ,hρ,N,?_⟩
  filter_upwards [hw,hs,self_mem_nhdsWithin] with u hw hs hu n hn hl hL a ha
  change 0 < u at hu
  obtain ⟨i,hi,hf⟩ := hs n hn hl a ⟨ha.1,ha.2.trans (min_le_right _ _)⟩
  refine ⟨i,hi,?_⟩
  intro h L t S
  obtain ⟨E,hE,he⟩ := hw n hn hl hL
  refine ⟨E ∪ _,(measureReal_union_le _ _).trans ((add_le_add hE hf).trans_eq
    (add_halves q)),?_⟩
  intro p hp x j hx ox b hb v hv A h₀ hA W
  have hh := mul_pos (pow_pos hρ.1 i) ha.1
  have hb₀ := (mul_pos hr hh).trans_le hb.1
  have hb' : b ≤ a₀ := (hb.2.trans (half_le_self hh.le)).trans
    ((mul_le_of_le_one_left ha.1.le (pow_le_one₀ hρ.1.le (hρ.2.le.trans (min_le_right ..)))).trans
      (ha.2.trans (min_le_left _ _)))
  have hd := hx.toll_curve (ρ:=ρ) hn hu hh hr hδ (not_lt.mp fun h => hp (.inr h)) ox hb hv
  obtain ⟨β,hβ,hv'⟩ : ∃ β, |β| = b ∧ v = linePrice u β := by
    rcases hv with h|h
    · exact ⟨-b,by rw [abs_neg,abs_of_pos hb₀],by rw [h,linePrice,linePrice]; ring⟩
    exact ⟨b,abs_of_pos hb₀,h⟩
  obtain ⟨s,B,M,hc,hm⟩ := he p (fun h => hp (.inl h)) hx ox β (hβ.trans_le hb')
  have ht := hc.clip (sampleSites_finite 0 0 (u*n) hu) (by positivity) hD.le hx ox hm h₀ hA
  have hw' : |v| = linePrice u b := by
    rw [hv',linePrice,abs_mul,hβ,abs_of_pos (by positivity : 0 < (u^3)^((2:ℝ)/5))]
    rfl
  dsimp only at ht hd
  rw [← hv',hw',show D*(g/((1/u)^((1:ℝ)/5))^6) = H/((1/u)^((1:ℝ)/5))^6 by
    unfold D; field_simp] at ht
  have heq : 2*(ε/4*L*t)*linePrice u b = b*(ε/2)*L*u := by
    rw [show 2*(ε/4*L*t)*linePrice u b = linePrice u b*(ε/2*L*t) by ring]
    unfold t
    rw [linePrice_window hu]
  have heq' : D*(2*(b*δ*L*u)) = b*(ε/2)*L*u := by unfold δ; field_simp; ring
  rw [show 2/g*H = 2*D by unfold D; ring]
  dsimp only [L,t,S,W] at *
  linarith only [ht,mul_le_mul_of_nonneg_left hd hD.le,heq,heq']

end OracleCount.GridCone
