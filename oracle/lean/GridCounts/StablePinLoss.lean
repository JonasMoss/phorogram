module
public import GridCounts.StablePinPack
public import GridCounts.StableOrderLimit
public import GridCounts.StableLong
import Mathlib.Tactic

/-! # How many reference knots can be lost after pinning long bins?

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An ordered run of missing knots cannot touch a prescribed endpoint.
Therefore every such start belongs to a run of short bins, even
when the competing route introduces many additional knots.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem Route.pin_ordered {S : Set ℝ} {l r D : ℝ} {x y : ℕ → ℝ} {j m : ℕ}
    (hy : Route S l r y m) (hp : pinsWide D x j y m)
    (W : ℝ → ℝ) (h : ℝ) (M : ℕ) :
    orderedKnots W h M x j y m ⊆ shortRuns D M x j := by
  intro i hi
  obtain ⟨hi,hij,σ,_,ha⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨(mem_filter.mp hi).1,hij,?_⟩
  intro v hv hv'
  by_contra! hw
  obtain ⟨k,hk,he⟩ := (hp v (by omega) hw).1
  have h := (ha (v-(i+1)) (by omega)).1
  rw [show i+(v-(i+1))+1 = v by omega] at h
  obtain ⟨b,hb,hl,hr,_⟩ := h
  rcases le_or_gt k b with hkb|hkb
  · exact hl.not_ge (he.symm.trans_le (hy.mono.monotoneOn hk hb.le hkb))
  exact hr.not_ge ((hy.mono.monotoneOn (show b+1 ≤ m from hb) hk hkb).trans_eq he)

theorem stable_pin_loss {R ε q : ℝ} (hR : 1 ≤ R) (B : ℝ)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            turnNear S 0 (u*n) (δ*L*u) (linePath p) y m →
            pinsWide (B/t^2) x j y m → ((missedKnots x j y m).card:ℝ) ≤ ε*L*t := by
  obtain ⟨g,hg,hs⟩ := stable_long hR (half_pos hε) (half_pos hq)
  obtain ⟨d,hs,hd⟩ := (hs.and ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop B)).exists
  let M := 2^d*(d+1)^4
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨c,_,δ,hδ,ho⟩ := stable_ordered hR hM (half_pos hε) (half_pos hq)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs,ho,self_mem_nhdsWithin] with u hs ho hu n hn hl hr
  change 0 < u at hu
  intro L t S
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hD : B/t^2 ≤ 2^(2*d)/t^2 :=
    div_le_div_of_nonneg_right (hd.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
  obtain ⟨E,hE,he⟩ := hs n hn hl hr
  obtain ⟨F,hF,hf⟩ := ho n hn hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx hb hy hpin
  have hh := he p (fun h => hp (Or.inl h)) (hx.turnNear_of_best
    (sampleSites_finite _ _ _ hu) hb (show 0 ≤ g*L*u by positivity))
  have h₁ := hf p (fun h => hp (Or.inr h)) hx hb hy
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (hy.1.pin_ordered (hpin.mono hD) (linePath p) (c/t^4) M))
  have h₃ : ((orderedKnots (linePath p) (c/t^4) M y m x j).card:ℝ) ≤
      (missedKnots y m x j).card := Nat.cast_le.mpr (card_filter_le _ _)
  unfold L t M at *
  linarith only [hh,h₁,h₂,h₃]

end OracleCount.GridCone
