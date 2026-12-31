module
public import GridCounts.StableVisitRealized
import Mathlib.Tactic

/-! # Sparse exchange witnesses on one window

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the total mark budget before the guard density. The width and
the candidate bound then precede the density parameter and the mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

def visitRegular (k : ℕ) (u D K J H κ v T n e β M : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
    ((j+m:ℕ):ℝ) ≤ M ∧ visitMeetBound u D v K T (linePath p) x j ∧
    ∃ I, visitCapture u (u*k) D K J H κ n e (linePath p) x j y m I

theorem stable_visit_regular {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ ρ > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ v > (0:ℝ), ∀ κ > (0:ℝ), ∃ a > (0:ℝ), a ≤ v ∧ K*a ≤ Q^3 ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero k], 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          visitRegular k u (Q/t^2) K J H κ (linePrice u v)
            (ε*L*t) (ρ*t) (ε*t) β (C*t) p := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨C,hC,hs⟩ := stable_signed hR hq'
  obtain ⟨s,hs,hs'⟩ := ((hs 1 one_pos).and self_mem_nhdsWithin).exists
  change 0 < s at hs'
  refine ⟨C+C,by positivity,?_⟩
  intro ρ hρ
  obtain ⟨Q,hQ,K,hK,J,hJ,H,hH,hc⟩ := stable_visit_capture hR hε hρ hq'
  obtain ⟨v,hv,hm⟩ := stable_visit_meet_bound hR hQ hK hε hq'
  refine ⟨Q,hQ,K,hK,J,hJ,H,hH,v,hv,?_⟩
  intro κ hκ
  obtain ⟨a,ha,hKa,hc⟩ := hc κ hκ
  refine ⟨min a (min s v),lt_min ha (lt_min hs' hv),(min_le_right _ _).trans (min_le_right _ _),
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le).trans hKa,?_⟩
  filter_upwards [hc,hm,hs,self_mem_nhdsWithin] with u hc hm hs hu k hk hl hr β hβ t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hk' : 0 < k := NeZero.pos k
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  obtain ⟨F,hF,hf⟩ := hc k hk' hl hr β h₁
  obtain ⟨G,hG,hg⟩ := hm k hk' hl hr
  obtain ⟨V,hV,hw⟩ := hs k hk' hl hr
  refine ⟨F ∪ (G ∪ V),(measureReal_union_le _ _).trans ((add_le_add hF
    ((measureReal_union_le _ _).trans (add_le_add hG hV))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx hy
  have ox := bestPath_bridgeField.mp hx.2.2
  have oy := bestPath_bridgeField.mp hy.2.2
  have nx := ox.route hx.1 hx.2.1
  have ny := oy.route hy.1 hy.2.1
  have hcount := hw p (fun h => hp (.inr (.inr h)))
  constructor
  · rw [Nat.cast_add,add_mul]
    exact add_le_add (hcount (β:=0) (by simpa using hs'.le) nx ox).1 (hcount h₂ ny oy).1
  rw [show linePrice u 0 = 0 by simp [linePrice]] at ox
  exact ⟨hg p (fun h => hp (.inr (.inl h))) nx ox,hf p (fun h => hp (.inl h)) hx hy⟩

theorem stable_visit_realized {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ ρ > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ v > (0:ℝ), ∀ κ > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero k], 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            ((j+m:ℕ):ℝ) ≤ C*t ∧ visitRealized (k:=k) u (Q/t^2) K J H κ (linePrice u v)
              (ε*L*t) (ρ*t) (ε*t) p x j y m := by
  obtain ⟨C,hC,h⟩ := stable_visit_regular hR hε hq
  refine ⟨C,hC,?_⟩
  intro ρ hρ
  obtain ⟨Q,hQ,K,hK,J,hJ,H,hH,v,hv,hr⟩ := h ρ hρ
  refine ⟨Q,hQ,K,hK,J,hJ,H,hH,v,hv,?_⟩
  intro κ hκ
  obtain ⟨a,ha,hv',hKa,hw⟩ := hr κ hκ
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu k hk hl hr β hβ t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨F,hF,hf⟩ := hw k hl hr β hβ
  refine ⟨F,hF,?_⟩
  intro p hp x y j m hx hy
  obtain ⟨hc,hg,I,hi⟩ := hf p hp hx hy
  refine ⟨hc,hi.realize hu (by positivity) hJ hx hy hg ?_
    (visit_tube_price hu ht rfl hK (hβ.trans ((le_div_iff₀' hK).mpr hKa)))⟩
  rw [linePrice,linePrice,abs_mul,abs_of_pos (by positivity : 0 < (u^3)^((2:ℝ)/5))]
  exact mul_le_mul_of_nonneg_right (hβ.trans hv') (by positivity)

end OracleCount.GridCone
