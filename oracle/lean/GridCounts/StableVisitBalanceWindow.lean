module
public import GridCounts.StableVisitBalance
public import GridCounts.StableBridgeNear
import Mathlib.Tactic

/-! # Where the signed count gap can occur

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the constants before the mesh and the block length. In blocks
of N B fine widths retain only comparable counts of size at least a
fixed multiple of √(N B) with a fixed relative gap. Both paths use
the same offset and the absolute loss is small.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_balance {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ A > (0:ℝ), ∃ c > (0:ℝ), ∃ d > (0:ℝ), ∃ a > (0:ℝ),
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β β' : ℝ, |β| ≤ a → |β'| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let b := B/t^2
        ∀ N : ℕ, N₀ ≤ N → (N:ℝ)*b ≤ 1 →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u β p x j → BridgeOpt k u β' p y m →
            ∃ r < N, visitRemainder b N r (d*√(N*B)) A c x j y m ≤ ε*t ∧
              |(m:ℝ)-j-visitBalance b N r (d*√(N*B)) A c x j y m| ≤ ε*t := by
  let e := ε/22
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/4 := by positivity
  obtain ⟨B,hB,A,hA,a,ha,δ,hδ,hdom⟩ := stable_visit_domination hR he hq'
  obtain ⟨K,hK,hblocks⟩ := stable_visit_blocks hR hq'
  obtain ⟨J,hJ,hsg⟩ := stable_signed hR hq'
  obtain ⟨g,hg,hg'⟩ := ((hsg δ hδ).and self_mem_nhdsWithin).exists
  change 0 < g at hg'
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (4*J/e)
  have hn₀ : 0 < N₀ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN₀.le)
  refine ⟨B,hB,A,hA,e/J,by positivity,e/(2*A*K),by positivity,min a g,lt_min ha hg',
    N₀,hn₀,?_⟩
  filter_upwards [hdom,hblocks,hg,stable_large_scale.eventually_ge_atTop (A/e),
    self_mem_nhdsWithin] with u hdom hblocks hg ht' hu k hk hl hr β β' hβ hβ' t b N hN hnb
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hb : 0 < b := by unfold b; positivity
  have hn := hn₀.trans_le hN
  have hne := (div_le_iff₀ he).mp (hN₀.le.trans (Nat.cast_le.mpr hN))
  have hat : A ≤ e*t := (div_le_iff₀' he).mp ht'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hβ'
  obtain ⟨E,hE,hx⟩ := hdom k hk hl hr β h₁
  obtain ⟨F,hF,hy⟩ := hdom k hk hl hr β' h₃
  obtain ⟨G,hG,hb'⟩ := hblocks k hk hl hr b hb N hn hnb
  obtain ⟨H,hH,hs⟩ := hg k hk hl hr
  refine ⟨(E ∪ F) ∪ (G ∪ H),(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF))
    ((measureReal_union_le _ _).trans (add_le_add hG hH))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hxo hyo
  have ox := bestPath_bridgeField.mp hxo.2.2
  have oy := bestPath_bridgeField.mp hyo.2.2
  have rx := ox.route hxo.1 hxo.2.1
  have ry := oy.route hyo.1 hyo.2.1
  obtain ⟨hj,nx⟩ := hs p (fun h => hp (.inr (.inr h))) h₂ rx ox
  obtain ⟨hm,ny⟩ := hs p (fun h => hp (.inr (.inr h))) h₄ ry oy
  have dx := hx p (fun h => hp (.inl (.inl h))) rx ox (ny.mono (min_le_left _ _))
  have dy := hy p (fun h => hp (.inl (.inr h))) ry oy (nx.mono (min_le_left _ _))
  have wx := hb' p (fun h => hp (.inr (.inl h))) (nx.mono (min_le_right _ _))
  have wy := hb' p (fun h => hp (.inr (.inl h))) (ny.mono (min_le_right _ _))
  obtain ⟨r,hr,hloss⟩ := dx.remainder dy rx ry hb hA he ht hJ hK hj hm hat hn hne wx wy
  have hscale : e/(2*A*K)*t*√(N*b) = e/(2*A*K)*√(N*B) := by
    unfold b
    rw [← mul_div_assoc,sqrt_div (by positivity),sqrt_sq ht.le]
    field_simp
  change visitRemainder b N r (e/(2*A*K)*t*√(N*b)) A (e/J) x j y m ≤ 22*e*t at hloss
  rw [hscale,show 22*e = ε by unfold e; ring] at hloss
  exact ⟨r,hr,hloss,(visitBalance_error _ _ _ _ _ _ _ _ _ _).trans hloss⟩

end OracleCount.GridCone
