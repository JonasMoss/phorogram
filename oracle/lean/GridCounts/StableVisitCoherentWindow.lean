module
public import GridCounts.StableVisitStageBalance
public import GridCounts.StableVisitBlocksMany
public import GridCounts.StableBridgeNear
import Mathlib.Tactic

/-! # Persistence of signed count discrepancies under subdivision

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the prices and scales before sampling. The price bound and the
count thresholds are independent of the requested accuracy in share,
the subdivision factors and the base block size.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_coherent {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ A > (0:ℝ), ∃ c > (0:ℝ), ∃ d > (0:ℝ), ∃ a > (0:ℝ),
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ H > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β β' : ℝ, |β| ≤ a → |β'| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let b := B/t^2
        ∀ η : ℝ, 0 < η → ∀ D : ℕ, H < D*η →
        ∀ N : ℕ, N₀ ≤ N → ∀ M : ℕ → ℕ, (∀ i, 0 < M i) →
        (∀ i < D, (visitStage N M (i+1):ℝ)*b ≤ 1) →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u β p x j → BridgeOpt k u β' p y m →
            ∃ r < N, ∃ i < D, let n := visitStage N M i
              |(m:ℝ)-j-visitCoherentSum b n (M i) r (d*√((↑(n*M i):ℝ)*B)) A c η x j y m|
                ≤ ε*t := by
  let e := ε/23
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/4 := by positivity
  obtain ⟨B,hB,A,hA,a,ha,δ,hδ,hdom⟩ := stable_visit_domination hR he hq'
  obtain ⟨K,hK,hblocks⟩ := stable_visit_blocks_many hR hq'
  obtain ⟨J,hJ,hsg⟩ := stable_signed hR hq'
  obtain ⟨g,hg,hg'⟩ := ((hsg δ hδ).and self_mem_nhdsWithin).exists
  change 0 < g at hg'
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (4*J/e)
  have hn₀ : 0 < N₀ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN₀.le)
  refine ⟨B,hB,A,hA,e/J,by positivity,e/(2*A*K),by positivity,min a g,lt_min ha hg',
    N₀,hn₀,2*J/e,by positivity,?_⟩
  filter_upwards [hdom,hblocks,hg,stable_large_scale.eventually_ge_atTop (A/e),
    self_mem_nhdsWithin] with u hdom hblocks hg ht' hu k hk hl hr β β' hβ hβ' t b η hη D hD N hN M hM hnb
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
  have hD' : 2*J < (D:ℝ)*(e*η) := by
    rw [show (D:ℝ)*(e*η) = D*η*e by ring]
    exact (div_lt_iff₀ he).mp hD
  have hd : 0 < D := by
    have hp := (show 0 < 2*J/e by positivity).trans hD
    exact Nat.cast_pos.mp (pos_of_mul_pos_left hp hη.le)
  obtain ⟨G,hG,hb'⟩ := hblocks k hk hl hr D hd b hb (fun i => visitStage N M (i+1))
    fun i hi => ⟨visitStage_pos hn hM _,hnb i hi⟩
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
  obtain ⟨I,hI,hI',hg⟩ := hb' p (fun h => hp (.inr (.inl h)))
  obtain ⟨r,hr,i,hi,hloss⟩ := dx.stage dy rx ry hb hA he ht hJ hK hj hm hat hn hne hM hη
    hD' hI hI' (fun i hi => hg i hi (nx.mono (min_le_right _ _)))
    (fun i hi => hg i hi (ny.mono (min_le_right _ _)))
  refine ⟨r,hr,i,hi,?_⟩
  have hscale (P : ℕ) : e/(2*A*K)*t*√(P*b) = e/(2*A*K)*√(P*B) := by
    unfold b
    rw [← mul_div_assoc,sqrt_div (by positivity),sqrt_sq ht.le]
    field_simp
  dsimp only at hloss ⊢
  rw [hscale,show 23*e = ε by unfold e; ring] at hloss
  exact hloss

end OracleCount.GridCone
