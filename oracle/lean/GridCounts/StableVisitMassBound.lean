module
public import GridCounts.StableVisitMass
public import GridCounts.StableVisitMassCover
public import GridCounts.StableVisitMassScale
public import GridCounts.StableSignedVisitMesh
import Mathlib.Tactic

/-! # Clipped duration relative to a signed optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Expand each reference interval on both sides by three cell widths.
Only gaps longer than the clipping width can contribute to expansion.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem Route.visitMass_diff {u L D d v Z : ℝ} {W f : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ}
    (hx : Route (latticeSites 0 u) 0 L x j) (ho : BestPath (latticeSites 0 u) (fee W id v) x j)
    (hy : Route (latticeSites 0 u) 0 L y m) (hD : 0 < D) (hd : 0 < d) (hZ : Z ≤ d)
    (hf : Monotone f) (hl : ∀ a c : ℝ, |f a-f c| ≤ |a-c|) :
    longBridgeMass f d y m - longBridgeMass f d x j ≤
      6*D*(1+((wideStarts Z 1 x j).card:ℝ)) +
        (((occupiedCells D y m).filter (deepVisitAt u L D v W)).card:ℝ)*(D+d) := by
  have hs : wideStarts d 1 x j ⊆ wideStarts Z 1 x j := by
    intro i hi
    obtain ⟨hi,c,b,h₁,h₂,h₃,h₄,h₅,h₆⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,c,b,h₁,h₂,h₃,h₄,h₅,hZ.trans_lt h₆⟩
  have hsub : ((wideStarts d 1 x j).card:ℝ) ≤ (wideStarts Z 1 x j).card :=
    Nat.cast_le.mpr (card_le_card hs)
  have he : (⋃ i ∈ range (j+1), Set.Ico (f (x i-3*D)) (f (x i+d+3*D))) =
      visitMassSet (fun z => f (z-3*D)) (d+2*(3*D)) x j := by
    unfold visitMassSet
    exact Set.iUnion_congr fun i => Set.iUnion_congr fun _ => by
      dsimp only
      rw [show x i+(d+2*(3*D))-3*D = x i+d+3*D by ring]
  have h := hx.visit_mass_cover ho hy hD hd hf hl
  change volume.real (visitMassSet f d y m) ≤ _ at h
  rw [he,hy.visitMassSet_real hf hd] at h
  have h' := hx.visitMassSet_expand hf hl hd (by positivity : 0 < 3*D)
  rw [hx.visitMassSet_real hf hd] at h'
  linarith only [h,h',mul_le_mul_of_nonneg_left hsub hD.le]

theorem stable_visit_mass_bound {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ T : ℝ in atTop, ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ β : ℝ, |β| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id (linePrice u β)) x j →
          turnNear S 0 (u*k) (δ*u) (linePath p) y m →
          ∀ d ∈ Icc (T^8/t^2) (T^10/t^2), ∀ f : ℝ → ℝ, Monotone f →
            (∀ z w, |f z-f w| ≤ |z-w|) →
            longBridgeMass f d y m - longBridgeMass f d x j ≤ ε*√(T^8/t^2) := by
  obtain ⟨K,hK,hw⟩ := stable_wide_starts hR (half_pos hq)
  obtain ⟨H,hH,hh⟩ := stable_signed_visit_mesh hR (half_pos hq)
  filter_upwards [hh,visit_mass_scale hK hH hε,eventually_ge_atTop (1:ℝ)]
    with T he hscale hT
  obtain ⟨a,ha,δ,hδ,hvisit⟩ := he
  have hT' := zero_lt_one.trans_le hT
  refine ⟨min a 1,lt_min ha one_pos,δ,hδ,?_⟩
  filter_upwards [hvisit,hw,stable_large_scale.eventually_ge_atTop (T^5),
    stable_large_scale.eventually_ge_atTop (4*R),self_mem_nhdsWithin]
    with u hvisit hw ht' ht'' hu k hk hl hr β hβ t S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hd' : T^10/t^2 ≤ 1 := (div_le_one (by positivity)).mpr (by
    rw [show T^10 = (T^5)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) ht' 2)
  have hz : T^8/t^2 ≤ 1 := (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ hT (by decide : 8 ≤ 10)) (sq_nonneg t)).trans hd'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  let D := (⌈(T^6/t^2)/u⌉₊ : ℝ)*u
  obtain ⟨hD,hD',E,hE,he⟩ := hvisit k hk hl hr β h₁
  obtain ⟨F,hF,hf⟩ := hw k hk hl hr _ (by positivity) hz
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp x y j m hx ho hy d hd f hm hLip
  have hD₀ : 0 < D := lt_of_lt_of_le (by positivity : 0 < T^6/t^2) hD
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity : 0 < T^8/t^2) hd.1
  have he' := he p (fun h => hp (.inl h)) hy
  have hf' := hf p (fun h => hp (.inr h)) 1 one_pos (signedHit_near hu hr ht'' h₂ hx ho)
  rw [Nat.cast_one,mul_one] at hf'
  refine (hx.visitMass_diff ho hy.1 hD₀ hd₀ hd.1 hm hLip).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf') (by positivity))
    (mul_le_mul_of_nonneg_right he' (by positivity))).trans
    (hscale t D d ht hD hD' hd.1 hd.2 (hd.2.trans hd'))

end OracleCount.GridCone
