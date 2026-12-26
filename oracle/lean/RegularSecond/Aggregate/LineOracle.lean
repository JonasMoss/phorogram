module

public import RegularSecond.Aggregate.LineSelection

public import RegularSecond.Aggregate.LineCurvature

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

namespace Anchored
open LineSpline
open Spline (menu_ord ord_small)
variable {v : ℝ → ℝ} {C c η : ℝ} {U Ω : Set ℝ} {k : ℕ → ℝ → ℝ → ℝ}


theorem small (D : LineSpline.Dens U f v C) {Y : Draw → ℝ} (h : Remainder f Y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Integrable (fun X => Y ⟨n,X⟩) (sampleLaw f n) ∧
      ∫ X, Y ⟨n,X⟩ ∂sampleLaw f n ≤ ε * lineScale f v n := by
  obtain ⟨_,L,_,hl⟩ := h
  filter_upwards [hl, eventually_ge_atTop 1,
    line_small D (L * (√((slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ)))⁻¹) he]
    with n h hn hs
  exact ⟨h.1,h.2.trans (by rw [Spline.five_sixths D.energy_pos hn,← mul_assoc]; exact hs)⟩

/-- Comparison with the better of the rounded optimum and a challenger.
The curvature charge absorbs the unknown gap of the winner. -/
private theorem absorb {x y a b B T : ℝ} (he : 0 < η) (he1 : η ≤ 1/4)
    (hb : 0 ≤ B) (ht : 0 ≤ T) (hy : y ≤ T)
    (ha : a/2 ≤ x + B + T) (hc : b/2 ≤ B + T) (hx : x ≤ η*(a+b)+y) :
    x ≤ 8*η*B + 4*T := by
  by_cases h : 0 ≤ x
  · linarith only [hx,hy,mul_le_mul_of_nonneg_left ha he.le,
      mul_le_mul_of_nonneg_left hc he.le,mul_le_mul_of_nonneg_right he1 ht,
      mul_le_mul_of_nonneg_right he1 h]
  · exact (le_of_not_ge h).trans (by positivity)

private theorem compare_all {n : ℕ} {F B R Y Z : ℝ} {p k : ℕ} {L G : ℕ → ℝ}
    (he : 0 < η) (he1 : η ≤ 1/4) (hb : 0 ≤ B) (hr : 0 ≤ R) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hp : p ∈ menu n) (hk : k ∈ menu n) (hu : L k ≤ F + R)
    (hc : ∀ m ∈ menu n, F + G m / 2 ≤ L m + B + Z)
    (ho : ∀ m, 0 < m → m ∉ menu n → F ≤ L m + Z)
    (hs : ∀ j ∈ menu n, L p ≤ L j + η*(G p + G j) + Y) :
    ∀ m, 0 < m → L p ≤ L m + (8*η*B + 5*(R + Y + Z)) := by
  intro m hm
  have hex : ∃ j ∈ menu n, L j ≤ F + R ∧ L j ≤ L m + (R + Y + Z) := by
    by_cases h : m ∈ menu n
    · rcases le_total (L m) (L k) with h1 | h1
      · exact ⟨m,h,h1.trans hu,by linarith⟩
      · exact ⟨k,hk,hu,by linarith⟩
    · exact ⟨k,hk,hu,by linarith [ho m hm h]⟩
  obtain ⟨j,hj,h1,h2⟩ := hex
  have h3 := absorb (x := L p - L j) (a := G p) (b := G j) (y := Y) (T := R + Y + Z)
    he he1 hb (by positivity) (by linarith) (by linarith [hc p hp])
    (by linarith [hc j hj]) (by linarith only [hs j hj])
  linarith only [h2,h3]

theorem reference_loss (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {g : ℝ → ℝ}
    (he : g =ᵐ[volume] f) (hv : v =ᵐ[volume] f') (D : LineSpline.Dens U g v C)
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ j ∈ menu n, ∃ R : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw g n) ∧
      (∫ X, R X ∂sampleLaw g n) ≤ 3*η*lineScale g v n ∧
      ∀ X, lossAt g j X ≤ floorRisk (LineSpline.pr v) n + R X := by
  have ha := D.energy_pos
  filter_upwards [hf.loss_dev hΩ hη,ceil_facts ha,near_menu ha,risk_approx D hη,
    line_small D 4 hη,(tendsto_bestCount ha).eventually_ge_atTop 1,
    eventually_gt_atTop 0,line_pos D] with n hd hc hm hr hs h1 hn hγ
  let M := bestCount (LineSpline.pr v) n
  let j := ⌈M⌉₊
  have hj : 0 < j := hc.1.pos ha hn
  have hj2 : 1 / (1 / (j:ℝ)) ≤ 2 * lineCount f' n := by
    rw [one_div_one_div,← LineSpline.count_congr hv,← pr_count]
    have hu := (abs_le.mp (show |(j:ℝ)-M| ≤ M/2 from hc.1)).2
    change (j:ℝ) ≤ 2*M
    unfold M at *
    linarith
  let γ := lineScale g v n
  have hq : 4 / (M*n) ≤ 4 * (√M / n) := by
    calc _ ≤ 4 / (1 * (n:ℝ)) := by gcongr
         _ = 4 * (1/(n:ℝ)) := by ring
         _ ≤ _ := by gcongr; exact Real.one_le_sqrt.mpr h1
  let T := fun X : Fin n → ℝ => |lossAt g j X - riskAt g n j|
  have ht : Integrable T (sampleLaw g n) ∧ (∫ X, T X ∂sampleLaw g n) ≤ η*γ := by
    unfold T γ
    simp only [law_congr he,loss_congr he,risk_congr he,scale_congr he hv]
    exact hd _ 0 (by positivity) hj2
  have hγ0 : 0 < γ := hγ
  have hT (X) : 0 ≤ T X := abs_nonneg _
  have := D.weak.isProbability_sample n
  refine ⟨j,hm _ hc.1,fun X => T X + 2*η*γ,fun X => add_nonneg (hT X) (by positivity),
    ht.1.add (integrable_const _),?_,?_⟩
  · rw [integral_add ht.1 (integrable_const _),integral_const,probReal_univ,one_smul]
    change _ ≤ 3*η*γ
    linarith only [ht.2]
  · intro X
    have ht' : lossAt g j X - riskAt g n j ≤ T X := le_abs_self _
    unfold j M γ at *
    dsimp only
    have hg := hc.2
    unfold gap at hg
    linarith only [ht', (abs_le.mp (hr _ hc.1)).2,hq,hs,hg]


/-- An integrable upper bound simultaneous over all challengers. No rate
of exact recovery or additional condition on the tails is used. -/
theorem oracle_bound (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {g : ℝ → ℝ}
    (he : g =ᵐ[volume] f) (hv : v =ᵐ[volume] f') (D : LineSpline.Dens U g v C)
    {Q : Score} (hQ : ∀ η, 0 < η → Controls g v Q η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ A : (Fin n → ℝ) → ℝ, Integrable A (sampleLaw f n) ∧
      (∫ X, A X ∂sampleLaw f n) ≤ ε * lineScale f f' n ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ p, Wins Q X p →
        lossAt f p X - bestLoss integerGrids f X ≤ A X := by
  obtain ⟨B,hb,K,hk,h⟩ := near_bound hΩ hf he hv D
  obtain ⟨Z,hz,hZ⟩ := curvature D hb hk h
  let η := min (1/4) (ε/(8*(B+1)+25))
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1/4 := min_le_left _ _
  have hη2 : η * (8*(B+1)+25) ≤ ε := (le_div_iff₀ (by positivity : 0 < 8*(B+1)+25)).mp
    (min_le_right _ _)
  obtain ⟨Y,hy,hY⟩ := hQ η hη
  filter_upwards [hZ,hY,small D hy hη,small D hz hη,reference_loss hΩ hf he hv D hη,line_pos D]
    with n hc hs h1 h2 hr hγ
  obtain ⟨j,hj,R,hr0,hi,hR,hj'⟩ := hr
  let γ := lineScale g v n
  let a := 8*η*((B+1)*γ)
  let A := fun X => a + 5*(R X + Y ⟨n,X⟩ + Z ⟨n,X⟩)
  have := D.weak.isProbability_sample n
  rw [← law_congr he,← scale_congr he hv]
  have hi' := (hi.add h1.1).add h2.1
  refine ⟨A,(integrable_const a).add (hi'.const_mul 5),?_,?_⟩
  · unfold A
    erw [integral_add (integrable_const _) (hi'.const_mul 5),integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_add (hi.add h1.1) h2.1,integral_add hi h1.1]
    unfold a γ
    linarith only [hR,h1.2,h2.2,mul_le_mul_of_nonneg_right hη2 hγ.le]
  filter_upwards [hs] with X hx p hw
  have hh := compare_all (L := fun m => lossAt g m X) (G := fun m => gap (LineSpline.pr v) n m)
    (B := (B+1)*lineScale g v n) (F := floorRisk (LineSpline.pr v) n)
    hη hη1 (by positivity) (hr0 X) (hy.1 ⟨n,X⟩) (hz.1 ⟨n,X⟩)
    hw.1 hj (hj' X) (hc X).1 (hc X).2 (fun m hm => hx p hw.1 m hm (hw.2 m hm))
  have hne : Nonempty integerGrids := ⟨⟨_,1,one_pos,rfl⟩⟩
  rw [sub_le_comm]
  apply le_ciInf
  rintro ⟨G,m,hm,rfl⟩
  change lossAt f p X - A X ≤ lossAt f m X
  rw [← loss_congr he,← loss_congr he,sub_le_iff_le_add]
  exact hh m hm

end Anchored
end OracleCount.RegularSecond.Aggregate
