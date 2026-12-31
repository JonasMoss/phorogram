module
public import GridCounts.StableVisitRange
public import GridCounts.StableVisitPairCover
import Mathlib.Tactic

/-! # Deep visits across two samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the noise budget on the source and the contact budget on the
destination. Only the tested starts need a good prediction there.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitIncrementClose (u L s : ℝ) (p w : Path × Path) : Prop :=
  ∀ a ∈ latticeSites 0 u ∩ Icc 0 L, ∀ b ∈ latticeSites 0 u ∩ Icc 0 L,
    |(linePath w a - linePath w b) - (linePath p a - linePath p b)| ≤ s

theorem stable_visit_pair_range {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ H > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ a > (0:ℝ), ∃ κ > (0:ℝ), ∃ M > (0:ℝ), M ≤ (T^6)^2 ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {D : ℝ} {l : ℕ}, u ≤ D → D = l*u → u ≤ κ*D → M*u ≤ D^2*√D → D^2 ≤ κ*√u →
        ∀ β : ℝ, |β| ≤ a → linePrice u β ≤ D^3/4 →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ w ∉ E, visitIncrementClose u (u*k) (√D) p w →
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) y m →
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
            BestPath (latticeSites 0 u) (fee (linePath w) id (linePrice u β)) x j →
          ∀ I : Finset ℕ, I ⊆ range m →
            (∀ i ∈ I, ∀ l ≤ j, 3*D < |y i-x l|) →
            (∀ i ∈ I, |rampHeight (linePath w) x j (y i) - linePath w (y i)| ≤ min (κ*√u) (√D)) →
            ((I.image fun i => ⌊y i/D⌋₊).card:ℝ) ≤ H/T^4/√D := by
  have hq' : 0 < q/4 := by positivity
  obtain ⟨U,hU,hnoise⟩ := stable_visit_noise_rate hR hq'
  obtain ⟨V,hV,hbudget⟩ := stable_signed_visit_budget hR hq'
  obtain ⟨P,hP,g,hg,hs⟩ := stable_cell_slope hR hq'
  obtain ⟨J,hJ,hcost⟩ := stable_negative_count hR hq'
  let H := 2*(U+V)
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [visit_scale_rate (by positivity : 0 < U+4),eventually_ge_atTop (2:ℝ)]
    with T hrate hT
  have ht : 1 ≤ T := by linarith
  have hT' := hT.trans (le_self_pow₀ ht (by decide : 4 ≠ 0))
  have ht' : 1 ≤ T^4 := by linarith
  let η := 1/T^4
  have hη : 0 < η := by unfold η; exact div_pos zero_lt_one (by linarith)
  have hη' : η ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hT'
  obtain ⟨K,hK,hK',d,hd,hn⟩ := hnoise _ ht'
  have hb := hbudget η hη hη'
  obtain ⟨κ,hκ,M,hM,hM',htrial⟩ := hrate (K+4) (by positivity) (by linarith)
  have hn' : U/T^4 ≤ H/T^4/2 := by
    rw [div_right_comm H]
    exact div_le_div_of_nonneg_right (by unfold H; linarith) (by linarith)
  have hb' : V*η ≤ H/T^4/2 := by
    rw [div_right_comm H,show V*η = V/T^4 by unfold η; ring]
    exact div_le_div_of_nonneg_right (by unfold H; linarith) (by linarith)
  let a := min (1/2) (g/J)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hag : J*a ≤ g := (le_div_iff₀' hJ).mp (min_le_right _ _)
  refine ⟨a,ha,κ,hκ,M,hM,hM',?_⟩
  let r := min d (min (1/2) ((1/P)^2))
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [hn,hb,hs,hcost,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show 0 < (r^2/κ)^2 by positivity))]
    with u hn hb hs hcost hu hu'' k hk hL hL' D l hD hDu h₁ h₂ h₃ β hβ hv
  change 0 < u at hu
  have hD' := hu.trans_le hD
  have hdr : D ≤ r := by
    have ht : √u ≤ r^2/κ := (sqrt_le_sqrt hu'').trans_eq (sqrt_sq (by positivity))
    have := h₃.trans ((le_div_iff₀' hκ).mp ht)
    nlinarith
  obtain ⟨hd₁,hd₂,hd₃⟩ := (show D ≤ d ∧ D ≤ 1/2 ∧ D ≤ (1/P)^2 by
    simpa only [r,le_min_iff] using hdr)
  have hp : P*√D ≤ 1 := (le_div_iff₀' hP).mp
    ((sqrt_le_sqrt hd₃).trans_eq (sqrt_sq (by positivity)))
  obtain ⟨N,hN,ht,hc,he,hf⟩ := htrial u D hu hD' h₁ h₂ h₃
  obtain ⟨A,hA,ha⟩ := hn k hk hL hL' hD' hd₁ hDu
  obtain ⟨B,hB,huB⟩ := hb k hk hL hL' β (hβ.trans ha'.le) hD' (by linarith) hN hc (range (⌊(u*k)/D⌋₊+1))
  obtain ⟨H,hH,hh⟩ := hs k hk hL hL'
  obtain ⟨G,hG,hg'⟩ := hcost k hk hL'
  refine ⟨(A ∪ B) ∪ (H ∪ G),?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hA hB))
      ((measureReal_union_le _ _).trans (add_le_add hH hG))).trans_eq (by ring))
  intro p hout w hw hshift y m hy x j hx hbest I hi hfar hheight
  have hx' := (signed_cost hk hu rfl ha' hβ (hg' w (fun h => hw (.inr (.inr h)))) hx hbest).2
  have hslope := hh w (fun h => hw (.inr (.inl h))) (hx'.mono
    (mul_le_mul_of_nonneg_right (hag.trans (le_mul_of_one_le_right hg.le hL)) hu.le))
  refine visit_pair_cover hu hD' hDu hp he hf hy.1 hx hbest hslope hi hfar hheight hshift
    ((ha p (fun h => hout (.inl (.inl h))) hy).trans
      (div_le_div_of_nonneg_right hn' (sqrt_nonneg D)))
    ((huB w (fun h => hw (.inl (.inr h)))).trans
      (div_le_div_of_nonneg_right hb' (sqrt_nonneg D))) ?_
  intro i x j s b hr hb hs hsite hleft hright hl hr' he hf
  exact hr.signed_contact hb hs hu hD' hη hη' ht hsite hleft hright hl hr' he hf hv

end OracleCount.GridCone
