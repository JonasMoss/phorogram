module
public import GridCounts.StableRevealCover
public import GridCounts.StableRevealTail
import Mathlib.Tactic

/-! # Deep crossing estimate on regular cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A fixed rule can choose different endpoints for each knot. Only a
small fraction of the cells can then lose a deep visit.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : RevealPlan v} {p : Path × Path}

private theorem reveal_rate {U A C B η G d D t ε : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (ht : 0 < t) (hD : d/t^2 ≤ D)
    (hU : U/A ≤ ε*√d/2) (hη : C*(B^3/2/G)*η ≤ ε*√d/2) :
    U/A/√D + C*η*((B/t^2)^3/2/(G/t^6))/√D ≤ ε*t := by
  have h : √d/t ≤ √D := by simpa only [sqrt_div hd.le,sqrt_sq ht.le] using sqrt_le_sqrt hD
  have hp : 0 < √D := lt_of_lt_of_le (by positivity) h
  rw [← add_div,div_le_iff₀ hp,show (B/t^2)^3/2/(G/t^6) = B^3/2/G by
    field_simp]
  linarith only [hU,hη,mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp h) hε.le]

theorem stable_reveal_range {R q ε d B G : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hε : 0 < ε)
    (hd : 0 < d) (hB : 0 < B) (hG : 0 < G) :
    ∃ α > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ {D : ℝ} {H : ℕ}, d/t^2 ≤ D → D ≤ 2*(d/t^2) → D = H*u →
      ∀ β : ℝ, |β| ≤ α → ∀ rule : RevealPlan (linePrice u β),
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route (latticeSites 0 u) 0 (u*k) x j →
        BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
        ∃ J : Finset ℕ, (J.card:ℝ) ≤ ε*t ∧
          ∀ i : ℕ, x (i+1)-x i ≤ B/t^2 → x (i+2)-x (i+1) ≤ B/t^2 →
          2*D ≤ x (i+1)-x i → 2*D ≤ x (i+2)-x (i+1) →
          ¬ visitAvoid (latticeSites 0 u) 0 (u*k) (x (i+1)) 0 (G/t^6) (linePath p) →
          ⌊x (i+1)/D⌋₊ ∉ J →
          ∀ b : ℕ, i+2 ≤ b → b ≤ j →
          rule.test (latticeSites 0 u) (linePath p) (x (i+1)) (x b) x j →
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route (latticeSites 0 u) 0 (x b) y m →
          BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) y m →
          ∃ l ≤ m, |y l-x (i+1)| ≤ M/t^2 := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨C,hC,htail⟩ := stable_reveal_tail hR hq'
  obtain ⟨U,hU,hnoise⟩ := stable_visit_noise_rate hR hq'
  let τ := ε*√d/2
  have hτ : 0 < τ := by unfold τ; positivity
  let A := max 1 (U/τ)
  have hA : 1 ≤ A := le_max_left ..
  have hU' : U/A ≤ τ := (div_le_iff₀ (zero_lt_one.trans_le hA)).mpr
    ((div_le_iff₀' hτ).mp (le_max_right ..))
  obtain ⟨K,hK,_,δ,hδ,hn⟩ := hnoise A hA
  let η := min (1/2) (τ/(C*(B^3/2/G)))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/2 := min_le_left ..
  have hη₀ : C*(B^3/2/G)*η ≤ τ :=
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  obtain ⟨κ,hκ,M,hM,hsc⟩ := reveal_scale (show 0 < K+3 by positivity) hη hη' hd
    (lt_min hδ (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨α,hα,D₀,hD₀,hnear⟩ := stable_reveal_near hR hq' hκ
  refine ⟨min α 1,lt_min hα one_pos,2*M,by positivity,?_⟩
  filter_upwards [htail,hn,hsc,hnear,self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (2*d/D₀)] with
      u htail hn hsc hnear hu ht₁ ht₂ k hk hl hr t D H h₀ h₁ he β hβ rule
  change 0 < u at hu
  change 1 ≤ t at ht₁
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  have hD : 0 < D := lt_of_lt_of_le (by positivity) h₀
  have hD' : D ≤ D₀ := by
    refine h₁.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hD₀).mp (ht₂.trans (le_self_pow₀ ht₁ (by decide : 2 ≠ 0)))
  obtain ⟨hud,hδ',hQ,hv,N,hN,hnu,hc,h₃,h₄⟩ := hsc D h₀ h₁
  obtain ⟨hδ',hd'⟩ := le_min_iff.mp hδ'
  obtain ⟨hβ₁,hβ₂⟩ := le_min_iff.mp hβ
  obtain ⟨E,hE,h₅⟩ := hnear k hk hl hr
  obtain ⟨F,hF,h₆⟩ := hn k hk hl hr hD hδ' he
  obtain ⟨Z,hZ,h₇⟩ := htail k hk hl hr D hD (by linarith only [hd'])
    (revealWindows (u*k) D) (fun i hi => (mem_filter.mp hi).2)
    (B/t^2) (G/t^6) ((M/t^2)^2/4) η (linePrice u β)
    (by positivity) (by positivity) (by positivity) hη hη' N hN hc rule
  refine ⟨E ∪ (F ∪ Z),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hZ))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp₂
  obtain ⟨hf,hs⟩ := h₅ p hp₁
  have hn' := h₆ p hp₂ (hx.turnNear_of_best (sampleSites_finite 0 0 (u*k) hu) ox (by norm_num))
  have ht' := h₇ p hp₃
  refine ⟨(occupiedCells D x j).filter (visitCellNoise u D K (linePath p)) ∪
    (revealWindows (u*k) D).filter (fun n : ℕ => p ∈ revealCell (latticeSites 0 u) (u*k)
      (n*D) (n*D+2*D) (B/t^2) (G/t^6) u ((M/t^2)^2/4) η (linePrice u β) N rule),?_,?_⟩
  · refine le_trans ((Nat.cast_le (α:=ℝ)).mpr (card_union_le ..)) ?_
    rw [Nat.cast_add]
    exact (add_le_add hn' ht').trans (reveal_rate hd hε ht h₀ hU' hη₀)
  intro i hw hw' hw₁ hw₂ hm hbad b hi hb hrule y m hy oy
  rw [mul_div_assoc]
  refine hx.reveal_cover hu hD hQ hη hη' hnu (hv β hβ₂) h₃ h₄ ox hf hi hb hw hw'
    hw₁ hw₂ hm hrule hy oy ?_ hbad
  intro l hly hleft hright
  exact hs hx ox hβ₁ hb hy oy hly _ ⟨i+1,show i+1 ≤ j by omega,rfl⟩ hleft hright D hud hD'

end OracleCount.GridCone
