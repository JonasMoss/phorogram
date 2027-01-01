module

public import VarRough.RoughFit
public import CountClt.LimitNear
import Mathlib.Tactic

/-! # The count in a window does not see a small change of the target

`rough_stable`: the counts of a window for the rough target F and for the smooth density φ differ
by a small part of their standard deviation. The best partitions for the two targets may differ.
But both are nearly optimal for φ. So their tube mass lies between the two slopes of the least
model cost in the tilt, and these slopes are close. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure OracleCount.CLT

variable {F G φ γ : ℝ → ℝ}

/-- **The counts for the two targets are close.** -/
theorem rough_stable {L ϑ : ℝ} {u v : ℕ → ℝ} (hR : RoughOn F G φ γ u v) (h : Smooth φ γ)
    (hs : WinSeq φ γ L u v) (hL : 0 < L) (hϑ : 0 < ϑ)
    {win win' : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (hw : IsWin win) (hw' : IsWin win') :
    ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw φ) n).real
      {X | ϑ*√(unitMass φ γ n (u n)) <
        |win F n (u n) (v n) (draw n X) - win' φ n (u n) (v n) (draw n X)|} ≤ ϑ := by
  let t := min (ϑ/12) 1
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_right _ _
  have htϑ : 12*t ≤ ϑ := by have : t ≤ ϑ/12 := min_le_left _ _; linarith
  obtain ⟨Λ, hΛ, hcost⟩ := winFit_cost hL ht
  obtain ⟨a, β₀, ha, hβ₀, htube⟩ := winFit_tube hL (show 0 ≤ Λ+1 by positivity) ht
  obtain ⟨δ₀, hδ₀, hsmallset⟩ := window_small hL (show 0 ≤ Λ+1 by positivity) ht
  obtain ⟨η, hη, hgap⟩ := tiltGap_small hL ha ht ht1
  obtain ⟨ε₁, hε₁, hchain⟩ := winFit_chain_near (η := η) hL ha (show 0 < t*η by positivity) ht
  let ε := min ε₁ 1
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨k, hgap, hchain⟩ := (hgap.and hchain).exists
  have := h.prob
  let β := min β₀ (1/2)
  have hβ : 0 < β := by positivity
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨s, hs1, hcountF⟩ := rough_count hR h hβ hβ1 hs
  have hroot : Tendsto (fun n => √(unitMass φ γ n (u n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (h.unitMass_tendsto hs.mem_left)
  obtain ⟨σ, c, C, -, hc, -, hb⟩ := h.bounds
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)⁻¹^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
  filter_upwards [hcost φ γ h u v hs, htube a ha le_rfl φ γ h u v hs, hgap φ γ h u v hs,
    hchain φ γ h u v hs, winFit_count h hβ hβ1 hs, hcountF, hsmallset φ γ h u v hs, hs1 δ₀ hδ₀,
    rough_fit hR h hs hL hΛ hε, hroot.eventually_ge_atTop ((2*Λ+3)/t),
    hsmall.eventually_lt_const (show 0 < ε*c by positivity), eventually_gt_atTop 0]
    with n hcost htube hgap hchain hcount hcountF hsmallset hs1 hfit hroot hsm hn
  obtain ⟨E₁, -, hE₁, htube⟩ := htube
  obtain ⟨E₂, hE₂, hchain⟩ := hchain
  obtain ⟨E₃, hE₃, hsmallset⟩ := hsmallset (s n) hs1
  have huv := hs.lt n
  have hm := hs.mem_left n
  have hf0 := h.pos hm
  have hN := h.unitMass_pos hn hm
  have hr0 : 0 < √(unitMass φ γ n (u n)) := Real.sqrt_pos.mpr hN
  have he : (0:ℝ) < (n:ℝ)⁻¹^3 := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have he' : (n:ℝ)⁻¹^3 ≤ ε*φ (u n) := hsm.le.trans (by gcongr; exact (hb _ hm).1)
  let μ := iidLaw (densLaw φ) n
  let Y (X : Fin n → ℝ) := winNoise φ γ n (u n) (v n) k (draw n X)
  let S₀ : Set (Fin n → ℝ) := {X | ¬ ((∀ B, WinFit φ X (u n) (v n) ((n:ℝ)⁻¹^3) B →
      (occIn X (u n) (v n) B : ℝ) ≤ ups X B (Ico (u n) (v n)) ∧
      (ups X B (Ico (u n) (v n)) : ℝ) ≤ occIn X (u n) (v n) B +
        weakUps β X B (Ico (u n) (v n)) + 2*(n*sqErr φ X B (u n) (v n))/φ (u n)) ∧
      ∀ B, WinFit F X (u n) (v n) ((n:ℝ)⁻¹^3) B →
      (occIn X (u n) (v n) B : ℝ) ≤ ups X B (Ico (u n) (v n)) ∧
      (ups X B (Ico (u n) (v n)) : ℝ) ≤ occIn X (u n) (v n) B +
        weakUps β X B (Ico (u n) (v n)) + (n*sqErr F X B (u n) (v n))/φ (u n) +
        ups X B (pieces (s n) ∩ Ico (u n) (v n)))}
  let S₁ : Set (Fin n → ℝ) := {X | Λ*φ (u n) < binCost φ n (draw n X) (u n, v n)}
  let S₂ : Set (Fin n → ℝ) := {X | t < tiltGap a η (L/k) k (Y X)}
  have hS₀ : μ.real S₀ = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; exact .inl (hcount.and hcountF)
  have key : {X | ϑ*√(unitMass φ γ n (u n)) <
        |win F n (u n) (v n) (draw n X) - win' φ n (u n) (v n) (draw n X)|} ⊆
      S₀ ∪ (S₁ ∪ (S₂ ∪ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃)))) := by
    intro X hX
    by_contra hbad
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hbad
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hbad
    obtain ⟨b0', b0F⟩ := not_not.mp b0
    have b1' : binCost φ n (draw n X) (u n, v n) ≤ Λ*φ (u n) := not_lt.mp b1
    have b2' : tiltGap a η (L/k) k (Y X) ≤ t := not_lt.mp b2
    change _ < _ at hX
    refine absurd hX (not_lt.mpr ?_)
    set r := √(unitMass φ γ n (u n))
    have hroot' : (2*Λ+3) ≤ t*r := by rw [div_le_iff₀ ht] at hroot; linarith
    have cost {B : Bins} (hB : WinFit φ X (u n) (v n) (ε*φ (u n)) B) :
        n*sqErr φ X B (u n) (v n) ≤ (Λ+1)*φ (u n) := by
      have h1 := hB.single huv
      have h2 : ε*φ (u n) ≤ 1*φ (u n) := by gcongr
      linarith
    -- the count of every partition that is nearly optimal for φ
    have one {B : Bins} (hB : WinFit φ X (u n) (v n) (ε*φ (u n)) B)
        (c1 : (occIn X (u n) (v n) B : ℝ) ≤ ups X B (Ico (u n) (v n))) {R : ℝ}
        (c2 : (ups X B (Ico (u n) (v n)) : ℝ) ≤ occIn X (u n) (v n) B +
          weakUps β X B (Ico (u n) (v n)) + R) (hRr : R ≤ 2*t*r) :
        |(occIn X (u n) (v n) B : ℝ) - r*tiltUp a η (L/k) k (Y X)| ≤ 6*t*r := by
      have hB' : WinFit φ X (u n) (v n) (ε₁*φ (u n)) B :=
        ⟨hB.part, hB.left, hB.right, fun Q hQ => (hB.near Q hQ).trans (by
          gcongr; exact min_le_left _ _)⟩
      obtain ⟨c3, c4⟩ := htube X b3 B hB.part (cost hB)
      have c5 : (weakUps β X B (Ico (u n) (v n)) : ℝ) ≤ weakUps β₀ X B (Ico (u n) (v n)) := by
        exact_mod_cast weakUps_mono X B le_rfl (min_le_left _ _)
      have c7 := hchain X b4 B hB' η (abs_of_pos hη).le
      have c8 := hchain X b4 B hB' (-η) (by rw [abs_neg, abs_of_pos hη])
      set Φ := (∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass φ γ n (u n))))/
        unitLen φ γ n (u n)
      have d1 : tiltUp a η (L/k) k (Y X) ≤ Φ + t := by
        rw [tiltUp, div_le_iff₀ hη]
        dsimp only at c7
        simp only [Y]
        linarith
      have d2 : Φ ≤ tiltUp a (-η) (L/k) k (Y X) + t := by
        rw [tiltUp, div_neg, ← sub_le_iff_le_add, ← neg_div, le_div_iff₀ hη]
        dsimp only at c8
        simp only [Y]
        linarith
      rw [tiltGap_eq] at b2'
      obtain ⟨c3a, c3b⟩ := abs_le.mp c3
      have e0 : (ups X B (Ico (u n) (v n)) : ℝ) = ups X B (Ico (u n) (v n))/r*r :=
        (div_mul_cancel₀ _ hr0.ne').symm
      set y := (ups X B (Ico (u n) (v n)) : ℝ)/r
      have e1 : y ≤ tiltUp a η (L/k) k (Y X) + 3*t := by linarith
      have e2 : tiltUp a η (L/k) k (Y X) - 2*t ≤ y := by linarith
      have e3 := mul_le_mul_of_nonneg_right e1 hr0.le
      have e4 := mul_le_mul_of_nonneg_right e2 hr0.le
      have := mul_pos ht hr0
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨B, hB, hocc⟩ := exists_winFit hR.cont hw hn (hs.low n) huv (hs.high n) he X
    obtain ⟨B', hB', hocc'⟩ := exists_winFit h.cont hw' hn (hs.low n) huv (hs.high n) he X
    obtain ⟨g1, g2⟩ := hfit X B b1' hB
    have g3 : WinFit φ X (u n) (v n) (ε*φ (u n)) B' :=
      ⟨hB'.part, hB'.left, hB'.right, fun Q hQ => (hB'.near Q hQ).trans (by linarith)⟩
    obtain ⟨p1, p2⟩ := b0F B hB
    obtain ⟨q1, q2⟩ := b0' B' hB'
    have k1 := one g1 p1 (R := (n*sqErr F X B (u n) (v n))/φ (u n) +
        ups X B (pieces (s n) ∩ Ico (u n) (v n))) (by linarith) (by
      have h1 := hsmallset X b5 B g1.part (cost g1)
      have h2 : (n*sqErr F X B (u n) (v n))/φ (u n) ≤ t*r := by
        rw [div_le_iff₀ hf0]
        refine g2.trans (mul_le_mul_of_nonneg_right ?_ hf0.le)
        linarith
      linarith)
    have k2 := one g3 q1 (R := 2*(n*sqErr φ X B' (u n) (v n))/φ (u n)) q2 (by
      rw [div_le_iff₀ hf0]
      have h1 := cost g3
      have h2 := mul_le_mul_of_nonneg_right hroot' hf0.le
      have : 0 < Λ*φ (u n) := by positivity
      linarith)
    rw [← hocc, ← hocc']
    obtain ⟨k1a, k1b⟩ := abs_le.mp k1
    obtain ⟨k2a, k2b⟩ := abs_le.mp k2
    have h12 : 12*t*r ≤ ϑ*r := by gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have m1 := measureReal_union_le (μ := μ) S₀ (S₁ ∪ (S₂ ∪ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃))))
  have m2 := measureReal_union_le (μ := μ) S₁ (S₂ ∪ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃)))
  have m3 := measureReal_union_le (μ := μ) S₂ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃))
  have m4 := measureReal_union_le (μ := μ) E₁ᶜ (E₂ᶜ ∪ E₃)
  have m4' := measureReal_union_le (μ := μ) E₂ᶜ E₃
  have m5 : μ.real S₁ ≤ t := hcost
  have m6 : μ.real S₂ ≤ t := hgap
  refine (measureReal_mono key (measure_ne_top _ _)).trans ?_
  linarith

end OracleCount.VarRough
