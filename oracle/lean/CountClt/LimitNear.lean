module

public import CountClt.LimitChain
public import CountClt.LimitRigid
public import CountClt.LimitTube
public import CountClt.LimitVar
import Mathlib.Tactic

/-! # The scaled count of a window is close to a function of finitely many counts

Lemma 12 of `oracle/notes/clt-lean.md`, in probability. The up-crossings of a nearly optimal
partition are its tube mass (`winFit_tube`), and up to few of them they are its occupied bins
(`winFit_count`). The tube mass lies between the slopes of the least model cost in the tilt, from
the right and from the left (`winFit_chain`). The two slopes are close (`rigid_window`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {L a η δ : ℝ} {u v : ℕ → ℝ} {k : ℕ}

/-- The slope in the tilt from the left minus the slope from the right. -/
def tiltGap (a η δ : ℝ) (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  gapOf (cst δ (path δ g)) (tub a δ (path δ g)) η 0 k/η

theorem tiltGap_eq (a η δ : ℝ) (k : ℕ) (g : ℕ → ℝ) :
    tiltGap a η δ k g = tiltUp a (-η) δ k g - tiltUp a η δ k g := by
  change (2*best (cst δ (path δ g)) 0 k - best (til a δ η (path δ g)) 0 k -
    best (til a δ (-η) (path δ g)) 0 k)/η = _
  rw [tiltUp, tiltUp, div_neg]; ring

/-- The two slopes are close with large probability, for the noise of a window. -/
theorem tiltGap_small (hL : 0 < L) (ha : 0 < a) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
      WinSeq f g L u v → ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
        {X | ϑ < tiltGap a η (L/k) k (winNoise f g n (u n) (v n) k (draw n X))} ≤ ϑ := by
  obtain ⟨η, δ₀, hη, hδ₀, hrig⟩ := rigid_window hL ha (show 0 < ϑ^2/2 by positivity)
  refine ⟨η, hη, ?_⟩
  have hbig : ∀ᶠ k : ℕ in atTop, L/δ₀ ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hbig, eventually_gt_atTop 0] with k hkL hk f g h u v hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < L/k := by positivity
  have hδ1 : L/k ≤ δ₀ := by rw [div_le_iff₀ hδ₀] at hkL; rw [div_le_iff₀ hk']; linarith
  obtain ⟨hi, hm⟩ := hrig (L/k) k hδ hδ1 (by field_simp) η hη le_rfl
  have h0 (y : ℕ → ℝ) : 0 ≤ tiltGap a η (L/k) k y := div_nonneg (gapOf_nonneg k.zero_le) hη.le
  let φ (y : ℕ → ℝ) : ℝ := min (tiltGap a η (L/k) k y) 1
  have hφ0 (y) : 0 ≤ φ y := le_min (h0 y) zero_le_one
  have hφ1 (y) : φ y ≤ 1 := min_le_right _ _
  have hφb (y) : |φ y| ≤ 1 := by rw [abs_of_nonneg (hφ0 y)]; exact hφ1 y
  have hφc : Continuous φ := by
    have : tiltGap a η (L/k) k = fun y => tiltUp a (-η) (L/k) k y - tiltUp a η (L/k) k y :=
      funext fun y => tiltGap_eq a η _ k y
    simp only [φ, this]
    exact ((tiltUp_continuous a (-η) (L/k) k).sub (tiltUp_continuous a η (L/k) k)).min
      continuous_const
  have hφd (x y : ℕ → ℝ) (hxy : ∀ i < k, x i = y i) : φ x = φ y := by
    simp only [φ, tiltGap_eq, tiltUp_congr hδ hxy]
  have hgauss : ∫ y, φ y ∂gaussLaw ≤ ϑ^2/2 := by
    refine (integral_mono (Integrable.of_bound hφc.measurable.aestronglyMeasurable 1
      (ae_of_all _ hφb)) (hi.div_const η) fun y => min_le_left _ _).trans ?_
    rw [integral_div, div_le_iff₀ hη]
    exact hm
  have hlim := winNoise_tendsto hL h hs hk hφc ⟨1, hφb⟩ hφd
  have := h.prob
  filter_upwards [hlim.eventually_lt_const (show ∫ y, φ y ∂gaussLaw < ϑ^2 by nlinarith)] with n hn
  have mN : Measurable fun X : Fin n → ℝ => winNoise f g n (u n) (v n) k (draw n X) :=
    Measurable.of_eval fun i => (winNoise_meas f g n (u n) (v n) k i).comp (measurable_draw n)
  have hint : Integrable (fun X => φ (winNoise f g n (u n) (v n) k (draw n X)))
      (iidLaw (densLaw f) n) :=
    Integrable.of_bound (hφc.measurable.comp mN).aestronglyMeasurable 1 (ae_of_all _ fun X => hφb _)
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => hφ0 _) hint ϑ
  have hsub := measureReal_mono (μ := iidLaw (densLaw f) n)
    (show {X | ϑ < tiltGap a η (L/k) k (winNoise f g n (u n) (v n) k (draw n X))} ⊆
      {X | ϑ ≤ φ (winNoise f g n (u n) (v n) k (draw n X))} from
        fun X hX => le_min (le_of_lt hX) hϑ1) (measure_ne_top _ _)
  refine hsub.trans (le_of_mul_le_mul_left ?_ hϑ)
  nlinarith

/-- **Lemma 12, in probability.** -/
theorem window_near : WindowNear := by
  intro L ϑ hL hϑ
  let t := min (ϑ/5) 1
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_right _ _
  have htϑ : 5*t ≤ ϑ := by have : t ≤ ϑ/5 := min_le_left _ _; linarith
  obtain ⟨Λ, hΛ, hcost⟩ := winFit_cost hL ht
  obtain ⟨a, β₀, ha, hβ₀, htube⟩ := winFit_tube hL (show 0 ≤ Λ+1 by positivity) ht
  obtain ⟨η, hη, hgap⟩ := tiltGap_small hL ha ht ht1
  refine ⟨a, η, ha, hη, ?_⟩
  filter_upwards [hgap, winFit_chain (η := η) hL ha (show 0 < t*η by positivity) ht]
    with k hgap hchain f g h u v hs win hw
  have := h.prob
  let β := min β₀ (1/2)
  have hβ : 0 < β := by positivity
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hroot : Tendsto (fun n => √(unitMass f g n (u n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (h.unitMass_tendsto hs.mem_left)
  obtain ⟨s, c, C, -, hc, -, hb⟩ := h.bounds
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)⁻¹^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
  filter_upwards [hcost f g h u v hs, htube a ha le_rfl f g h u v hs, hgap f g h u v hs,
    hchain f g h u v hs, winFit_count h hβ hβ1 hs, hroot.eventually_ge_atTop (2*(Λ+1)/t),
    hsmall.eventually_lt_const hc, eventually_gt_atTop 0]
    with n hcost htube hgap hchain hcount hroot hsm hn
  obtain ⟨E₁, -, hE₁, htube⟩ := htube
  obtain ⟨E₂, hE₂, hchain⟩ := hchain
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hm := hs.mem_left n
  have hf0 := h.pos hm
  have hN := h.unitMass_pos hn hm
  have hr0 : 0 < √(unitMass f g n (u n)) := Real.sqrt_pos.mpr hN
  let μ := iidLaw (densLaw f) n
  let Y (X : Fin n → ℝ) := winNoise f g n (u n) (v n) k (draw n X)
  let S₀ : Set (Fin n → ℝ) := {X | ¬ ∀ B, WinFit f X (u n) (v n) ((n:ℝ)⁻¹^3) B →
      (occIn X (u n) (v n) B : ℝ) ≤ ups X B (Ico (u n) (v n)) ∧
      (ups X B (Ico (u n) (v n)) : ℝ) ≤ occIn X (u n) (v n) B +
        weakUps β X B (Ico (u n) (v n)) + 2*(n*sqErr f X B (u n) (v n))/f (u n)}
  let S₁ : Set (Fin n → ℝ) := {X | Λ*f (u n) < binCost f n (draw n X) (u n, v n)}
  let S₂ : Set (Fin n → ℝ) := {X | t < tiltGap a η (L/k) k (Y X)}
  have hS₀ : μ.real S₀ = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; exact .inl hcount
  have key : {X | ϑ < |win f n (u n) (v n) (draw n X)/√(unitMass f g n (u n)) -
      tiltUp a η (L/k) k (Y X)|} ⊆ S₀ ∪ (S₁ ∪ (S₂ ∪ (E₁ᶜ ∪ E₂ᶜ))) := by
    intro X hX
    by_contra hbad
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hbad
    obtain ⟨b0, b1, b2, b3, b4⟩ := hbad
    have b0' := not_not.mp b0
    have b1' : binCost f n (draw n X) (u n, v n) ≤ Λ*f (u n) := not_lt.mp b1
    have b2' : tiltGap a η (L/k) k (Y X) ≤ t := not_lt.mp b2
    change ϑ < _ at hX
    refine absurd hX (not_lt.mpr ?_)
    obtain ⟨B, hB, hocc⟩ := exists_winFit h.cont hw hn (hs.low n) huv (hs.high n)
      (show 0 < (n:ℝ)⁻¹^3 by positivity) X
    have hK : n*sqErr f X B (u n) (v n) ≤ (Λ+1)*f (u n) := by
      have h1 := hB.single huv
      have h2 := (hb _ hm).1
      linarith
    obtain ⟨c1, c2⟩ := b0' B hB
    obtain ⟨c3, c4⟩ := htube X b3 B hB.part hK
    have c5 : (weakUps β X B (Ico (u n) (v n)) : ℝ) ≤ weakUps β₀ X B (Ico (u n) (v n)) := by
      exact_mod_cast weakUps_mono X B le_rfl (min_le_left _ _)
    have c6 : 2*(n*sqErr f X B (u n) (v n))/f (u n) ≤ t*√(unitMass f g n (u n)) := by
      rw [div_le_iff₀ ht] at hroot
      rw [div_le_iff₀ hf0]
      have := mul_le_mul_of_nonneg_right hroot hf0.le
      linarith
    have c7 := hchain X b4 B hB η (abs_of_pos hη).le
    have c8 := hchain X b4 B hB (-η) (by rw [abs_neg, abs_of_pos hη])
    set Φ := (∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass f g n (u n))))/
      unitLen f g n (u n)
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
    rw [← hocc]
    set r := √(unitMass f g n (u n))
    obtain ⟨c3a, c3b⟩ := abs_le.mp c3
    have e1 : (occIn X (u n) (v n) B : ℝ)/r ≤ ups X B (Ico (u n) (v n))/r := by gcongr
    have e2 : (ups X B (Ico (u n) (v n)) : ℝ)/r ≤ occIn X (u n) (v n) B/r + 2*t := by
      rw [div_le_iff₀ hr0, add_mul, div_mul_cancel₀ _ hr0.ne']
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have m1 := measureReal_union_le (μ := μ) S₀ (S₁ ∪ (S₂ ∪ (E₁ᶜ ∪ E₂ᶜ)))
  have m2 := measureReal_union_le (μ := μ) S₁ (S₂ ∪ (E₁ᶜ ∪ E₂ᶜ))
  have m3 := measureReal_union_le (μ := μ) S₂ (E₁ᶜ ∪ E₂ᶜ)
  have m4 := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ
  have m5 : μ.real S₁ ≤ t := hcost
  have m6 : μ.real S₂ ≤ t := hgap
  refine (measureReal_mono key (measure_ne_top _ _)).trans ?_
  linarith

end OracleCount.CLT
