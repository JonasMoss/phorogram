import CountCurve.HalfGap
import CountCurve.Tail
import CountCurve.Settle

/-! # The score of the fits on an independent sample settles too

For all fits with at least δ/w bins at once, the mean over an independent sample is that of f
itself, up to o(1/(b w)), with high probability. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {b : ℕ}

theorem crossErr_meas {k : ℕ} {f : ℝ → ℝ} (h : H1Density f) {d : (Fin b → ℝ) → Fin (k+1) → ℝ}
    (hd : Measurable d) (hC : ∀ X, BinNumber.Cuts (d X)) :
    Measurable fun p : (Fin b → ℝ) × (Fin b → ℝ) => crossErr f p.1 p.2 (d p.1) := by
  have hj (j) : Measurable fun p : (Fin b → ℝ) × (Fin b → ℝ) => d p.1 j :=
    (measurable_pi_apply j).comp (hd.comp measurable_fst)
  have mass : ∀ (V : (Fin b → ℝ) × (Fin b → ℝ) → Fin b → ℝ), Measurable V → ∀ i j,
      Measurable fun p => sampleMass (V p) (d p.1 i) (d p.1 j) := fun V hV i j => by
    unfold sampleMass
    refine (Finset.measurable_sum _ fun l _ => ?_).div_const _
    exact Measurable.ite ((measurableSet_le (hj i) ((measurable_pi_apply l).comp hV)).inter
      (measurableSet_lt ((measurable_pi_apply l).comp hV) (hj j))) measurable_const measurable_const
  have hp : ∀ j, Measurable fun p : (Fin b → ℝ) × (Fin b → ℝ) => prim f (d p.1 j) := fun j => by
    rw [show (fun p : (Fin b → ℝ) × (Fin b → ℝ) => prim f (d p.1 j)) =
      fun p => prim (ext f) (d p.1 j) from funext fun p => (prim_ext ((hC p.1).mem j)).symm]
    exact (prim_cont h.dens.cont).measurable.comp (hj j)
  unfold crossErr fit sampleHeight massErr
  exact Finset.measurable_sum _ fun i _ => ((mass _ measurable_fst _ _).div ((hj _).sub (hj _))).mul
    ((mass _ measurable_snd _ _).sub ((hp _).sub (hp _)))

theorem numbers_card {w : ℝ} (hw : 0 < w) [Fintype (Numbers w)] :
    (Fintype.card (Numbers w) : ℝ) ≤ 1/w := by
  have h1 : Fintype.card (Numbers w) ≤ ⌊1/w⌋₊ := by
    have := Fintype.card_le_of_injective (β := Fin ⌊1/w⌋₊) (fun k : Numbers w => ⟨k.1-1, by
      have h2 : (k:ℕ) ≤ ⌊1/w⌋₊ := Nat.le_floor ((le_div_iff₀ hw).mpr k.2.2)
      have := k.2.1; omega⟩) fun k l hkl => by
        have := k.2.1; have := l.2.1
        simp only [Fin.mk.injEq] at hkl
        exact Subtype.ext (by omega)
    simpa using this
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))

theorem cross_likely {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ζ t : ℝ} (hδ : 0 < δ)
    (hζ : 0 < ζ) (ht : 0 < t) : ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → n*w n*τ ≤ 1 →
      ((sampleLaw f n).prod (sampleLaw f n)).real {p | ∃ k : Numbers (w n), δ ≤ k*w n ∧
        t ≤ n*w n*|crossErr f p.1 p.2 (d k p.1) - center f p.2|} ≤ ζ := by
  have H := h.h1
  obtain ⟨K, hK, hloss⟩ := loss_likely h hne hc hw hδ (half_pos hζ)
  obtain ⟨F, hF⟩ := density_bound H
  have hF0 : 0 ≤ F := (H.dens.nonneg 0).trans (hF 0)
  -- small widths
  have hexp : Tendsto (fun s : ℝ => s^2*Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hwin := fun r (hr : 0 < r) => width_window hc hr hw
  obtain ⟨s₀, hs₀⟩ := (hexp.eventually (gt_mem_nhds
    (show 0 < ζ/2*t^2/(2*Real.exp (F*K)) by positivity))).exists_forall_of_atTop
  have hbig : ∀ᶠ n : ℕ in atTop, 64*K ≤ n*w n := by
    filter_upwards [(cube_limit hw).eventually (lt_mem_nhds (show c^3/2 < c^3 by
      have := pow_pos hc 3; linarith)), hwin (min 1 (c^3/2/(64*K))) (by positivity)] with n h1 h2
    obtain ⟨-, hpos, h3, -⟩ := h2
    obtain ⟨h4, h5⟩ := le_min_iff.mp h3
    rw [le_div_iff₀ (by positivity)] at h5
    have h6 : (w n)^2 ≤ w n := by nlinarith
    have h7 : 64*K*(w n)^2 ≤ n*w n*(w n)^2 := by nlinarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  filter_upwards [hloss, hbig, hwin (min ((1/(12*(F+1)))^2) ((t/(|s₀|+1))^2)) (by positivity)]
    with n hn hnw hsm τ d hd hτ
  obtain ⟨n2, hpos, hle, hone, -⟩ := hsm
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  generalize w n = w at *
  have := sampleLaw_prob H n
  have hn0 : 0 < n := by omega
  have hs0 : 0 < n*w := zero_lt_one.trans_le hone
  have hsq := Real.sqrt_pos.mpr hpos
  have r1 : √w ≤ 1/(12*(F+1)) := Real.sqrt_le_iff.mpr ⟨by positivity, w1⟩
  have r2 : √w ≤ t/(|s₀|+1) := Real.sqrt_le_iff.mpr ⟨by positivity, w2⟩
  rw [le_div_iff₀ (by positivity)] at r1 r2
  have hsmall : 2*√(2*(K/(n*w))) + 6*F*√w ≤ 1 := by
    have h1 : √(2*(K/(n*w))) ≤ 1/4 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : K/(n*w) ≤ 1/64 := by rw [div_le_iff₀ hs0]; linarith
      linarith
    nlinarith
  have hexp' : 1/w*(2*Real.exp (-(t/√w) + F*K)) ≤ ζ/2 := by
    have h1 : s₀ ≤ t/√w := by
      rw [le_div_iff₀ hsq]
      nlinarith [le_abs_self s₀]
    have h2 := (hs₀ _ h1).le
    rw [div_pow, Real.sq_sqrt hpos.le, le_div_iff₀ (by positivity)] at h2
    rw [Real.exp_add]
    have h3 : 1/w*(2*(Real.exp (-(t/√w))*Real.exp (F*K))) =
        t^2/w*Real.exp (-(t/√w))*(2*Real.exp (F*K))/t^2 := by field_simp
    rw [h3, div_le_iff₀ (by positivity)]
    exact h2
  have := numbers_finite hpos
  have := Fintype.ofFinite (Numbers w)
  let P := sampleLaw f n
  have hC : ∀ k X, BinNumber.Cuts (d k X) := fun k X => (hd.near k X).wide.cuts hpos
  let S₁ := {X : Fin n → ℝ | ∃ k : Numbers w, δ ≤ k*w ∧ K < n*w*histLoss f X (cutBins (d k X))}
  let T := fun k : Numbers w => {p : (Fin n → ℝ) × (Fin n → ℝ) |
    n*w*histLoss f p.1 (cutBins (d k p.1)) ≤ K ∧ t ≤ n*w*|crossErr f p.1 p.2 (d k p.1) - center f p.2|}
  have hTm : ∀ k, MeasurableSet (T k) := fun k => by
    have m1 : Measurable (center (n := n) f) := ((Finset.measurable_sum _ fun i _ =>
      H.dens.cont.measurable.comp (measurable_pi_apply i)).div_const _).sub_const _
    have m2 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        n*w*|crossErr f p.1 p.2 (d k p.1) - center f p.2| :=
      (continuous_abs.measurable.comp ((crossErr_meas H (hd.meas k) (hC k)).sub
        (m1.comp measurable_snd))).const_mul _
    have m3 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        n*w*histLoss f p.1 (cutBins (d k p.1)) :=
      ((hd.loss_meas hpos H k).comp measurable_fst).const_mul _
    exact (measurableSet_le m3 measurable_const).inter (measurableSet_le measurable_const m2)
  have hT : ∀ k, (P.prod P).real (T k) ≤ 2*Real.exp (-(t/√w) + F*K) := fun k => by
    rw [measureReal_def, Measure.prod_apply (hTm k)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal
      (2*Real.exp (-(t/√w) + F*K))) fun X => ?_).trans_eq (by simp [P])
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hX : n*w*histLoss f X (cutBins (d k X)) ≤ K
    · have := step_tail (n := n) (t := t) H hF hn0 hpos (hd.near k X).wide
        (L := K/(n*w)) (g := fit X (d k X))
        (by rw [fit_loss H (hC k X), le_div_iff₀ hs0, mul_comm]; exact hX) hsmall
      rw [show (n:ℝ)*w*(K/(n*w)) = K by field_simp] at this
      have hsub : Prod.mk X ⁻¹' T k ⊆ {Y | t ≤ n*w*|crossErr f X Y (d k X) - center f Y|} :=
        fun Y hY => (show (X, Y) ∈ T k from hY).2
      exact (measureReal_mono hsub).trans this
    · have e : Prod.mk X ⁻¹' T k = ∅ := by
        ext Y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hY : (X, Y) ∈ T k => hX hY.1
      rw [e, measureReal_empty]; positivity
  have hS₁ : (P.prod P).real (S₁ ×ˢ univ) ≤ ζ/2 := by
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact hn τ d hd hτ
  have hsub : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ k : Numbers w, δ ≤ k*w ∧
      t ≤ n*w*|crossErr f p.1 p.2 (d k p.1) - center f p.2|} ⊆ (S₁ ×ˢ univ) ∪ ⋃ k, T k := by
    rintro p ⟨k, hk, hp⟩
    by_cases hL : n*w*histLoss f p.1 (cutBins (d k p.1)) ≤ K
    · exact .inr (mem_iUnion.mpr ⟨k, hL, hp⟩)
    · exact .inl ⟨⟨k, hk, not_le.mp hL⟩, trivial⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have hU : (P.prod P).real (⋃ k, T k) ≤ ζ/2 := by
    refine (measureReal_iUnion_fintype_le T).trans ((Finset.sum_le_sum fun k _ => hT k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (numbers_card hpos) (by positivity)).trans hexp'
  linarith

end OracleCount.CountCurve
