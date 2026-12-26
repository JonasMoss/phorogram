module

public import RegularSecond.Aggregate.PhaseMargin

/-! # Quantitative separation for moving tolerances -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineGap Noise

variable {f f' : ℝ → ℝ}

/-- A polynomially growing budget for the constants in the coupling. -/
private theorem big_moving (hf : LineH1 univ f f') :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ,
      Big ((n:ℝ) ^ (1/200:ℝ)) x n (log n) (lineCount f' n) := by
  filter_upwards [big_ev domain hf (le_refl 1),
    eventually_log_le 1 (by norm_num : (0:ℝ) < 1/200) one_pos,
    eventually_ge_atTop 1] with n ⟨x,h⟩ hl hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi := one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/200)
  have he : (n:ℝ) ^ (1/200:ℝ) * n ^ (1/200:ℝ) = x := by
    rw [← rpow_add h.n0, h.pow, ← rpow_natCast_mul h.x0.le]
    norm_num
  rw [rpow_one,one_mul] at hl
  exact ⟨x,hi,(le_mul_of_one_le_right (by positivity) hi).trans_eq he,
    h.pow,h.log1,(mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq he,h.low,h.high⟩

/-- Unlike the fixed-tolerance statement, the sample-size threshold here
is uniform in the tolerance and in the countable comparison family. -/
theorem moving_tie (hf : LineH1 univ f f') :
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ η : ℝ, (n:ℝ)^(-(1/400):ℝ) ≤ η →
      ∀ D : Set (ℝ × ℝ), D.Countable →
      (∀ P ∈ D, |P.1 - lineCount f' n| ≤ δ * lineCount f' n ∧ P.2 ∈ Ico (0:ℝ) 1) →
      sampleLaw f n (TieP f n D (η * LineGap.gapScale f' n) (1/8)) ≤
        ENNReal.ofReal (K * η) := by
  obtain ⟨j, _, hp, hg⟩ := exists_unit domain hf
  obtain ⟨F, hF1, hF⟩ := hg.bounded
  obtain ⟨Cc, cc, hCc, hcc, hK⟩ := couple hg
  obtain ⟨θ₀, hθ₀, c, hc, C, hC, κ, hκ0, hκ, m₁, _, hV⟩ := var_pair hg j
  let Ff := 1 + √(∫ t, f' t ^ 2)
  let ε : ℝ := 1/8
  have hε : 0 < ε := by unfold ε; norm_num
  have hmin : 0 < min 1 c := by positivity
  let w := 2 * (|(j:ℝ)| + 2) + 2
  let A := 11 + 8 * Cc / cc
  let B := (3 * (cellB c C / 2 + 3) ^ 2 + 1) *
    (8 * exp 8 / (min 1 c * (ε / 4) / 2) * (24 * θ₀ / pj f j))
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A+B,by positivity,κ/2,by positivity,?_⟩
  let T : Set ℝ := {6, 4 / κ, 32, cellB c C / ε + 1, 2 * F, 20,
      16 * Cc, 4 * F * w * (w + 2), 2 * F * (w + 2), w + 2, 24 * (2 * w + 1),
      32 * Ff * (4 * Ff + 2), 2 / pj f j, 16 * C / (min 1 c * (ε / 4) / 2),
      4800 * C / (min 1 c * (ε / 4) / 2)}
  obtain ⟨L,hL⟩ := (show T.Finite by unfold T; exact Set.toFinite _).bddAbove
  filter_upwards [big_moving hf, (hf.count_tendsto domain).eventually_ge_atTop m₁,
    (tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/200)).eventually_ge_atTop L,
    (tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/400)).eventually_ge_atTop (44 + 14*w)]
    with n ⟨x,h⟩ hm hL' hw η hη D hDc hD
  have hn := h.n0
  have he : 0 < η := lt_of_lt_of_le (by positivity) hη
  have ht : (n:ℝ)^(1/400:ℝ) ≤ n^(1/200:ℝ) * η := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hη (by positivity))
    rw [← rpow_add hn]; norm_num
  have hy : (44+14*w)/η ≤ n^(1/200:ℝ) := (div_le_iff₀ he).mpr (hw.trans ht)
  have ha : 1 ≤ x * η := by
    have : (1:ℝ) ≤ n^(1/400:ℝ) := by unfold w at hw; linarith [abs_nonneg (j:ℝ)]
    exact (this.trans ht).trans (mul_le_mul_of_nonneg_right h.large he.le)
  refine (near_tie_one (line_weak domain hf) (LineH1.le_bound domain hf) (by positivity) hp hg hF
    (by linarith) hK hCc hcc (fun M h1 h2 => hV _ hm M h1 h2) hθ₀ hC hc hκ hκ0 he hε
    (by unfold ε; norm_num) rfl ?_ h hDc
    (fun P hP => ⟨by have := (hD P hP).1; linarith, (hD P hP).2⟩)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · intro y hy'
    by_cases hye : y = (44+14*w)/η
    · exact hye.le.trans hy
    apply le_trans _ hL'
    apply hL
    unfold T
    simp only [mem_insert_iff,mem_singleton_iff] at hy' ⊢
    tauto
  · have hu : A / x ≤ A * η := (div_le_iff₀ h.x0).mpr (by
      linarith only [mul_le_mul_of_nonneg_left ha hA.le])
    unfold A at hu ⊢
    unfold B
    rw [add_mul _ _ η]; refine add_le_add hu ?_; exact le_of_eq (by ring)

private def central (δ : ℝ) (f' : ℝ → ℝ) (n m : ℕ) : Prop :=
  0 < m ∧ |(m:ℝ) - lineCount f' n| ≤ δ * lineCount f' n

def closePair (f f' : ℝ → ℝ) (η : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ m k : ℕ, ∃ p q : Fin 8, 0 < m ∧ 0 < k ∧ (m,p) ≠ (k,q) ∧
    loss f (1/m) (edge m p) X ≤ bestLoss eightGrids f X + η * LineGap.gapScale f' n ∧
    loss f (1/k) (edge k q) X ≤ bestLoss eightGrids f X + η * LineGap.gapScale f' n

/-- Uniform over tolerances, including zero, and over every positive integer count. -/
theorem gap_eight_rate (hf : LineH1 univ f f') :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ η ∈ Icc (0:ℝ) 1,
      sampleLaw f n {X | closePair f f' η X} ≤
        ENNReal.ofReal (K * (η + (n:ℝ)^(-(1/400):ℝ))) := by
  obtain ⟨K,hK,δ,hd,h⟩ := moving_tie hf
  obtain ⟨ρ,hρ,B,hB,hfar⟩ :=
    hf.far_margin domain (𝒢 := freeGrids) (Or.inl ⟨rfl,rfl⟩) hd
  refine ⟨K+B+1,by positivity,?_⟩
  filter_upwards [h,hfar,reference_rate hf hρ,eventually_ge_atTop 1] with n ht hf' hr hn η he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let r := (n:ℝ)^(-(1/400):ℝ)
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hη := he.1
  have hgap : 0 ≤ LineGap.gapScale f' n := by unfold LineGap.gapScale; positivity
  have hB' : B / n ≤ B * r := by
    rw [div_eq_mul_inv,← rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn' (by norm_num)) hB.le
  let G (z : ℕ × Fin 8) : ℝ × ℝ := (1/z.1,edge z.1 z.2)
  let D := (fun z => nrm (G z)) '' {z | central δ f' n z.1}
  have hc : D.Countable := (Set.to_countable _).image _
  have hd' : ∀ P ∈ D, |P.1 - lineCount f' n| ≤ δ * lineCount f' n ∧ P.2 ∈ Ico (0:ℝ) 1 := by
    rintro _ ⟨⟨m,p⟩,hz,rfl⟩
    refine ⟨?_, Int.fract_nonneg _, Int.fract_lt_one _⟩
    simp only [nrm,G,one_div_one_div]
    exact (show central δ f' n m from hz).2
  have ht' := ht (η+r) (le_add_of_nonneg_left hη) D hc hd'
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hr hf')) ht').trans ?_))
  · rintro X ⟨m,k,p,q,hm,hk,hne,hl,hl'⟩
    apply or_iff_not_imp_left.mpr
    intro hx
    simp only [mem_union,mem_ofPred_eq,not_or] at hx
    have hc' (i : ℕ) (s : Fin 8) (hi : 0 < i)
        (hlow : loss f (1/i) (edge i s) X ≤ bestLoss eightGrids f X + η * LineGap.gapScale f' n) :
        central δ f' n i := by
      refine ⟨hi,le_of_not_gt fun hbad => hx.2 ⟨(1/i,edge i s),?_,?_,?_⟩⟩
      · change 0 < 1/(i:ℝ); positivity
      · simpa only [one_div_one_div]
      · exact lt_of_le_of_lt (hlow.trans (add_le_add le_rfl (mul_le_of_le_one_left hgap he.2)))
          (lt_of_not_ge hx.1)
    have h1 := hc' m p hm hl
    have h2 := hc' k q hk hl'
    have aux (j : ℕ) (uPhase : Fin 8) (hj : central δ f' n j)
        (hu : loss f (1/j) (edge j uPhase) X ≤ bestLoss eightGrids f X + η * LineGap.gapScale f' n) :
        ∀ P ∈ D, lossP f X (nrm (G (j,uPhase))) ≤ lossP f X P + (η+r) * LineGap.gapScale f' n := by
      rintro _ ⟨⟨i,s⟩,hi,rfl⟩
      have hi' : central δ f' n i := hi
      have hpos (u : ℕ) (v : Fin 8) (h : central δ f' n u) : 0 < (G (u,v)).1 := by
        have := h.1
        change 0 < 1/(u:ℝ); positivity
      rw [lossP_nrm _ (hpos j uPhase hj),lossP_nrm _ (hpos i s hi')]
      exact hu.trans (add_le_add (bestLoss_eight_le X hi'.1 s)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr0) hgap))
    exact ⟨_,⟨(m,p),h1,rfl⟩,_,⟨(k,q),h2,rfl⟩,(phase_separated h1.1 hne).trans gridDist_le,
      aux m p h1 hl,aux k q h2 hl'⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change r + B / n + K * (η+r) ≤ (K+B+1) * (η+r)
    linarith only [hB',hη,mul_nonneg hB.le hη]

end OracleCount.RegularSecond.Aggregate.Phases
