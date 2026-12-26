module

public import RegularSecond.Maxima.Upper
public import RegularSecond.Maxima.Second
public import RegularSecond.Maxima.Gradient

/-! # The lower half of Lemma 1 -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace Maxima

section
variable {κ : Type*} [Fintype κ]

theorem gForm_add (A A' : Matrix κ κ ℝ) (b b' w : κ → ℝ) :
    gForm (A + A') (b + b') w = gForm A b w + gForm A' b' w := by
  rw [gForm_eq, gForm_eq, gForm_eq, add_mulVec, dotProduct_add, add_dotProduct, trace_add]; ring

theorem gVar_add (A A' : Matrix κ κ ℝ) (b b' : κ → ℝ) :
    gVar (A + A') (b + b') = gVar A b + gVar A' b' + 2 * gCov A b A' b' := by
  simp only [gVar, gCov, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib, Matrix.add_apply,
    Pi.add_apply]
  have e1 : ∀ j k, (2 * ((A j k + A' j k) * A j k) + 2 * ((A j k + A' j k) * A' j k)) =
    2 * (A j k * A j k) + 2 * (A' j k * A' j k) + 2 * (2 * (A j k * A' j k)) := fun j k => by ring
  have e2 : ∀ j, ((b j + b' j) * b j + (b j + b' j) * b' j) =
    b j * b j + b' j * b' j + 2 * (b j * b' j) := fun j => by ring
  simp only [e1, e2, Finset.sum_add_distrib]
  ring

theorem opBound_add {A A' : Matrix κ κ ℝ} {q : ℝ} (h : OpBound A q) (h' : OpBound A' q) :
    OpBound (A + A') (2 * q) := by
  refine (opBound_iff _ _).2 ⟨by linarith [h.1], fun w => ?_⟩
  rw [← nrm_sq, ← nrm_sq, ← mul_pow, add_mulVec]
  refine pow_le_pow_left₀ (nrm_nonneg _) ((nrm_add _ _).trans ?_) 2
  linarith [nrm_mulVec h w, nrm_mulVec h' w]

/-- One form exceeds x with probability $e^{-x^2/2(1+o(1))}$. -/
theorem form_lower {A : Matrix κ κ ℝ} (hs : A.IsSymm) {q : ℝ} (hq : OpBound A q) {b : κ → ℝ}
    {x s δ : ℝ} (hx : 0 < x) (h0 : 0 < s) (h1 : s ≤ 1) (hδ : 0 ≤ δ) (hδs : 2600 * δ ≤ s ^ 2)
    (hsx : 4 ≤ (s * x) ^ 2) (hqx : q * x ≤ δ) (hv : |gVar A b - 1| ≤ δ) :
    1/2 * exp (-(x ^ 2 * (1/2 + 5 * s))) ≤ (normalLaw κ).real {w | x ≤ gForm A b w} := by
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have hv' := abs_le.1 hv
  have ht (θ : ℝ) (a : 0 ≤ θ) (c : θ ≤ 3 * x) : 0 ≤ θ * q ∧ θ * q ≤ 3 * δ :=
    ⟨mul_nonneg a hq.1, by nlinarith [mul_le_mul_of_nonneg_right c hq.1]⟩
  refine lower_tail (measurable_gForm A b) hx h0 h1 (η := 50 * δ) (by linarith) (by linarith) hsx
    (fun θ a c => mgf_form_integrable hs hq b a (by linarith [(ht θ a c).2]))
    (fun θ a c => le_trans (exp_le_exp.2 ?_) (mgf_form hs hq b a (by linarith [(ht θ a c).2])).1)
    (fun θ a c => (mgf_form hs hq b a (by linarith [(ht θ a c).2])).2.trans (exp_le_exp.2 ?_))
  · obtain ⟨t0, t1⟩ := ht θ a c
    have : 1 - 50 * δ ≤ gVar A b * (1 - 8 * (θ * q)) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ θ ^ 2 / 2 by positivity)
    linarith
  · obtain ⟨t0, t1⟩ := ht θ a c
    have : gVar A b * (1 + 8 * (θ * q)) ≤ 1 + 50 * δ := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ θ ^ 2 / 2 by positivity)
    linarith

/-- Two forms exceed x together with probability at most $e^{-x^2(1-o(1))}$. -/
theorem form_pair {A A' : Matrix κ κ ℝ} (hs : A.IsSymm) (hs' : A'.IsSymm) {q : ℝ}
    (hq : OpBound A q) (hq' : OpBound A' q) {b b' : κ → ℝ} {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1/32) (hqx : q * x ≤ δ) (hv : |gVar A b - 1| ≤ δ) (hv' : |gVar A' b' - 1| ≤ δ)
    (hc : gCov A b A' b' ≤ δ) :
    (normalLaw κ).real ({w | x ≤ gForm A b w} ∩ {w | x ≤ gForm A' b' w}) ≤
      exp (-(x ^ 2 * (1 - 19 * δ))) := by
  have hsub : {w | x ≤ gForm A b w} ∩ {w | x ≤ gForm A' b' w} ⊆
      {w | 2 * x ≤ gForm (A + A') (b + b') w} := by
    rintro w ⟨h1, h2⟩
    have h1' : x ≤ gForm A b w := h1
    have h2' : x ≤ gForm A' b' w := h2
    change 2 * x ≤ _
    rw [gForm_add]; linarith
  have hxq : x * (2 * q) ≤ 2 * δ := by linarith
  have hxq0 : 0 ≤ x * (2 * q) := mul_nonneg hx.le (by linarith [hq.1])
  have hsA : (A + A').IsSymm := hs.add hs'
  have hqA := opBound_add hq hq'
  refine (measureReal_mono hsub).trans ((upper_tail hx.le
    (mgf_form_integrable hsA hqA _ hx.le (by linarith))
    (mgf_form hsA hqA _ hx.le (by linarith)).2).trans (exp_le_exp.2 ?_))
  have hV : gVar (A + A') (b + b') ≤ 2 + 4 * δ := by
    rw [gVar_add]; linarith [(abs_le.1 hv).2, (abs_le.1 hv').2]
  have : gVar (A + A') (b + b') * (1 + 8 * (x * (2 * q))) ≤ 2 + 38 * δ := by
    refine (mul_le_mul hV (show _ ≤ 1 + 16 * δ by linarith) (by linarith) (by linarith)).trans ?_
    nlinarith
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ x ^ 2 / 2 by positivity)
  linarith

theorem exp_neg_le {a c : ℝ} (hc : 0 < c) (h : 1 / c ≤ a) : exp (-a) ≤ c := by
  have h1 := add_one_le_exp a
  rw [exp_neg, inv_le_comm₀ (exp_pos _) hc, ← one_div]
  linarith

end

section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The second moment bound: the level is exceeded with probability at least $e^{-\kappa L^2}$. -/
theorem union_lower (A : ι → Matrix κ κ ℝ) (b : ι → κ → ℝ) {q ε s δ L : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1) (h0 : 0 < s) (hsε : 16000 * s ≤ ε ^ 2) (hδ : 0 ≤ δ)
    (hδs : 2600 * δ ≤ s ^ 2) (hN : (Fintype.card ι : ℝ) = exp (L ^ 2 / 2)) (hL : 4 ≤ s * L)
    (hs : ∀ i, (A i).IsSymm) (hq : ∀ i, OpBound (A i) q) (hqL : q * L ≤ δ)
    (hv : ∀ i, |gVar (A i) (b i) - 1| ≤ δ)
    (hc : ∀ i j, i ≠ j → gCov (A i) (b i) (A j) (b j) ≤ δ) :
    1 ≤ 6 * exp (11 * s * L ^ 2) *
      (normalLaw κ).real (⋃ i, {w | (1 - ε / 2) * L ≤ gForm (A i) (b i) w}) := by
  obtain ⟨e0, e1⟩ := hε
  have hs1 : s ≤ 1 := by nlinarith
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hL0 : 0 < L := by
    by_contra h
    nlinarith [mul_nonneg h0.le (neg_nonneg.2 (not_lt.1 h))]
  set x := (1 - ε / 2) * L with hx
  have hx0 : 0 < x := mul_pos (by linarith) hL0
  have hxL : x ≤ L := by nlinarith
  have hLx : L ≤ 2 * x := by nlinarith
  have hx2 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hx0.le hxL 2
  have hsx : 4 ≤ (s * x) ^ 2 := by
    have : 2 ≤ s * x := by nlinarith
    nlinarith
  have hqx (i : ι) : q * x ≤ δ := (mul_le_mul_of_nonneg_left hxL (hq i).1).trans hqL
  set p := 1/2 * exp (-(x ^ 2 * (1/2 + 5 * s))) with hp
  have hp0 : 0 < p := by positivity
  have hNp : 1/2 ≤ Fintype.card ι * p := by
    rw [hN, hp, mul_left_comm, ← exp_add]
    have : 0 ≤ L ^ 2 / 2 + -(x ^ 2 * (1/2 + 5 * s)) := by
      have a1 : x ^ 2 * (1 + 10 * s) ≤ L ^ 2 := by
        have b1 : (1 - ε / 2) ^ 2 * (1 + 10 * s) ≤ 1 := by
          have c1 : (1 - ε / 2) ^ 2 ≤ 1 - 3 / 4 * ε := by nlinarith
          have c2 : 10 * s ≤ ε / 1600 := by nlinarith
          have c3 := mul_le_mul c1 (show 1 + 10 * s ≤ 1 + ε / 1600 by linarith) (by linarith)
            (by linarith)
          nlinarith
        have := mul_le_mul_of_nonneg_right b1 (sq_nonneg L)
        rw [hx]; linarith
      linarith
    linarith [one_le_exp this]
  have h := second_moment (P := normalLaw κ) (S := fun i => {w | x ≤ gForm (A i) (b i) w})
    (fun i => measurableSet_le measurable_const (measurable_gForm _ _)) hp0
    (exp_pos (-(x ^ 2 * (1 - 19 * δ)))).le
    (fun i => form_lower (hs i) (hq i) hx0 h0 hs1 hδ hδs hsx (hqx i) (hv i))
    (fun i j hij => form_pair (hs i) (hs j) (hq i) (hq j) hx0 hδ (by linarith) (hqx i) (hv i)
      (hv j) (hc i j hij)) hNp
  refine h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  have e : exp (-(x ^ 2 * (1 - 19 * δ))) / p ^ 2 = 4 * exp (x ^ 2 * (10 * s + 19 * δ)) := by
    rw [hp, mul_pow (1/2 : ℝ), ← exp_natCast_mul, div_eq_iff (by positivity)]
    rw [show 4 * exp (x ^ 2 * (10 * s + 19 * δ)) * ((1/2) ^ 2 *
      exp ((2:ℕ) * -(x ^ 2 * (1/2 + 5 * s)))) = exp (x ^ 2 * (10 * s + 19 * δ)) *
      exp ((2:ℕ) * -(x ^ 2 * (1/2 + 5 * s))) by ring, ← exp_add]
    congr 1; push_cast; ring
  rw [e]
  have h1 : exp (x ^ 2 * (10 * s + 19 * δ)) ≤ exp (11 * s * L ^ 2) := by
    refine exp_le_exp.2 ?_
    have : x ^ 2 * (10 * s + 19 * δ) ≤ L ^ 2 * (11 * s) :=
      mul_le_mul hx2 (by linarith) (by positivity) (by positivity)
    linarith
  have h2 : 1 ≤ exp (11 * s * L ^ 2) := one_le_exp (by positivity)
  linarith

/-- The lower half for a family of size $e^{L^2/2}$. -/
theorem maxima_lower (A : ι → Matrix κ κ ℝ) (b : ι → κ → ℝ) {q ε s δ L : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1) (hsε : 16000 * s = ε ^ 2) (hδs : 2600 * δ = s ^ 2)
    (hN : (Fintype.card ι : ℝ) = exp (L ^ 2 / 2)) (hL : 4 ≤ s * L)
    (hs : ∀ i, (A i).IsSymm) (hq : ∀ i, OpBound (A i) q) (hqL : q * L ≤ δ)
    (hv : ∀ i, |gVar (A i) (b i) - 1| ≤ δ)
    (hc : ∀ i j, i ≠ j → gCov (A i) (b i) (A j) (b j) ≤ δ) :
    (normalLaw κ).real {w | ∀ i, gForm (A i) (b i) w < (1 - ε) * L} ≤ ε := by
  have h0 : 0 < s := by nlinarith [hε.1, pow_pos hε.1 2]
  have hδ : 0 ≤ δ := by nlinarith [sq_nonneg s]
  have hU := union_lower A b hε h0 hsε.le hδ hδs.le hN hL hs hq hqL hv hc
  obtain ⟨e0, e1⟩ := hε
  have hs1 : s ≤ 1 := by nlinarith
  have hδ1 : δ ≤ 1/32 := by nlinarith
  have hL0 : 0 < L := by
    by_contra h
    nlinarith [mul_nonneg h0.le (neg_nonneg.2 (not_lt.1 h))]
  set S := ⋃ i, {w | (1 - ε / 2) * L ≤ gForm (A i) (b i) w}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (measurable_gForm _ _)
  set r := ε / 12 * L with hr
  have hr0 : 0 < r := by positivity
  have hrL : r ≤ L := by nlinarith
  set B := {w : κ → ℝ | ∀ a ∈ S, r ≤ nrm (w - a)}
  set D := ⋃ i, {w : κ → ℝ | 2 < nrm (A i *ᵥ w)}
  have hv2 (i : ι) : gVar (A i) (b i) ≤ 2 := by linarith [(abs_le.1 (hv i)).2]
  have hsub : {w | ∀ i, gForm (A i) (b i) w < (1 - ε) * L} ⊆ B ∪ D := by
    intro w hw
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨hB, hD⟩ := h
    simp only [B, mem_ofPred_eq, not_forall, not_le] at hB
    obtain ⟨a, ha, har⟩ := hB
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    have hD' : nrm (A i *ᵥ w) ≤ 2 := not_lt.1 fun hh => hD (mem_iUnion.2 ⟨i, hh⟩)
    have hqr : q * r ≤ 1/2 := (mul_le_mul_of_nonneg_left hrL (hq i).1).trans (by linarith)
    have h1 := form_step (hs i) (hq i) (hv2 i) hqr hD' har.le
    have h2 : (1 - ε / 2) * L ≤ gForm (A i) (b i) a := hi
    have h3 : gForm (A i) (b i) w < (1 - ε) * L := hw i
    rw [hr] at h1; linarith
  have hsL : 16 ≤ s ^ 2 * L ^ 2 := by nlinarith
  have hse : s ^ 2 ≤ ε ^ 3 / 16000 := by
    have : s ≤ ε / 16000 := by nlinarith
    have := mul_le_mul_of_nonneg_left this h0.le
    have h3 : s * (ε / 16000) = ε ^ 3 / 16000 / 16000 := by
      have : s = ε ^ 2 / 16000 := by linarith
      rw [this]; ring
    have : 0 ≤ ε ^ 3 := by positivity
    nlinarith
  have hLe : 256000 ≤ ε ^ 3 * L ^ 2 := by
    have := mul_le_mul_of_nonneg_right hse (sq_nonneg L)
    linarith
  have hBb : (normalLaw κ).real B ≤ ε / 2 := by
    have h1 := enlarge_coord hS hr0
    have hB0 : 0 ≤ (normalLaw κ).real B := measureReal_nonneg
    have h2 : (normalLaw κ).real B ≤
        6 * exp (11 * s * L ^ 2) * ((normalLaw κ).real B * (normalLaw κ).real S) := by
      nlinarith [mul_le_mul_of_nonneg_left hU hB0]
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [mul_assoc, ← exp_add] at h3
    have h4 : exp (11 * s * L ^ 2 + -(r ^ 2 / 5)) ≤ exp (-(ε ^ 2 * L ^ 2 / 1440)) := by
      refine exp_le_exp.2 ?_
      have : s = ε ^ 2 / 16000 := by linarith
      rw [hr, this]
      nlinarith [show 0 ≤ ε ^ 2 * L ^ 2 by positivity]
    have h5 : exp (-(ε ^ 2 * L ^ 2 / 1440)) ≤ ε / 12 := by
      refine exp_neg_le (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hDb : (normalLaw κ).real D ≤ ε / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
      mulVec_tail (hq i) (hv2 i) (r := 4 * L) (by positivity) (by linarith)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN, mul_left_comm, ← exp_add]
    have h4 : exp (L ^ 2 / 2 + -((4 * L) ^ 2 / 5)) ≤ exp (-L ^ 2) :=
      exp_le_exp.2 (by nlinarith [sq_nonneg L])
    have h5 : exp (-L ^ 2) ≤ ε / 4 := by
      refine exp_neg_le (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      have : ε ^ 3 * L ^ 2 ≤ ε * L ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_pos e0 e0]) (sq_nonneg L)
      linarith
    linarith
  have := (measureReal_mono hsub).trans (measureReal_union_le (μ := normalLaw κ) B D)
  linarith

end
end Maxima

theorem maximaLower : MaximaLower := by
  intro ε hε
  have h0 := hε.1
  set s := ε ^ 2 / 16000 with hs
  have hs0 : 0 < s := by positivity
  refine ⟨s ^ 2 / 2600, by positivity, exp ((4 / s) ^ 2 / 2), ?_⟩
  intro κ ι _ _ A b q hN hsy hq hqL hv hc
  have hN1 : (1:ℝ) ≤ Fintype.card ι := (one_le_exp (by positivity)).trans hN
  refine Maxima.maxima_lower A b hε (s := s) (δ := s ^ 2 / 2600) (by rw [hs]; ring) (by ring)
    (eq_exp_gLevel hN1) ?_ hsy hq hqL hv hc
  have h1 : (4 / s) ^ 2 ≤ gLevel (Fintype.card ι) ^ 2 := by
    have := (le_log_iff_exp_le (by linarith)).2 hN
    rw [gLevel_sq hN1]; linarith
  have h2 := (abs_le_of_sq_le_sq' h1 (gLevel_nonneg _)).2
  rw [div_le_iff₀ hs0] at h2
  linarith

end OracleCount.RegularSecond
