module

public import GridCounts.Hit

/-! A walk of Q cells and a set I of cells, each with one target count close
to the mean. If the pairs of I are not too crowded, the walk meets one of the
targets with probability bounded below. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- The second moment step only uses the single-site and pair bounds. -/
theorem none_of_crowd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Finset ℕ} {A : ℕ → Set Ω} {ρ : ℕ → ℕ → ℝ} {Q : ℕ} {s c C μ : ℝ}
    (hs0 : 0 < s) (hq0 : 0 < √(Q:ℝ)) (hc : 0 < c) (hC0 : 0 < C) (hμ : 1 ≤ μ)
    (hcard : μ*(s*√(Q:ℝ))/100 ≤ I.card) (hAm : ∀ i, MeasurableSet (A i))
    (hlower : ∀ i ∈ I, c/(2*(s*√(Q:ℝ))) ≤ P.real (A i))
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i < j → P.real (A i ∩ A j) ≤ P.real (A i)*ρ i j)
    (hρsum : ∀ i ∈ I, ∑ j ∈ I.filter (fun j => i < j), ρ i j ≤ 40*C*μ) :
    P.real {w | ∀ i ∈ I, w ∉ A i} ≤ 1-min (1/2) (c/(200*(1+80*C))) := by
  have hμ0 : 0 < μ := by linarith
  let D := 1+80*C
  have hD : 0 < D := by positivity
  let p := min (1/2) (c/(200*D))
  let a := ∑ i ∈ I, P.real (A i)
  have ha : c*μ/200 ≤ a := by
    calc c*μ/200 = μ*(s*√(Q:ℝ))/100*(c/(2*(s*√(Q:ℝ)))) := by field_simp; norm_num
      _ ≤ I.card*(c/(2*(s*√(Q:ℝ)))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _ ∈ I, c/(2*(s*√(Q:ℝ))) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlower
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hsecond : ∑ i ∈ I, ∑ j ∈ I, P.real (A i ∩ A j) ≤ a*(1+80*C*μ) := by
    have hle (i) (hi : i ∈ I) (j) (hj : j ∈ I) : P.real (A i ∩ A j) ≤
        (if i = j then P.real (A i) else 0) + (if i < j then P.real (A i)*ρ i j else 0) +
        (if j < i then P.real (A j)*ρ j i else 0) := by
      rcases lt_trichotomy i j with h1|h1|h1
      · rw [ite_eq_right h1.ne,ite_eq_left h1,ite_eq_right h1.not_gt,zero_add,add_zero]
        exact hpair i hi j hj h1
      · subst h1; simp
      · rw [ite_eq_right h1.ne',ite_eq_right h1.not_gt,ite_eq_left h1,zero_add,zero_add,inter_comm]
        exact hpair j hj i hi h1
    have hT : ∑ i ∈ I, ∑ j ∈ I, (if i < j then P.real (A i)*ρ i j else 0) ≤ a*(40*C*μ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hρsum i hi) measureReal_nonneg
    calc _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then P.real (A i) else 0) +
          (if i < j then P.real (A i)*ρ i j else 0) + (if j < i then P.real (A j)*ρ j i else 0)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hle i hi j hj
      _ = ∑ i ∈ I, ∑ j ∈ I, (if i = j then P.real (A i) else 0) +
          ∑ i ∈ I, ∑ j ∈ I, (if i < j then P.real (A i)*ρ i j else 0) +
          ∑ i ∈ I, ∑ j ∈ I, (if j < i then P.real (A j)*ρ j i else 0) := by
        simp_rw [Finset.sum_add_distrib]
      _ ≤ a + a*(40*C*μ) + a*(40*C*μ) := by
        refine add_le_add (add_le_add (le_of_eq ?_) hT) ?_
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_ite_eq]; simp [hi]
        · rw [Finset.sum_comm]; exact hT
      _ = _ := by ring
  have hnone := none_le (P := P) I A (fun i _ => hAm i) (1/(D*μ))
  have hstep : (1/(D*μ))^2*∑ i ∈ I, ∑ j ∈ I, P.real (A i ∩ A j) ≤ 1/(D*μ)*a := by
    have h1 : 1+80*C*μ ≤ D*μ := by unfold D; nlinarith
    calc _ ≤ (1/(D*μ))^2*(a*(D*μ)) := mul_le_mul_of_nonneg_left
          (hsecond.trans (mul_le_mul_of_nonneg_left h1 ha0)) (by positivity)
      _ = _ := by field_simp
  have hfin : c/(200*D) ≤ 1/(D*μ)*a := by
    calc c/(200*D) = 1/(D*μ)*(c*μ/200) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hpm : p ≤ c/(200*D) := min_le_right _ _
  change P.real {w | ∀ i ∈ I, w ∉ A i} ≤ 1-p
  change _ ≤ 1-2*(1/(D*μ))*a+_ at hnone
  linarith

theorem avoid_points (K : ℝ) (hK : 1 ≤ K) : ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    ∀ (n G Q : ℕ) (dir : Bool) (o y z : ℕ) (I : Finset ℕ) (t : ℕ → ℕ) (μ : ℝ), 0 < n → 0 < G →
      0 < Q → y+Q ≤ z → Fits G dir o z → I ⊆ Finset.Ioc (Q/2) Q → 1 ≤ μ →
      μ*(√((n:ℝ)/G)*√(Q:ℝ))/100 ≤ I.card →
      (∀ i ∈ I, ∑ j ∈ I.filter (fun j => i < j), min 1 (1/(√((n:ℝ)/G)*√((j:ℝ)-i))) ≤ 40*μ) →
      8*K ≤ √((n:ℝ)/G)*√(Q:ℝ) →
      (∀ i ∈ I, |(t i:ℝ) - stepRate n G dir o y (y+i)| ≤ K*(√((n:ℝ)/G)*√(Q:ℝ))) →
      (poissonSample uniformTime n).real
        {w | ∀ i ∈ I, countIn (stepCell G dir o y (y+i)) w ≠ t i} ≤ 1-p := by
  obtain ⟨C,hC,hatom⟩ := stepCell_atom
  obtain ⟨c,hc,hlow⟩ := poisson_atom_lower (2*K) (by linarith)
  have hC0 : 0 < C := by linarith
  let D := 1+80*C
  have hD : 0 < D := by unfold D; linarith
  let p := min (1/2) (c/(200*D))
  have hp : 0 < p := lt_min (by norm_num) (by positivity)
  refine ⟨p,hp,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro n G Q dir o y z I t μ hn hG hQ hyz hf hIQ hμ hcard hcrowd hbig ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : s^2 = (n:ℝ)/G := sq_sqrt (by positivity)
  have hq0 : 0 < √(Q:ℝ) := by positivity
  have hqq : √(Q:ℝ)^2 = Q := sq_sqrt (by positivity)
  have hμ0 : 0 < μ := by linarith
  let P := poissonSample uniformTime n
  let N (i : ℕ) (w : Batch) : ℕ := countIn (stepCell G dir o y (y+i)) w
  let A (i : ℕ) : Set Batch := {w | N i w = t i}
  have hNm (i) : Measurable (N i) := measurable_countIn (measurableSet_stepCell _ _ _ _ _)
  have hAm (i) : MeasurableSet (A i) := hNm i (measurableSet_singleton (t i))
  have hI {i} (hi : i ∈ I) : Q/2 < i ∧ i ≤ Q := Finset.mem_Ioc.mp (hIQ hi)
  have hlower (i) (hi : i ∈ I) : c/(2*(s*√(Q:ℝ))) ≤ P.real (A i) := by
    obtain ⟨hi1,hi2⟩ := hI hi
    obtain ⟨r,hr,hlaw⟩ := stepCell_law (n := n) hG (show y ≤ y+i by omega)
      (show y+i ≤ z by omega) hf
    obtain ⟨hb1,hb2⟩ := stepRate_bounds (n := n) hG (show y ≤ y+i by omega)
      (show y+i ≤ z by omega) hf
    rw [← hr,← hss] at hb1 hb2
    push_cast at hb1 hb2
    rw [show (y:ℝ)+i-y = i by ring] at hb1 hb2
    have hi3 : (Q:ℝ)/2 ≤ i := by
      have : Q ≤ 2*i := by omega
      have : (Q:ℝ) ≤ 2*i := by exact_mod_cast this
      linarith
    have hi4 : (i:ℝ) ≤ Q := by exact_mod_cast hi2
    have hs2 : 0 < s^2 := by positivity
    have hrlo : (s*√(Q:ℝ))^2/4 ≤ r := by
      rw [mul_pow,hqq]; nlinarith
    have hrhi : (r:ℝ) ≤ (2*(s*√(Q:ℝ)))^2 := by
      rw [mul_pow,mul_pow,hqq]; nlinarith
    have hsq8 : 8 ≤ s*√(Q:ℝ) := by linarith
    have hr1 : 1 ≤ (r:ℝ) := by nlinarith
    have hrsq : s*√(Q:ℝ)/2 ≤ √(r:ℝ) := by
      apply le_sqrt_of_sq_le; rw [div_pow]; linarith
    have hrsq' : √(r:ℝ) ≤ 2*(s*√(Q:ℝ)) := by
      rw [sqrt_le_left (by positivity)]; exact hrhi
    have hti := ht i hi
    rw [← hr] at hti
    change _ ≤ P.real {w | countIn (stepCell G dir o y (y+i)) w = t i}
    rw [hlaw (t i)]
    refine le_trans ?_ (hlow r hr1 (t i) (hti.trans ?_))
    · exact div_le_div_of_nonneg_left hc.le (by linarith) hrsq'
    · nlinarith
  let ρ (i j : ℕ) : ℝ := C*min 1 (1/(s*√((j:ℝ)-i)))
  have hpair (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hij : i < j) :
      P.real (A i ∩ A j) ≤ P.real (A i)*ρ i j := by
    obtain ⟨hi1,hi2⟩ := hI hi
    obtain ⟨hj1,hj2⟩ := hI hj
    let M (w : Batch) : ℕ := countIn (stepCell G dir o (y+i) (y+j)) w
    have hsplit (w) : N j w = N i w + M w := stepCell_split (by omega) (by omega) w
    let F : Set Batch := {w | M w = t j-t i}
    have hE : MeasurableSet[regionField (stepCell G dir o y (y+i))] (A i) :=
      region_count (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _)
        Subset.rfl (measurableSet_singleton (t i))
    have hF : MeasurableSet[regionField (stepCell G dir o (y+i) (y+j))] F :=
      region_count (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _)
        Subset.rfl (measurableSet_singleton (t j-t i))
    have hsub : A i ∩ A j ⊆ A i ∩ F := by
      rintro w ⟨h1,h2⟩
      have h1' : N i w = t i := h1
      have h2' : N j w = t j := h2
      have := hsplit w
      exact ⟨h1,show M w = t j-t i by omega⟩
    have hFp : P.real F ≤ ρ i j := by
      have h1 := hatom n G dir o (y+i) (y+j) z hn hG (by omega) (by omega) hf (t j-t i)
      push_cast at h1
      rw [show (y:ℝ)+j-(y+i) = j-i by ring] at h1
      change _ ≤ C*min 1 _
      rw [mul_min_of_nonneg _ _ hC0.le,mul_one,mul_one_div]
      exact le_min (measureReal_le_one.trans hC) h1
    calc _ ≤ P.real (A i ∩ F) := measureReal_mono hsub (measure_ne_top _ _)
      _ = P.real (A i)*P.real F := region_pair n (measurableSet_stepCell _ _ _ _ _)
          (measurableSet_stepCell _ _ _ _ _) (stepCell_disjoint le_rfl) hE hF
      _ ≤ _ := mul_le_mul_of_nonneg_left hFp measureReal_nonneg
  have hρsum (i) (hi : i ∈ I) : ∑ j ∈ I.filter (fun j => i < j), ρ i j ≤ 40*C*μ := by
    unfold ρ
    rw [← Finset.mul_sum]
    calc _ ≤ C*(40*μ) := mul_le_mul_of_nonneg_left (hcrowd i hi) hC0.le
      _ = _ := by ring
  exact none_of_crowd hs0 hq0 hc hC0 hμ hcard hAm hlower hpair hρsum

end OracleCount.GridFine
