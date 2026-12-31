module
public import RegularSecond.AIC.LogWinner

/-! # Both tails of the Pearson statistic at every count through n^4
See oracle/notes/regular-ranking.md sections 13.1 and 15.15. -/
open MeasureTheory ProbabilityTheory Real Finset Filter
open OracleCount.RegularSecond.Upper
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c F x : ℝ}

def clippedWeighted (f : ℝ → ℝ) (n m : ℕ) (w : ℕ → ℝ) (B : ℝ) (b : Batch) :=
  ∑ j ∈ range m, min (w j * ((countIn (cell (1/m) 0 (j:ℤ)) b : ℝ) - n*pr f m j)^2) B

theorem weighted_poisson (hf : UnitH1 f f') {B : ℝ} {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ j ∈ range m, w j ≤ 1) (hb : 0 ≤ B)
    (hF : 1 ≤ F) (hfF : ∀ y, f y ≤ F) (hn : 0 < n) (hm : 0 < m) (hx : 0 < x) :
    (poissonSample (dlaw f) (n:ℝ≥0)).real {b | (∑ j ∈ range m, w j * (n * pr f m j)) +
      2*(√((6*F*n^2/m+2*n)*x)+x*B) ≤ clippedWeighted f n m w B b} ≤ exp (-x) := by
  have : IsProbabilityMeasure (dlaw f) := hf.isProbability
  let μ := dlaw f
  let P := poissonSample μ (n:ℝ≥0)
  let J := range m
  let C := fun j : ℕ => cell (1/m) 0 (j:ℤ)
  have hC (j : ℕ) : MeasurableSet (C j) := measurableSet_cell _ _ _
  let l (j : ℕ) : ℝ≥0 := n * (μ (C j)).toNNReal
  have hl (j : ℕ) : (l j : ℝ) = n * pr f m j := by
    have e : μ.real (C j) = pr f m j := hf.law_real (hC j)
    rw [← e]; simp [l,measureReal_def,ENNReal.toReal]
  let Y (j : J) (b : Batch) := w j * ((countIn (C j) b : ℝ) - l j)^2
  have hind : iIndepFun Y P := by
    have h1 : iIndepFun (fun j : J => countIn (C j)) P := countIn_independent μ _
      (fun j => hC j) fun i j hij => ucell_disjoint hm (fun h => hij (Subtype.ext h))
    exact h1.comp (fun j k => w j * ((k:ℝ)-l j)^2) fun _ => measurable_of_countable _
  have hY (j : J) : Measurable (Y j) :=
    (measurable_of_countable fun k : ℕ => w j * ((k:ℝ)-l j)^2).comp (measurable_countIn (hC j))
  have law (j : J) : MeasurePreserving (countIn (C j)) P (poissonMeasure (l j)) :=
    ⟨measurable_countIn (hC j), countIn_law μ _ (hC j)⟩
  have hL (j : J) : MemLp (Y j) 2 P :=
    ((poisson_dev (l j)).1.comp_measurePreserving (law j)).const_mul (w j)
  have e1 (j : J) : P[Y j] = w j * (n*pr f m j) := by
    have h0 : ∫ b, ((countIn (C j) b : ℝ) - l j)^2 ∂P = l j := by
      refine Eq.trans ?_ (poisson_centered (l j)).2.2.2
      rw [← (law j).map_eq, integral_map (law j).measurable.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    unfold Y
    rw [integral_const_mul, h0, hl]
  have e2 (j : J) : P[fun b => Y j b ^ 2] ≤ (6*F*n^2/m+2*n)*pr f m j := by
    have h0 : ∫ b, (((countIn (C j) b : ℝ) - l j)^2)^2 ∂P ≤ 6 * (l j:ℝ)^2 + 2 * l j := by
      refine le_trans (le_of_eq ?_) (poisson_dev (l j)).2
      rw [← (law j).map_eq, integral_map (law j).measurable.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    have h1 : w j ^ 2 ≤ 1 := pow_le_one₀ (hw j) (hw1 j j.2)
    unfold Y
    simp only [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) h1).trans ?_
    refine (show _ ≤ _ by simpa only [mul_pow] using h0).trans ?_
    rw [hl]
    have a := mul_le_mul_of_nonneg_right (hf.pr_le hm hfF j) (hf.pr_nonneg m j)
    simp only [div_eq_mul_inv] at a ⊢; linarith [mul_le_mul_of_nonneg_left a (sq_nonneg (n:ℝ))]
  have hs : ∑ j : J, P[fun b => Y j b ^ 2] ≤ 6*F*n^2/m+2*n := by
    refine (sum_le_sum fun j _ => e2 j).trans_eq ?_
    rw [univ_eq_attach, sum_attach J fun j => (6*F*n^2/m+2*n)*pr f m j,
      ← mul_sum, hf.sum_pr hm, mul_one]
  have tail := clipped_tail hind hY (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
    (fun j _ => hL j) hs hb (by positivity) hx
  have e : ∑ j : J, P[Y j] = ∑ j ∈ range m, w j * (n * pr f m j) := by
    simp only [e1,univ_eq_attach]
    exact sum_attach J fun j => w j * (n*pr f m j)
  have q (b : Batch) : ∑ j : J, min (Y j b) B = clippedWeighted f n m w B b := by
    simp only [Y,hl,univ_eq_attach]
    exact sum_attach J (fun j => min (w j * ((countIn (C j) b : ℝ) - n*pr f m j)^2) B)
  simp only [e,q] at tail
  exact tail

theorem weighted_upper (hf : UnitH1 f f') :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {F x : ℝ}, 1 ≤ F → (∀ y, f y ≤ F) →
      ∀ {n m : ℕ} {w : ℕ → ℝ}, (∀ j, 0 ≤ w j) → (∀ j ∈ range m, w j ≤ 1) →
      0 < n → 0 < m → 0 < x →
      (sampleLaw f n).real {X | (∑ j ∈ range m, w j * (n * pr f m j)) + AIC.radius F x n m ≤
        ∑ j ∈ range m, w j * xi f m X j ^ 2} ≤ (K*√n + 2*m)*exp (-x) := by
  have : IsProbabilityMeasure (dlaw f) := hf.isProbability
  obtain ⟨K,hK,h⟩ := iid_transfer (dlaw f)
  refine ⟨K,hK,?_⟩
  intro F x hF hB n m w hw hw1 hn hm hx
  have := hf.isProbability_sample n
  let B := cap F x n m
  let s := ∑ j ∈ range m, w j * (n * pr f m j)
  let E := {b : Batch | s + AIC.radius F x n m ≤ clippedWeighted f n m w B b}
  have he : MeasurableSet E := by
    apply measurableSet_le measurable_const
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_of_countable fun i : ℕ => min (w j * ((i:ℝ) - n*pr f m j)^2) B).comp
      (measurable_countIn (measurableSet_cell _ _ _))
  have hc : (sampleLaw f n).real (draw n ⁻¹' E) ≤ K*√n*exp (-x) :=
    ((h n hn).1 _ he).trans (mul_le_mul_of_nonneg_left
      (weighted_poisson hf hw hw1 (show 0 ≤ B by unfold B cap; positivity) hF hB hn hm hx)
        (by positivity))
  let A := fun j => {X : Fin n → ℝ | B ≤ xi f m X j ^ 2}
  have ha : (sampleLaw f n).real (⋃ j ∈ range m, A j) ≤ m * (2*exp (-x)) := by
    have u (j : ℕ) : (sampleLaw f n).real (A j) ≤ 2*exp (-x) := by
      apply single_cell hf hm hx (le_add_of_nonneg_left (by positivity))
      exact (mul_le_mul_of_nonneg_left (hf.pr_le hm hB j) (Nat.cast_nonneg n)).trans
        (le_add_of_nonneg_right (by positivity))
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => u j).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  refine (measureReal_mono (s₂ := (draw n ⁻¹' E) ∪ ⋃ j ∈ range m, A j) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hc ha).trans_eq (by ring)))
  intro X hX
  by_cases a : X ∈ ⋃ j ∈ range m, A j
  · exact .inr a
  left
  change s + AIC.radius F x n m ≤ clippedWeighted f n m w B (draw n X)
  refine le_trans hX (le_of_eq (sum_congr rfl fun j hj => ?_))
  have b : xi f m X j ^ 2 ≤ B := le_of_not_ge fun p => a (Set.mem_iUnion₂.mpr ⟨j,hj,p⟩)
  rw [← Upper.count_eq (by positivity)]
  exact (min_eq_left ((mul_le_of_le_one_left (sq_nonneg _) (hw1 j hj)).trans b)).symm

theorem weighted_lower (hf : UnitH1 f f') :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {F x : ℝ}, 1 ≤ F → (∀ y, f y ≤ F) →
      ∀ {n m : ℕ} {w : ℕ → ℝ}, (∀ j, 0 ≤ w j) → (∀ j ∈ range m, w j ≤ 1) →
      0 < n → 0 < m → 0 < x →
      (sampleLaw f n).real {X | (∑ j ∈ range m, w j * xi f m X j ^ 2) + AIC.radius F x n m ≤
        ∑ j ∈ range m, w j * (n * pr f m j)} ≤ K*√n*exp (-x) := by
  have : IsProbabilityMeasure (dlaw f) := hf.isProbability
  obtain ⟨K,hK,h⟩ := node_tail (dlaw f)
  refine ⟨K,hK,?_⟩
  intro F x hF hB n m w hw hw1 hn hm hx
  have := hf.isProbability_sample n
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hpr (j : ℕ) : (dlaw f).real (cell (1/m) 0 j) = pr f m j :=
    hf.law_real (measurableSet_cell _ _ _)
  let V := 6*F*n^2/m + 2*n
  have hv : 0 < V := by unfold V; positivity
  have hs : ∑ j ∈ range m, w j ^ 2 * (6 * (n * (dlaw f).real (cell (1/m) 0 (j:ℕ)))^2 +
      2 * (n * (dlaw f).real (cell (1/m) 0 (j:ℕ)))) ≤ V := by
    have h1 : ∀ j ∈ range m, w j ^ 2 * (6 * (n * (dlaw f).real (cell (1/m) 0 (j:ℕ)))^2 +
        2 * (n * (dlaw f).real (cell (1/m) 0 (j:ℕ)))) ≤ V * pr f m j := fun j hj => by
      rw [hpr]
      have a1 := hf.pr_nonneg m j
      have a2 := mul_le_mul_of_nonneg_right (hf.pr_le hm hB j) a1
      have a3 : w j ^ 2 ≤ 1 := pow_le_one₀ (hw j) (hw1 j hj)
      refine (mul_le_of_le_one_left (by positivity) a3).trans ?_
      calc _ = 6 * n ^ 2 * (pr f m j * pr f m j) + 2 * n * pr f m j := by ring
        _ ≤ 6 * n ^ 2 * (F / m * pr f m j) + 2 * n * pr f m j := by gcongr
        _ = _ := by unfold V; ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, hf.sum_pr hm, mul_one]
  have hr : 2*√(V*x) ≤ AIC.radius F x n m := by
    unfold AIC.radius
    have : 0 ≤ x*cap F x n m := by unfold cap; positivity
    unfold V; linarith
  have hr0 : 0 ≤ AIC.radius F x n m := (by positivity : 0 ≤ 2*√(V*x)).trans hr
  have hq := h (ι := ℕ) (J := range m) (C := fun j : ℕ => cell (1/m) 0 j) (O := ∅)
    (w := w) hn (fun j => measurableSet_cell _ _ _) .empty
    (fun i _ j _ hij => ucell_disjoint hm hij) hw hv hs hr0
  refine (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans (hq.2.trans ?_)
  · intro X hX
    left
    have e : coreShort (dlaw f) n (range m) (fun j : ℕ => cell (1/m) 0 j) w (draw n X) =
        ∑ j ∈ range m, w j * (n * pr f m j) - ∑ j ∈ range m, w j * xi f m X j ^ 2 := by
      rw [coreShort, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [short, ← count_eq (by positivity), xi, hpr]
      ring
    rw [e]
    linarith [hX.out]
  · have a : x ≤ (AIC.radius F x n m)^2/(2*V) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hr 2)
      rw [mul_pow,sq_sqrt (by positivity)]
      nlinarith [mul_pos hv hx]
    simp only [measureReal_empty, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    gcongr

/-- The Pearson statistic divided by n. -/
def chi (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) := 2 * quadratic f m X

theorem chi_eq (f : ℝ → ℝ) (m : ℕ) (hn : 0 < n) (X : Fin n → ℝ) :
    chi f m X = ∑ j ∈ range m, xi f m X j ^ 2 / ((n:ℝ)^2 * pr f m j) := by
  rw [chi,quadratic,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [pearson,masses,data,dite_eq_left (mem_range.mp hj),xi]
  rcases eq_or_ne (pr f m j) 0 with h|h
  · simp [h]
  · field_simp

theorem chi_nonneg (hf : UnitH1 f f') (m : ℕ) (X : Fin n → ℝ) : 0 ≤ chi f m X := by
  unfold chi quadratic
  refine mul_nonneg zero_le_two (sum_nonneg fun j _ => ?_)
  exact div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hf.pr_nonneg _ _))

theorem uniform_chi (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hF : 1 ≤ F) (hB : ∀ y, f y ≤ F) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      (sampleLaw f n).real {X | ∃ m : ℕ, 0 < m ∧ m ≤ n^4 ∧
        (m:ℝ)/(c*n^2) * AIC.radius F (20*log n) n m ≤ |chi f m X - m/n|} ≤ K/(n:ℝ)^12 := by
  obtain ⟨K,hK,h⟩ := weighted_upper hf
  obtain ⟨L,hL,l⟩ := weighted_lower hf
  refine ⟨K+L+2,by linarith,fun n hn => ?_⟩
  have := hf.isProbability_sample n
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have h4 : √n ≤ (n:ℝ)^4 := by
    apply sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,le_self_pow₀ h1.le (by decide)⟩
  let A := fun m : ℕ => {X : Fin n → ℝ |
    (m:ℝ)/(c*n^2) * AIC.radius F (20*log n) n m ≤ |chi f m X - m/n|}
  have hx : 0 < 20*log n := mul_pos (by norm_num) (log_pos h1)
  have u (m : ℕ) (hm : m ∈ Icc 1 (n^4)) :
      (sampleLaw f n).real (A m) ≤ (K+L+2)*(n:ℝ)^4 / (n:ℝ)^20 := by
    obtain ⟨a,b⟩ := mem_Icc.mp hm
    have mp : (0:ℝ) < m := by exact_mod_cast a
    let w := fun j => c/(m*pr f m j)
    have pp (j) (hj : j ∈ range m) : 0 < pr f m j :=
      lt_of_lt_of_le (by positivity) (pr_lower hf hb a hj)
    have hw (j) : 0 ≤ w j := div_nonneg hc.le (mul_nonneg mp.le (hf.pr_nonneg _ _))
    have hw1 (j) (hj : j ∈ range m) : w j ≤ 1 := by
      have := pp j hj
      rw [div_le_one (by positivity),mul_comm]
      exact (div_le_iff₀ mp).mp (pr_lower hf hb a hj)
    have s1 : ∑ j ∈ range m, w j * (n * pr f m j) = c*n := by
      rw [sum_congr rfl (g := fun _ => c*n/m) fun j hj => by
        have := pp j hj
        unfold w; field_simp]
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp
    have s2 (X : Fin n → ℝ) : ∑ j ∈ range m, w j * xi f m X j ^ 2 = c*n^2/m*chi f m X := by
      rw [chi_eq f m (by omega) X,mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := pp j hj
      unfold w; field_simp
    have t := h hF hB hw hw1 (by omega : 0 < n) a hx
    have t' := l hF hB hw hw1 (by omega : 0 < n) a hx
    simp only [s1,s2] at t t'
    refine (measureReal_mono (s₂ := {X : Fin n → ℝ | c*n + AIC.radius F (20*log n) n m ≤
        c*n^2/m*chi f m X} ∪ {X : Fin n → ℝ | c*n^2/m*chi f m X +
        AIC.radius F (20*log n) n m ≤ c*n}) ?_).trans
      ((measureReal_union_le _ _).trans ((add_le_add t t').trans ?_))
    · intro X hX
      have e : (m:ℝ)/(c*n^2) * AIC.radius F (20*log n) n m ≤ |chi f m X - m/n| := hX
      have e' := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ c*n^2/m)
      rw [← mul_assoc,show c*n^2/m*((m:ℝ)/(c*n^2)) = 1 by field_simp,one_mul] at e'
      rcases le_total 0 (chi f m X - m/n) with p|p
      · left
        rw [abs_of_nonneg p,mul_sub,show c*n^2/m*((m:ℝ)/n) = c*n by field_simp] at e'
        change _ ≤ _
        linarith
      · right
        rw [abs_of_nonpos p,mul_neg,mul_sub,show c*n^2/m*((m:ℝ)/n) = c*n by field_simp] at e'
        change _ ≤ _
        linarith
    · rw [exp_neg,show 20*log n = log ((n:ℝ)^20) by rw [log_pow]; norm_num,
        exp_log (by positivity),← add_mul,← div_eq_mul_inv]
      have b' : (m:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast b
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine (measureReal_mono (s₂ := ⋃ m ∈ Icc 1 (n^4), A m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum u).trans_eq ?_))
  · rintro X ⟨m,a,b,c⟩
    exact Set.mem_iUnion₂.mpr ⟨m,mem_Icc.mpr ⟨a,b⟩,c⟩
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow]
    field_simp

/-- The statistic is within the hindsight scale plus a vanishing share of its mean. -/
theorem chi_control (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ Strong f fun n X => ∀ m : ℕ, 0 < m → m ≤ n^4 →
      |chi f m X - m/n| ≤ C*(unitScale f f' n + tiltRate f f' n*(m/n)) := by
  obtain ⟨F,hF,hB⟩ := hf.bounded
  obtain ⟨K,hK,up⟩ := uniform_chi hf hc hb hF hB
  obtain ⟨H,hH,r⟩ := prices hf
  refine ⟨(2*(6*F+2)*H+8*F+32)/c,by positivity,K,by linarith,?_⟩
  filter_upwards [r,rate_small hf one_pos,unitScale_pos hf,eventually_ge_atTop 2]
    with n hr ha hg hn
  have := hf.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hx,h1,h2,h3,h4⟩ := hr
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (up n hn)
  intro X fail
  by_contra bad
  apply fail
  intro m hm hm'
  have e := AIC.radius_le (by omega : 0 < n) hm hF hH hx ha.1 (by positivity) h1 h2 h3
  rw [mul_div_cancel_right₀ _ hn'.ne'] at e
  have u : |chi f m X - m/n| ≤ (m:ℝ)/(c*n^2)*AIC.radius F (20*log n) n m :=
    le_of_not_ge fun h => bad ⟨m,hm,hm',h⟩
  refine u.trans ?_
  rw [div_mul_eq_mul_div _ c,le_div_iff₀ hc]
  refine le_trans (le_of_eq ?_) e
  field_simp

end OracleCount.RegularSecond.AIC.LogScore
