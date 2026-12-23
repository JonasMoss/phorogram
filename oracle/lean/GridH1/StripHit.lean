module

public import GridH1.Clock

/-! # A walk of Q cells hits a strip near its start with probability at least p

The version of `avoid_strip` for the cells of any clock. The constant p depends on the two bounds of
the clock and on K. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem avoid_strip (c₁ c₂ K : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hK : 1 ≤ K) :
    ∃ p S₀ : ℝ, 0 < p ∧ p < 1 ∧ 1 ≤ S₀ ∧
    ∀ (τ : ℕ → ℝ) (n G Q : ℕ) (dir : Bool) (o y z : ℕ) (h : ℝ) (x : ℕ → ℝ), Clock τ n G c₁ c₂ →
      0 < Q → y+Q ≤ z → Inside G dir o z → 2 ≤ h → h ≤ K*(√((n:ℝ)/G)*√(Q:ℝ)) →
      √((n:ℝ)/G) ≤ h*√(Q:ℝ) → S₀ ≤ √((n:ℝ)/G)*√(Q:ℝ) →
      (∀ i ∈ Finset.Ioc (Q/2) Q, |x i - dirRate τ n dir o y (y+i)| ≤ K*(√((n:ℝ)/G)*√(Q:ℝ))) →
      (poissonSample uniformTime n).real {w | ∀ i ∈ Finset.Ioc (Q/2) Q,
        ¬ (x i < (countIn (dirCell τ dir o y (y+i)) w:ℝ) ∧
          (countIn (dirCell τ dir o y (y+i)) w:ℝ) < x i+h)} ≤ 1-p := by
  obtain ⟨C₀, hC₀, hatom⟩ := dirCell_atom
  obtain ⟨c₀, hc₀, hlow⟩ := poisson_atom_lower (2*K/√(c₁/2)) (by positivity)
  have hc₂0 : 0 < c₂ := by linarith
  have hsc : 0 < √c₁ := by positivity
  let C := C₀/√c₁
  let c := c₀/√c₂
  have hC0 : 0 < C := by unfold C; positivity
  have hc : 0 < c := by unfold c; positivity
  let D := 1+8*C
  have hD : 0 < D := by unfold D; linarith
  let p := min (1/2) (c/(4*D))
  have hp : 0 < p := lt_min (by norm_num) (by positivity)
  refine ⟨p, 1+2*K/c₁, hp, (min_le_left _ _).trans_lt (by norm_num),
    by have : 0 < 2*K/c₁ := by positivity
       linarith, ?_⟩
  intro τ n G Q dir o y z h x hτ hQ hyz hf hh2 hhK hU hbig hx
  have hn' : (0:ℝ) < n := by exact_mod_cast hτ.npos
  have hG' : (0:ℝ) < G := by exact_mod_cast hτ.gpos
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : s^2 = (n:ℝ)/G := sq_sqrt (by positivity)
  have hq0 : 0 < √(Q:ℝ) := by positivity
  have hqq : √(Q:ℝ)^2 = Q := sq_sqrt (by positivity)
  let P := poissonSample uniformTime n
  let I := Finset.Ioc (Q/2) Q
  let N (i : ℕ) (w : Batch) : ℕ := countIn (dirCell τ dir o y (y+i)) w
  let A (i : ℕ) : Set Batch := {w | x i < (N i w:ℝ) ∧ (N i w:ℝ) < x i+h}
  have hNm (i) : Measurable (N i) := measurable_countIn (dirCell_meas _ _ _ _ _)
  have hAm (i) : MeasurableSet (A i) :=
    hNm i (MeasurableSet.of_discrete (s := {k : ℕ | x i < (k:ℝ) ∧ (k:ℝ) < x i+h}))
  have hI {i} (hi : i ∈ I) : Q/2 < i ∧ i ≤ Q := Finset.mem_Ioc.mp hi
  have hS1 : 1 ≤ s*√(Q:ℝ) := by
    have : 0 < 2*K/c₁ := by positivity
    linarith
  have hS2 : 2*K ≤ c₁*(s*√(Q:ℝ)) := by
    rw [← div_le_iff₀' hc₁]; linarith
  have hlower (i) (hi : i ∈ I) : h/2*(c/(s*√(Q:ℝ))) ≤ P.real (A i) := by
    obtain ⟨hi1, hi2⟩ := hI hi
    obtain ⟨r, hr, hlaw⟩ := dirCell_law hτ (show y ≤ y+i by omega) (show y+i ≤ z by omega) hf
    obtain ⟨hb1, hb2⟩ := dirRate_bounds hτ (show y ≤ y+i by omega) (show y+i ≤ z by omega) hf
    rw [← hr, ← hss] at hb1 hb2
    push_cast at hb1 hb2
    rw [show (y:ℝ)+i-y = i by ring] at hb1 hb2
    have hi3 : (Q:ℝ)/2 ≤ i := by
      have : Q ≤ 2*i := by omega
      have : (Q:ℝ) ≤ 2*i := by exact_mod_cast this
      linarith
    have hi4 : (i:ℝ) ≤ Q := by exact_mod_cast hi2
    set S := s*√(Q:ℝ)
    have hSS : S^2 = s^2*Q := by unfold S; rw [mul_pow, hqq]
    have hrlo : c₁/2*S^2 ≤ r := by
      refine le_trans ?_ hb1
      rw [hSS]
      calc c₁/2*(s^2*Q) = c₁*(s^2*(Q/2)) := by ring
        _ ≤ _ := by gcongr
    have hrhi : (r:ℝ) ≤ c₂*S^2 := by rw [hSS]; exact hb2.trans (by gcongr)
    have hKS : K*S ≤ c₁/2*S^2 := by nlinarith
    have hr1 : 1 ≤ (r:ℝ) := by nlinarith
    have hrsq : √(c₁/2)*S ≤ √(r:ℝ) := by
      apply le_sqrt_of_sq_le; rw [mul_pow, sq_sqrt (by positivity)]; exact hrlo
    have hrsq' : √(r:ℝ) ≤ √c₂*S := by
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hc₂0.le]; exact hrhi
    have hxi := hx i hi
    rw [← hr] at hxi
    have hxi' := abs_le.mp hxi
    refine interval_lower (dirCell_meas _ _ _ _ _) (x := x i) (by linarith) hh2
      (by positivity) ?_
    intro k h1 h2
    rw [hlaw k]
    refine le_trans ?_ (hlow r hr1 k ?_)
    · unfold c
      rw [div_div]
      exact div_le_div_of_nonneg_left hc₀.le (sqrt_pos.mpr (by linarith)) hrsq'
    · have h3 : |(k:ℝ)-r| ≤ 2*K*S := abs_le.mpr ⟨by linarith, by linarith⟩
      refine h3.trans ?_
      have h5 : 0 < √(c₁/2) := by positivity
      calc 2*K*S = 2*K/√(c₁/2)*(√(c₁/2)*S) := by field_simp
        _ ≤ _ := by gcongr
  let ρ (i j : ℕ) : ℝ := (h+1)*(C/(s*√((j:ℝ)-i)))
  have hpair (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hij : i < j) :
      P.real (A i ∩ A j) ≤ P.real (A i)*ρ i j := by
    obtain ⟨hi1,hi2⟩ := hI hi
    obtain ⟨hj1,hj2⟩ := hI hj
    let M (w : Batch) : ℕ := countIn (dirCell τ dir o (y+i) (y+j)) w
    have hsplit (w) : N j w = N i w + M w := dirCell_split hτ.mono (by omega) (by omega) w
    let S := (Finset.range (⌈x i+h⌉₊+1)).filter fun k : ℕ => x i < (k:ℝ) ∧ (k:ℝ) < x i+h
    let E (k : ℕ) : Set Batch := {w | N i w = k}
    let F (k : ℕ) : Set Batch := {w | x j-k < (M w:ℝ) ∧ (M w:ℝ) < x j-k+h}
    have hE (k) : MeasurableSet[regionField (dirCell τ dir o y (y+i))] (E k) :=
      region_count (dirCell_meas _ _ _ _ _) (dirCell_meas _ _ _ _ _) Subset.rfl
        (measurableSet_singleton k)
    have hF (k) : MeasurableSet[regionField (dirCell τ dir o (y+i) (y+j))] (F k) :=
      region_count (dirCell_meas _ _ _ _ _) (dirCell_meas _ _ _ _ _) Subset.rfl
        (MeasurableSet.of_discrete (s := {m : ℕ | x j-k < (m:ℝ) ∧ (m:ℝ) < x j-k+h}))
    have hE' (k) : MeasurableSet (E k) := hNm i (measurableSet_singleton k)
    have hsub : A i ∩ A j ⊆ ⋃ k ∈ S, E k ∩ F k := by
      rintro w ⟨h1,h2⟩
      refine mem_iUnion₂.mpr ⟨N i w,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,h1⟩,rfl,?_⟩
      · have : (N i w:ℝ) ≤ ⌈x i+h⌉₊ := h1.2.le.trans (Nat.le_ceil _)
        have : N i w ≤ ⌈x i+h⌉₊ := by exact_mod_cast this
        omega
      · have h3 : x j < (N j w:ℝ) ∧ (N j w:ℝ) < x j+h := h2
        rw [hsplit w] at h3
        push_cast at h3
        exact ⟨by linarith [h3.1],by linarith [h3.2]⟩
    have hFp (k) : P.real (F k) ≤ ρ i j := by
      refine countInterval_upper (by linarith) fun m => ?_
      have := hatom hτ dir o (y+i) (y+j) z (by omega) (by omega) hf m
      push_cast at this
      rwa [show (y:ℝ)+j-(y+i) = j-i by ring, ← div_div] at this
    calc _ ≤ P.real (⋃ k ∈ S, E k ∩ F k) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ k ∈ S, P.real (E k ∩ F k) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ S, P.real (E k)*ρ i j := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [region_pair n (dirCell_meas _ _ _ _ _) (dirCell_meas _ _ _ _ _)
          (dirCell_disjoint hτ.mono le_rfl) (hE k) (hF k)]
        exact mul_le_mul_of_nonneg_left (hFp k) measureReal_nonneg
      _ = P.real (⋃ k ∈ S, E k)*ρ i j := by
        rw [← Finset.sum_mul,measureReal_biUnion_finset]
        · intro a _ b _ hab
          exact disjoint_left.mpr fun w hw hw' => hab (hw.symm.trans hw')
        · exact fun k _ => hE' k
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (measureReal_mono (iUnion₂_subset fun k hk w hw => ?_)
          (measure_ne_top _ _)) (measureReal_nonneg.trans (hFp 0))
        have h1 := (Finset.mem_filter.mp hk).2
        change x i < (N i w:ℝ) ∧ (N i w:ℝ) < x i+h
        rwa [show N i w = k from hw]
  let U := h*√(Q:ℝ)/s
  have hU1 : 1 ≤ U := by unfold U; rw [le_div_iff₀ hs0,one_mul]; exact hU
  have hρsum (i) : ∑ j ∈ I.filter (fun j => i < j), ρ i j ≤ 4*C*U := by
    have h1 := root_sum_after Q i
    have e : ∑ j ∈ I.filter (fun j => i < j), ρ i j =
        (h+1)*C/s*∑ j ∈ I.filter (fun j => i < j), 1/√((j:ℝ)-i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold ρ
      rw [← div_div,mul_one_div]
      ring
    rw [e]
    calc _ ≤ (h+1)*C/s*(2*√(Q:ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (2*h)*C/s*(2*√(Q:ℝ)) := by gcongr; linarith
      _ = _ := by unfold U; ring
  let a := ∑ i ∈ I, P.real (A i)
  have ha : c*U/4 ≤ a := by
    have hcard : (Q:ℝ)/2 ≤ I.card := by
      rw [Nat.card_Ioc]
      have : Q ≤ 2*(Q-Q/2) := by omega
      have : (Q:ℝ) ≤ 2*((Q-Q/2:ℕ):ℝ) := by exact_mod_cast this
      linarith
    calc c*U/4 = (Q:ℝ)/2*(h/2*(c/(s*√(Q:ℝ)))) := by
          unfold U
          rw [← hqq]
          field_simp
          norm_num
      _ ≤ I.card*(h/2*(c/(s*√(Q:ℝ)))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _ ∈ I, h/2*(c/(s*√(Q:ℝ))) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlower
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hsecond : ∑ i ∈ I, ∑ j ∈ I, P.real (A i ∩ A j) ≤ a*(1+8*C*U) := by
    have hle (i) (hi : i ∈ I) (j) (hj : j ∈ I) : P.real (A i ∩ A j) ≤
        (if i = j then P.real (A i) else 0) + (if i < j then P.real (A i)*ρ i j else 0) +
        (if j < i then P.real (A j)*ρ j i else 0) := by
      rcases lt_trichotomy i j with h1|h1|h1
      · rw [ite_eq_right h1.ne,ite_eq_left h1,ite_eq_right h1.not_gt,zero_add,add_zero]
        exact hpair i hi j hj h1
      · subst h1; simp
      · rw [ite_eq_right h1.ne',ite_eq_right h1.not_gt,ite_eq_left h1,zero_add,zero_add,inter_comm]
        exact hpair j hj i hi h1
    have hT : ∑ i ∈ I, ∑ j ∈ I, (if i < j then P.real (A i)*ρ i j else 0) ≤ a*(4*C*U) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hρsum i) measureReal_nonneg
    calc _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then P.real (A i) else 0) +
          (if i < j then P.real (A i)*ρ i j else 0) + (if j < i then P.real (A j)*ρ j i else 0)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hle i hi j hj
      _ = ∑ i ∈ I, ∑ j ∈ I, (if i = j then P.real (A i) else 0) +
          ∑ i ∈ I, ∑ j ∈ I, (if i < j then P.real (A i)*ρ i j else 0) +
          ∑ i ∈ I, ∑ j ∈ I, (if j < i then P.real (A j)*ρ j i else 0) := by
        simp_rw [Finset.sum_add_distrib]
      _ ≤ a + a*(4*C*U) + a*(4*C*U) := by
        refine add_le_add (add_le_add (le_of_eq ?_) hT) ?_
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_ite_eq]; simp [hi]
        · rw [Finset.sum_comm]; exact hT
      _ = _ := by ring
  have hnone := none_le (P := P) I A (fun i _ => hAm i) (1/(D*U))
  have hDU : 0 < D*U := by positivity
  have hstep : (1/(D*U))^2*∑ i ∈ I, ∑ j ∈ I, P.real (A i ∩ A j) ≤ 1/(D*U)*a := by
    have h1 : 1+8*C*U ≤ D*U := by unfold D; nlinarith
    calc _ ≤ (1/(D*U))^2*(a*(D*U)) := mul_le_mul_of_nonneg_left
          (hsecond.trans (mul_le_mul_of_nonneg_left h1 ha0)) (by positivity)
      _ = _ := by field_simp
  have hfin : c/(4*D) ≤ 1/(D*U)*a := by
    calc c/(4*D) = 1/(D*U)*(c*U/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hpm : p ≤ c/(4*D) := min_le_right _ _
  change P.real {w | ∀ i ∈ I, w ∉ A i} ≤ 1-p
  change _ ≤ 1-2*(1/(D*U))*a+_ at hnone
  linarith

end OracleCount.GridH1
