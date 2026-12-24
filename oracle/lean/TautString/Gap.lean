module

public import TautString.Crossing

/-! # No ties in the Gaussian model

`gap`: for each window, on all fine grids the two maxima differ by more than some η, and the
maximum over t > 0 exceeds the value at 0 by more than η, up to probability ε. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess PhiFinite

/-- A share of l cells, rounded down, is at least half of it. -/
theorem div_share {l M : ℕ} (hM : 0 < M) (h : M ≤ l) :
    0 < l/M ∧ ((l/M:ℕ):ℝ)/l ≤ 1/M ∧ √(l:ℝ) ≤ √(2*M)*√((l/M:ℕ):ℝ) := by
  have hl : 0 < l := hM.trans_le h
  have h1 : 0 < l/M := Nat.div_pos h hM
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  refine ⟨h1, ?_, ?_⟩
  · rw [div_le_div_iff₀ hl' hM', one_mul]; exact_mod_cast Nat.div_mul_le_self l M
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : l < M*(l/M+1) := Nat.lt_mul_div_succ l hM
    have h3 : l ≤ 2*M*(l/M) := by nlinarith
    exact_mod_cast h3

/-- **The two maxima are apart.** -/
theorem gap {K : ℕ} (hK : 0 < K) (u : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ᶠ l : ℕ in atTop,
      gaussLaw.real {g | BeatEq (-η) (hill (K*l) l u g) (K*l) ∧
        ¬ Beat η (hill (K*l) l u g) (K*l)} ≤ ε ∧
      gaussLaw.real {g | ∀ j ∈ Finset.Ioc (K*l) (2*(K*l)),
        hill (K*l) l u g j ≤ hill (K*l) l u g (K*l) + η} ≤ ε := by
  obtain ⟨C, hC, hlow⟩ := stay_low
  set c : ℝ := 2*K+2*|u|
  have hc : 0 ≤ c := by positivity
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (c^2)
  let D := D₀ + 2
  have hD : c^2 ≤ D := by push_cast [D]; linarith
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ 4*Real.exp (-A^2/2) ≤ ε/4 := by
    have h1 : Tendsto (fun A : ℝ => 4*Real.exp (-(A^2/2))) atTop (𝓝 (4*0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)).const_mul 4
    rw [mul_zero] at h1
    obtain ⟨A, h2, h3⟩ := ((h1.eventually_le_const (show 0 < ε/4 by positivity)).and
      (eventually_ge_atTop 0)).exists
    exact ⟨A, h3, by rw [neg_div]; exact h2⟩
  have hinv : Tendsto (fun l : ℕ => 1/√(l:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let Q : ℝ := C*√(2*D)
  have hQ : 0 < Q := by positivity
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 2 ≤ M ∧ Q*(2*A*(1/√M) + c*(1/M)) ≤ ε/8 := by
    have h1 : Tendsto (fun M : ℕ => Q*(2*A*(1/√M) + c*(1/M))) atTop
        (𝓝 (Q*(2*A*0 + c*0))) :=
      ((hinv.const_mul _).add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)).const_mul _
    rw [show Q*(2*A*0+c*0) = 0 by ring] at h1
    obtain ⟨M, h2, h3⟩ := ((h1.eventually_le_const (show 0 < ε/8 by positivity)).and
      (eventually_ge_atTop 2)).exists
    exact ⟨M, h3, h2⟩
  have hM : 0 < M := by omega
  let P : ℝ := √(2*M)
  have hP : 0 < P := by positivity
  let η : ℝ := min (ε/16/Q) (ε/16/P)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : Q*η ≤ ε/16 := by
    have := min_le_left (ε/16/Q) (ε/16/P)
    rwa [le_div_iff₀ hQ, mul_comm] at this
  have hη2 : P*η ≤ ε/16 := by
    have := min_le_right (ε/16/Q) (ε/16/P)
    rwa [le_div_iff₀ hP, mul_comm] at this
  refine ⟨η, hη, ?_⟩
  have h1 := hinv.const_mul Q
  have h2 := hinv.const_mul P
  rw [mul_zero] at h1 h2
  filter_upwards [h1.eventually_le_const (show 0 < ε/16 by positivity),
    h2.eventually_le_const (show 0 < ε/16 by positivity), eventually_ge_atTop D,
    eventually_ge_atTop M] with l hl1 hl2 hlD hlM
  have hl : 0 < l := by omega
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : 0 < √(l:ℝ) := Real.sqrt_pos.mpr hl'
  have hs2 : √(l:ℝ)*√l = l := Real.mul_self_sqrt hl'.le
  obtain ⟨hr0, hr1, hr2⟩ := div_share hM hlM
  obtain ⟨hJ0, hJ1, hJ2⟩ := div_share (by omega : 0 < D) hlD
  set r := l/M
  set J := l/D
  have hr' : (0:ℝ) < r := by exact_mod_cast hr0
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ0
  have hrs : 0 < √(r:ℝ) := Real.sqrt_pos.mpr hr'
  have hJs : 0 < √(J:ℝ) := Real.sqrt_pos.mpr hJ'
  have hrJ : r + J ≤ K*l := by
    have h3 : r ≤ l/2 := Nat.div_le_div_left hM1 (by norm_num)
    have h4 : J ≤ l/2 := Nat.div_le_div_left (by omega) (by norm_num)
    have h5 : l ≤ K*l := Nat.le_mul_of_pos_left l hK
    omega
  have hrM : √(r:ℝ)/√l ≤ 1/√M := by
    rw [← Real.sqrt_div' _ hl'.le, ← Real.sqrt_one, ← Real.sqrt_div' _ (Nat.cast_nonneg M)]
    exact Real.sqrt_le_sqrt hr1
  have hsplit := gap_split (u := u) hK hl hη.le (A := A*√r) hr0 hJ0 hrJ
  simp only at hsplit
  set m := K*l
  set y : ℝ := 2*(A*√r) + c*(r/√l) + η*√l
  have hy : 0 ≤ y := by positivity
  have hE1 : gaussLaw.real {g : ℕ → ℝ | ∃ d ≤ r, A*√r < |psum g (m+d) - psum g m|} ≤ ε/4 := by
    refine (walk_max_from (by positivity) m r).trans (le_of_eq_of_le ?_ hA)
    rw [mul_pow, Real.sq_sqrt hr'.le]
    congr 2; field_simp
  have hμ : |c/√l| * √J ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hs]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hJ'.le]
    have h3 : J*D ≤ l := Nat.div_mul_le_self l D
    calc c^2*(J:ℝ) ≤ D*J := by gcongr
      _ ≤ l := by rw [mul_comm]; exact_mod_cast h3
  have hE2 : gaussLaw.real {g : ℕ → ℝ | ∀ j ∈ Finset.Icc 1 J,
      psum g (m+r+j) - psum g (m+r) ≤ y + c/√l*j} ≤ ε/4 := by
    refine (hlow (m+r) J (c/√l) y hJ0 hμ hy).trans ?_
    have h3 : C*(1+y)/√J ≤ Q*((1+y)/√l) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hJs hs]
      calc C*(1+y)*√l ≤ C*(1+y)*(√(2*D)*√J) := by gcongr
        _ = _ := by ring
    refine h3.trans ?_
    have h4 : (1+y)/√l = 1/√l + 2*A*(√r/√l) + c*(r/l) + η := by
      have : (r:ℝ)/l = r/(√l*√l) := by rw [hs2]
      rw [this]; simp only [y]; field_simp; ring
    rw [h4]
    calc Q*(1/√l + 2*A*(√r/√l) + c*(r/l) + η) ≤ Q*(1/√l + 2*A*(1/√M) + c*(1/M) + η) := by gcongr
      _ = Q*(1/√l) + Q*(2*A*(1/√M) + c*(1/M)) + Q*η := by ring
      _ ≤ _ := by linarith
  have hE := (measureReal_union_le (μ := gaussLaw)
    {g : ℕ → ℝ | ∃ d ≤ r, A*√r < |psum g (m+d) - psum g m|} {g : ℕ → ℝ | ∀ j ∈ Finset.Icc 1 J,
      psum g (m+r+j) - psum g (m+r) ≤ y + c/√l*j}).trans (add_le_add hE1 hE2)
  have hT : (2*(η*√l)+2)/√r ≤ ε/4 := by
    have h3 : (2*(η*√l)+2)/√r ≤ P*((2*(η*√l)+2)/√l) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hrs hs]
      calc (2*(η*√l)+2)*√l ≤ (2*(η*√l)+2)*(√(2*M)*√r) := by gcongr
        _ = _ := by simp only [P]; ring
    refine h3.trans ?_
    have h4 : P*((2*(η*√l)+2)/√l) = 2*(P*η) + 2*(P*(1/√l)) := by field_simp
    rw [h4]; linarith
  exact ⟨by linarith [hsplit.1], by linarith [hsplit.2]⟩

end OracleCount.TautString
