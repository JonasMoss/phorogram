import Greedy.NoiseBad

/-!
# A peak rarely has a jump next to it

`Jump s h v`: between the times s and s+h the path moves by more than v√h. For Brownian motion this
has probability 4 exp(-v²/2). `jump_flat` says that it is about as rare among the paths that stay
below a level, up to powers of the level. The three parts of the path before s, between s and s+h,
and after s+h are independent. `jump_below` allows a small drift, and `peak_jump` is the statement for a
two-sided peak. A path without jumps at the dyadic times is at most 5v√j at time j (`no_jumps`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace GrownNoise

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- The path moves by more than v√h between the times s and s+h. -/
def Jump (s h : ℕ) (v : ℝ) : Set (ℕ → ℝ) := {x | ∃ j ≤ h, v*√h < |x (s+j) - x s|}

theorem jump_measurable (s h : ℕ) (v : ℝ) : MeasurableSet (Jump s h v) := by
  have : Jump s h v = ⋃ j ∈ Finset.range (h+1), {x : ℕ → ℝ | v*√h < |x (s+j) - x s|} := by
    ext x; simp [Jump]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_const
    (show Measurable fun x : ℕ → ℝ => |x (s+j) - x s| by fun_prop)

theorem jump_early {N s h : ℕ} (hN : s+h ≤ N) (v : ℝ) : Early N (Jump s h v) :=
  fun x y hxy ⟨j, hj, hx⟩ => ⟨j, hj, by rwa [← hxy _ (by omega), ← hxy _ (by omega)]⟩

/-- The path up to k and the path after k are independent. -/
theorem past_future (h : IsPreBrownianReal X P) {k : ℕ} {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hk : Early k A) :
    P.real {ω | walk X ω ∈ A ∧ after X k ω ∈ B} =
      P.real {ω | walk X ω ∈ A} * P.real {ω | after X k ω ∈ B} := by
  have h1 := h.indepFun_shift k
  have h2 : IndepFun (after X k) (fun ω j => X (min j k : ℕ) ω) P :=
    h1.comp (φ := fun x : ℝ≥0 → ℝ => fun j : ℕ => x j)
      (ψ := fun x : Iic (k:ℝ≥0) → ℝ => fun j : ℕ => x ⟨(min j k : ℕ), by simp⟩)
      (by fun_prop) (by fun_prop) |>.congr
      (by filter_upwards with ω; funext j; simp [after]) (by filter_upwards with ω; rfl)
  have e : {ω | walk X ω ∈ A} = {ω | (fun j => X (min j k : ℕ) ω) ∈ A} := by
    ext ω
    exact ⟨hk _ _ fun j hj => by simp [walk, min_eq_left hj],
      hk _ _ fun j hj => by simp [walk, min_eq_left hj]⟩
  have e' : {ω | walk X ω ∈ A ∧ after X k ω ∈ B} =
      {ω | walk X ω ∈ A} ∩ {ω | after X k ω ∈ B} := rfl
  have := h2.symm.measure_inter_preimage_eq_mul A B hA hB
  rw [e', e, Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
  exact congrArg _ this

/-- The error terms, for a level ℓ. -/
def tiny (ℓ : ℝ) : ℝ := Real.exp (-(ℓ-1)^2/2)

theorem tiny_pos (ℓ : ℝ) : 0 < tiny ℓ := Real.exp_pos _

theorem exp_tiny {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : Real.exp (-ℓ^2/2) ≤ tiny ℓ :=
  Real.exp_le_exp.mpr (by nlinarith)

theorem tiny_le_one (ℓ : ℝ) : tiny ℓ ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ℓ-1)])

/-- **Jumps of a path below a level.** -/
theorem jump_flat (h : IsPreBrownianReal X P) {N s m : ℕ} (hm : 0 < m) (hsm : s ≤ m) (hN : 0 < N)
    (hs : s = 0 ∧ m = 1 ∨ s = m) {a v ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ) (hv : 0 ≤ v)
    (hmN : s+m ≤ N) :
    P.real {ω | walk X ω ∈ Below (2*N) a 0 ∩ Jump s m v} ≤
      80*ℓ^2*Real.exp (-v^2/2)/√N + 44*ℓ*N*tiny ℓ := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  set p := Real.exp (-v^2/2)
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hrN : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hrN1 : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr hN'
  have hrm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hrm1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hm'
  have hδ := tiny_pos ℓ
  have hδ1 := exp_tiny hℓ
  set δ := tiny ℓ
  have hrs : √((s+m : ℕ):ℝ) ≤ 2*√m := by
    rw [show 2*√(m:ℝ) = √(4*m) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    have : (s:ℝ) ≤ m := by exact_mod_cast hsm
    push_cast; linarith
  -- the past, the jump and the future
  set a' := a + ℓ*(2*√m)
  let A : Set (ℕ → ℝ) := Below s a 0 ∩ Jump s m v
  have mA : MeasurableSet A := (below_measurable _ _ _).inter (jump_measurable _ _ _)
  have eA : Early (s+m) A := fun x y hxy hx =>
    ⟨below_early s a 0 x y (fun j hj => hxy j (by omega)) hx.1, jump_early le_rfl v x y hxy hx.2⟩
  have hsub : {ω | walk X ω ∈ Below (2*N) a 0 ∩ Jump s m v} ⊆
      {ω | walk X ω ∈ A ∧ after X (s+m) ω ∈ Below N a' 0} ∪
      {ω | ∃ j ≤ s+m, ℓ*√((s+m : ℕ):ℝ) < |X j ω|} := by
    rintro ω ⟨h1, h2⟩
    by_cases h3 : ∃ j ≤ s+m, ℓ*√((s+m : ℕ):ℝ) < |X j ω|
    · exact .inr h3
    · refine .inl ⟨⟨fun j j1 j2 => h1 j j1 (by omega), h2⟩, fun j j1 j2 => ?_⟩
      push Not at h3
      have a1 := (abs_le.mp (h3 (s+m) le_rfl)).1
      have a2 := h1 (s+m+j) (by omega) (by omega)
      have a3 : ℓ*√((s+m : ℕ):ℝ) ≤ ℓ*(2*√m) := by gcongr
      simp only [walk, zero_mul, add_zero] at a2 ⊢
      simp only [after, a']
      linarith
  have q1 : P.real {ω | ∃ j ≤ s+m, ℓ*√((s+m : ℕ):ℝ) < |X j ω|} ≤ 4*δ :=
    (path_large h (by omega) (by linarith)).trans (by linarith)
  have q2 : P.real {ω | after X (s+m) ω ∈ Below N a' 0} ≤ 5*ℓ*√m/√N + 2*N*δ := by
    rw [(after_brownian h (s+m)).2]
    refine (below_flat (after_brownian h (s+m) (Q := univ)).1 hN (b := ℓ) (by positivity)
      (by linarith)).trans ?_
    refine add_le_add ?_ ?_
    · gcongr
      have : ℓ*1 ≤ ℓ*√m := by gcongr
      simp only [a']; linarith
    · calc (N:ℝ)*(2*Real.exp (-ℓ^2/2)) ≤ N*(2*δ) := by gcongr
        _ = _ := by ring
  have q3 : P.real {ω | walk X ω ∈ A} ≤ (3*ℓ/√m + 2*N*δ)*(4*p) := by
    have e : {ω | walk X ω ∈ A} = {ω | walk X ω ∈ Below s a 0 ∧
        after X s ω ∈ {x | ∃ j ≤ m, v*√m < |x j|}} := rfl
    have mU : MeasurableSet {x : ℕ → ℝ | ∃ j ≤ m, v*√m < |x j|} := by
      have : {x : ℕ → ℝ | ∃ j ≤ m, v*√m < |x j|} =
          ⋃ j ∈ Finset.range (m+1), {x : ℕ → ℝ | v*√m < |x j|} := by ext x; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_const
        (show Measurable fun x : ℕ → ℝ => |x j| by fun_prop)
    rw [e, past_future h (below_measurable _ _ _) mU (below_early s a 0)]
    refine mul_le_mul ?_ (after_large h s hm hv) measureReal_nonneg (by positivity)
    rcases hs with ⟨rfl, rfl⟩ | rfl
    · refine measureReal_le_one.trans ?_
      simp only [Nat.cast_one, Real.sqrt_one, div_one]
      have : 0 ≤ 2*(N:ℝ)*δ := by positivity
      linarith
    · refine (below_flat h hm (b := ℓ) ha (by linarith)).trans ?_
      have hsN : (s:ℝ) ≤ N := by exact_mod_cast (by omega : s ≤ N)
      refine add_le_add (by gcongr; linarith) ?_
      calc (s:ℝ)*(2*Real.exp (-ℓ^2/2)) ≤ N*(2*δ) := by gcongr
        _ = _ := by ring
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [past_future h mA (below_measurable _ _ _) eA]
  set P₂ := P.real {ω | after X (s+m) ω ∈ Below N a' 0}
  have P0 : 0 ≤ P₂ := measureReal_nonneg
  have P1 : P₂ ≤ 1 := measureReal_le_one
  have t1 : (3*ℓ/√m + 2*N*δ)*(4*p)*P₂ ≤ 60*ℓ^2*p/√N + (24*ℓ+8)*(N*δ) := by
    have b1 : 3*ℓ/√m ≤ 3*ℓ := div_le_self (by linarith) hrm1
    have b2 : 3*ℓ/√m*(4*p)*P₂ ≤ 3*ℓ/√m*(4*p)*(5*ℓ*√m/√N + 2*N*δ) := by gcongr
    have b3 : 3*ℓ/√m*(4*p)*(5*ℓ*√m/√N) = 60*ℓ^2*p/√N := by field_simp; norm_num
    have b4 : 3*ℓ/√m*(4*p)*(2*N*δ) ≤ 3*ℓ*(4*1)*(2*N*δ) := by gcongr
    have b5 : 2*N*δ*(4*p)*P₂ ≤ 2*N*δ*(4*1)*1 := by gcongr
    calc _ = 3*ℓ/√m*(4*p)*P₂ + 2*N*δ*(4*p)*P₂ := by ring
      _ ≤ _ := by linarith
  have t2 := mul_le_mul_of_nonneg_right q3 P0
  have t3 : δ ≤ N*δ := le_mul_of_one_le_left hδ.le hN'
  have t4 : N*δ ≤ ℓ*(N*δ) := le_mul_of_one_le_left (by positivity) hℓ
  have t5 : 60*ℓ^2*p/√N ≤ 80*ℓ^2*p/√N := by gcongr; norm_num
  linarith

/-- The same with a drift that is small at the scale √N. -/
theorem jump_below (h : IsPreBrownianReal X P) {N s m : ℕ} (hm : 0 < m) (hsm : s ≤ m) (hN : 0 < N)
    (hs : s = 0 ∧ m = 1 ∨ s = m) {a v ℓ θ : ℝ} (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ) (hv : 1 ≤ v)
    (hmN : s+m ≤ N) (hθ : 0 ≤ θ) (hθ1 : θ*√(2*N : ℕ)*ℓ ≤ 1) :
    P.real {ω | walk X ω ∈ Below (2*N) a θ ∩ Jump s m v} ≤
      3*(80*ℓ^2*Real.exp (-(v-1)^2/2)/√N) + 133*ℓ*N*tiny ℓ := by
  have hθ2 : θ*√(2*N : ℕ) ≤ 1 := (le_mul_of_one_le_right (by positivity) hℓ).trans hθ1
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h1 := block_shift h (show 0 < 2*N by omega)
    ((below_measurable (2*N) a 0).inter (jump_measurable s m (v-1))) hθ hθ2 hℓ
  have h2 := jump_flat h hm hsm hN hs ha hℓ haℓ (show 0 ≤ v-1 by linarith) hmN
  have hsub : {ω | walk X ω ∈ Below (2*N) a θ ∩ Jump s m v} ⊆
      {ω | (fun j => walk X ω j - θ*(min j (2*N) : ℕ)) ∈ Below (2*N) a 0 ∩ Jump s m (v-1)} := by
    rintro ω ⟨g1, j, hj, g2⟩
    refine ⟨fun j j1 j2 => ?_, j, hj, ?_⟩
    · have := g1 j j1 j2
      simp only [min_eq_left j2, zero_mul, add_zero]; linarith
    · simp only [min_eq_left (show s+j ≤ 2*N by omega), min_eq_left (show s ≤ 2*N by omega)]
      have e : θ*j ≤ √(m:ℝ) := by
        have b1 : (j:ℝ) ≤ m := by exact_mod_cast hj
        have b2 : √(m:ℝ) ≤ √(2*N : ℕ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ 2*N))
        have b3 : √(m:ℝ)*√m = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc θ*j ≤ θ*(√m*√m) := by rw [b3]; gcongr
          _ = θ*√m*√m := by ring
          _ ≤ θ*√(2*N : ℕ)*√m := by gcongr
          _ ≤ 1*√m := by gcongr
          _ = _ := one_mul _
      have e2 := abs_sub_abs_le_abs_sub (walk X ω (s+j) - walk X ω s) (θ*j)
      rw [abs_of_nonneg (show 0 ≤ θ*(j:ℝ) by positivity)] at e2
      rw [show walk X ω (s+j) - θ*((s+j : ℕ):ℝ) - (walk X ω s - θ*(s:ℝ)) =
        walk X ω (s+j) - walk X ω s - θ*j by push_cast; ring]
      linarith
  have hp := h.isGaussianProcess.isProbabilityMeasure
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (h1.trans ?_)
  have e1 : Real.exp (θ*√(2*N : ℕ)*ℓ) ≤ 3 :=
    (Real.exp_le_exp.mpr hθ1).trans (Real.exp_one_lt_three.le)
  have hδ := tiny_pos ℓ
  have t3 : tiny ℓ ≤ N*tiny ℓ := le_mul_of_one_le_left hδ.le hN'
  have t4 : N*tiny ℓ ≤ ℓ*(N*tiny ℓ) := le_mul_of_one_le_left (by positivity) hℓ
  have t5 := mul_le_mul e1 h2 measureReal_nonneg (by norm_num)
  have t6 : Real.exp (-(ℓ-1)^2/2) = tiny ℓ := rfl
  rw [t6]
  linarith

/-- Staying below the line, without a jump. -/
theorem below_line (h : IsPreBrownianReal X P) {N : ℕ} (hN : 0 < N) {a ℓ θ : ℝ} (ha : 0 ≤ a)
    (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ) (hθ : 0 ≤ θ) (hθ1 : θ*√(2*N : ℕ)*ℓ ≤ 1) :
    P.real {ω | walk X ω ∈ Below (2*N) a θ} ≤ 9*ℓ/√N + 13*N*tiny ℓ := by
  have hθ2 : θ*√(2*N : ℕ) ≤ 1 := (le_mul_of_one_le_right (by positivity) hℓ).trans hθ1
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h1 := block_shift h (show 0 < 2*N by omega) (below_measurable (2*N) a 0) hθ hθ2 hℓ
  have h2 := below_flat h (show 0 < 2*N by omega) ha (show 0 < ℓ by linarith)
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hδ := tiny_pos ℓ
  have hrN : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h3 : (a+2*ℓ)/√(2*N : ℕ) ≤ 3*ℓ/√N := by
    have : √(N:ℝ) ≤ √(2*N : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    gcongr; linarith
  have h4 : ((2*N : ℕ):ℝ)*(2*Real.exp (-ℓ^2/2)) ≤ 4*N*tiny ℓ := by
    calc _ ≤ ((2*N : ℕ):ℝ)*(2*tiny ℓ) := by gcongr; exact exp_tiny hℓ
      _ = _ := by push_cast; ring
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (h1.trans ?_)
  · intro j j1 j2
    have := hω j j1 j2
    simp only [min_eq_left j2, zero_mul, add_zero]; linarith
  have e1 : Real.exp (θ*√(2*N : ℕ)*ℓ) ≤ 3 :=
    (Real.exp_le_exp.mpr hθ1).trans (Real.exp_one_lt_three.le)
  have t3 : tiny ℓ ≤ N*tiny ℓ := le_mul_of_one_le_left hδ.le hN'
  have t5 := mul_le_mul e1 (h2.trans (add_le_add h3 h4)) measureReal_nonneg (by norm_num)
  have t6 : Real.exp (-(ℓ-1)^2/2) = tiny ℓ := rfl
  rw [t6]
  calc _ ≤ 3*(3*ℓ/√N + 4*N*tiny ℓ) + tiny ℓ := by linarith
    _ = 9*ℓ/√N + 12*(N*tiny ℓ) + tiny ℓ := by ring
    _ ≤ _ := by linarith

/-! ### All scales, both sides -/

/-- A jump at one of the times 0, 1, 2, 4, ..., 2^(J-1). -/
def Jumps (J : ℕ) (v : ℝ) : Set (ℕ → ℝ) := Jump 0 1 v ∪ ⋃ i ∈ Finset.range J, Jump (2^i) (2^i) v

theorem jumps_measurable (J : ℕ) (v : ℝ) : MeasurableSet (Jumps J v) :=
  (jump_measurable _ _ _).union (Finset.measurableSet_biUnion _ fun _ _ => jump_measurable _ _ _)

theorem two_pow_le {i J : ℕ} (hi : i < J) : 2^i+2^i ≤ 2^J := by
  rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hi

theorem jumps_early (J : ℕ) (v : ℝ) : Early (2^J) (Jumps J v) := by
  rintro x y hxy (hx | hx)
  · exact .inl (jump_early (by simpa using Nat.one_le_two_pow) v x y hxy hx)
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    exact .inr (mem_iUnion₂.mpr ⟨i, hi, jump_early (two_pow_le (Finset.mem_range.mp hi)) v x y hxy hx⟩)

/-- **A path without jumps stays small on all scales.** -/
theorem no_jumps {J : ℕ} {v : ℝ} {x : ℕ → ℝ} (hv : 0 ≤ v) (h0 : x 0 = 0) (h : x ∉ Jumps J v) {j : ℕ}
    (j1 : 1 ≤ j) (j2 : j ≤ 2^J) : |x j| ≤ 4*v*√j := by
  simp only [Jumps, mem_union, not_or, mem_iUnion, not_exists, Finset.mem_range, Jump,
    mem_ofPred_eq, not_and, not_lt] at h
  obtain ⟨h1, h2⟩ := h
  have key (i : ℕ) (hi : i ≤ J) : |x (2^i)| ≤ 3*v*√((2^i : ℕ):ℝ) := by
    induction i with
    | zero =>
      have := h1 1 le_rfl
      simp [h0] at this ⊢; linarith
    | succ i ih =>
      have a1 := ih (by omega)
      have a2 := h2 i (by omega) (2^i) le_rfl
      have e : √((2^(i+1) : ℕ):ℝ) = √2*√((2^i : ℕ):ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
      have a3 : (4/3:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have a4 := abs_sub_abs_le_abs_sub (x (2^i+2^i)) (x (2^i))
      rw [← two_mul, ← pow_succ'] at a2 a4
      have a5 : 4/3*(3*v*√((2^i : ℕ):ℝ)) ≤ √2*(3*v*√((2^i : ℕ):ℝ)) := by gcongr
      rw [e]; linarith
  rcases Nat.eq_or_lt_of_le j2 with rfl | hlt
  · refine (key J le_rfl).trans ?_
    gcongr; norm_num
  · obtain ⟨i, hi⟩ : ∃ i, i = Nat.log 2 j := ⟨_, rfl⟩
    have b1 : 2^i ≤ j := hi ▸ Nat.pow_log_le_self 2 (by omega)
    have b2 : j < 2^(i+1) := hi ▸ Nat.lt_pow_succ_log_self (by norm_num) j
    have b3 : i < J := by
      by_contra hn
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hn)
      omega
    clear hi
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le b1
    have a1 := key i b3.le
    have a2 := h2 i b3 u (by rw [pow_succ] at b2; omega)
    have a4 := abs_sub_abs_le_abs_sub (x (2^i+u)) (x (2^i))
    have a6 : √((2^i : ℕ):ℝ) ≤ √((2^i+u : ℕ):ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast b1)
    calc _ ≤ 4*v*√((2^i : ℕ):ℝ) := by linarith
      _ ≤ _ := by gcongr

/-- Both sides stay below the line, and one side has a jump. -/
def PeakJump (J : ℕ) (a θ v : ℝ) (l r : ℕ → ℝ) : Prop :=
  l ∈ Below (2*2^J) a θ ∧ r ∈ Below (2*2^J) a θ ∧ (l ∈ Jumps J v ∨ r ∈ Jumps J v)

/-- **A peak with a jump next to it is rare.** -/
theorem peak_jump (h : IsPreBrownianReal X P) {J k : ℕ} (hk : 2*2^J ≤ k) {a v ℓ θ : ℝ} (ha : 0 ≤ a)
    (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ) (hv : 1 ≤ v) (hθ : 0 ≤ θ) (hθ1 : θ*√(2*2^J : ℕ)*ℓ ≤ 1) :
    P.real {ω | PeakJump J a θ v (before X k ω) (after X k ω)} ≤
      5000*(J+1)*ℓ^3*Real.exp (-(v-1)^2/2)/2^J + 7000*(J+1)*ℓ^2*2^J*tiny ℓ := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  set N := 2^J with hNdef
  have hN : 0 < N := by positivity
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hδ := tiny_pos ℓ
  set δ := tiny ℓ
  set p := Real.exp (-(v-1)^2/2)
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (v-1)])
  have hrN : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hrN1 : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr hN'
  set s₀ := 9*ℓ/√N + 13*N*δ
  set s₁ := (J+1)*(240*ℓ^2*p/√N + 133*ℓ*N*δ)
  let B := Below (2*N) a θ
  let Q := B ∩ Jumps J v
  have mB : MeasurableSet B := below_measurable _ _ _
  have mQ : MeasurableSet Q := mB.inter (jumps_measurable J v)
  have eB : Early (2*N) B := below_early _ _ _
  have eQ : Early (2*N) Q := fun x y hxy hx =>
    ⟨eB x y hxy hx.1, jumps_early J v x y (fun j hj => hxy j (by omega)) hx.2⟩
  have g0 {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P) : P.real {ω | walk Y ω ∈ B} ≤ s₀ :=
    below_line hY hN ha hℓ haℓ hθ hθ1
  have g1 {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P) : P.real {ω | walk Y ω ∈ Q} ≤ s₁ := by
    have one {s m : ℕ} (hm : 0 < m) (hsm : s ≤ m) (hs : s = 0 ∧ m = 1 ∨ s = m) (hmN : s+m ≤ N) :
        P.real {ω | walk Y ω ∈ B ∩ Jump s m v} ≤ 240*ℓ^2*p/√N + 133*ℓ*N*δ :=
      (jump_below hY hm hsm hN hs ha hℓ haℓ hv hmN hθ hθ1).trans (le_of_eq (by ring))
    have e : {ω | walk Y ω ∈ Q} ⊆ {ω | walk Y ω ∈ B ∩ Jump 0 1 v} ∪
        ⋃ i ∈ Finset.range J, {ω | walk Y ω ∈ B ∩ Jump (2^i) (2^i) v} := by
      rintro ω ⟨h1, h2 | h2⟩
      · exact .inl ⟨h1, h2⟩
      · obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp h2
        exact .inr (mem_iUnion₂.mpr ⟨i, hi, h1, h2⟩)
    refine (measureReal_mono e (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add (one one_pos zero_le_one (.inl ⟨rfl, rfl⟩) (by omega))
        ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi =>
          one (by positivity) le_rfl (.inr rfl) (two_pow_le (Finset.mem_range.mp hi))))).trans ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [s₁]; linarith
  have ind {A C : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hC : MeasurableSet C) :
      P.real {ω | before X k ω ∈ A ∧ after X k ω ∈ C} =
        P.real {ω | before X k ω ∈ A} * P.real {ω | after X k ω ∈ C} := by
    have := (sides_indep h k).symm.measure_inter_preimage_eq_mul A C hA hC
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
    exact congrArg _ this
  have L (A : Set (ℕ → ℝ)) (hA : Early (2*N) A) {t : ℝ}
      (ht : ∀ Y : ℝ≥0 → Ω → ℝ, IsPreBrownianReal Y P → P.real {ω | walk Y ω ∈ A} ≤ t) :
      P.real {ω | before X k ω ∈ A} ≤ t ∧ P.real {ω | after X k ω ∈ A} ≤ t := by
    constructor
    · obtain ⟨Y, hY, e⟩ := before_brownian h hk hA
      rw [e]; exact ht Y hY
    · rw [(after_brownian h k).2]; exact ht _ (after_brownian h k (Q := univ)).1
  obtain ⟨b0, a0⟩ := L B eB fun Y hY => g0 hY
  obtain ⟨b1, a1⟩ := L Q eQ fun Y hY => g1 hY
  have hsub : {ω | PeakJump J a θ v (before X k ω) (after X k ω)} ⊆
      {ω | before X k ω ∈ Q ∧ after X k ω ∈ B} ∪ {ω | before X k ω ∈ B ∧ after X k ω ∈ Q} := by
    rintro ω ⟨h1, h2, h3 | h3⟩
    · exact .inl ⟨⟨h1, h3⟩, h2⟩
    · exact .inr ⟨h1, h2, h3⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [ind mQ mB, ind mB mQ]
  have key {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ s₁) (y0 : 0 ≤ y) (y1 : y ≤ s₀) (y2 : y ≤ 1) :
      x*y ≤ (J+1)*(2160*ℓ^3*p/N + 3253*ℓ^2*(N*δ)) := by
    have c1 : 240*ℓ^2*p/√N*y ≤ 240*ℓ^2*p/√N*(9*ℓ/√N) + 240*ℓ^2*(13*N*δ) := by
      calc _ ≤ 240*ℓ^2*p/√N*s₀ := by gcongr
        _ = 240*ℓ^2*p/√N*(9*ℓ/√N) + 240*ℓ^2*p/√N*(13*N*δ) := by simp only [s₀]; ring
        _ ≤ 240*ℓ^2*p/√N*(9*ℓ/√N) + 240*ℓ^2*1/1*(13*N*δ) := by gcongr
        _ = _ := by ring
    have c2 : 240*ℓ^2*p/√N*(9*ℓ/√N) = 2160*ℓ^3*p/N := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; ring
    have c3 : 133*ℓ*N*δ*y ≤ 133*ℓ^2*(N*δ) := by
      calc _ ≤ 133*ℓ*N*δ*1 := by gcongr
        _ = 133*(N*δ)*ℓ := by ring
        _ ≤ 133*(N*δ)*ℓ^2 := by gcongr; exact le_self_pow₀ hℓ two_ne_zero
        _ = _ := by ring
    calc x*y ≤ s₁*y := by gcongr
      _ = (J+1)*(240*ℓ^2*p/√N*y + 133*ℓ*N*δ*y) := by simp only [s₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k1 := key measureReal_nonneg b1 measureReal_nonneg a0 measureReal_le_one
  have k2 := key measureReal_nonneg a1 measureReal_nonneg b0 measureReal_le_one
  have e : (N:ℝ) = 2^J := by rw [hNdef]; push_cast; rfl
  rw [e] at k1 k2
  have d1 : 0 ≤ (J+1)*(ℓ^3*p/2^J) := by positivity
  have d2 : 0 ≤ (J+1)*(ℓ^2*(2^J*δ)) := by positivity
  have e1 : (J+1)*(2160*ℓ^3*p/2^J + 3253*ℓ^2*(2^J*δ)) =
      2160*((J+1)*(ℓ^3*p/2^J)) + 3253*((J+1)*(ℓ^2*(2^J*δ))) := by ring
  have e2 : 5000*(J+1)*ℓ^3*p/2^J + 7000*(J+1)*ℓ^2*2^J*δ =
      5000*((J+1)*(ℓ^3*p/2^J)) + 7000*((J+1)*(ℓ^2*(2^J*δ))) := by ring
  rw [e2]; rw [e1] at k1 k2
  linarith

end GrownNoise
