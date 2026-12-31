import Greedy.NoiseBad

/-!
# A peak rarely has a jump next to it

`Jump s h v`: between the times s and s+h the path moves by more than v√h. For Brownian motion this
has probability 4 exp(-v²/2). `jump_flat` says that it is about as rare among the paths that stay
below a level, up to powers of the level. The three parts of the path before s, between s and s+h,
and after s+h are independent. `jump_below` allows a small drift, and `peak_jump` is the statement for a
two-sided peak. Lengths are counted in units of u steps. A path without jumps at the times 0, u, 2u, 4u, ...
is at most 4v√(max j u) at time j (`no_jumps`).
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

/-- **Jumps of a path below a level.** The level is ℓ√u, and N is much larger than u. -/
theorem jump_flat (h : IsPreBrownianReal X P) {N u s m : ℕ} (hu : 0 < u) (hum : u ≤ m) (hsm : s ≤ m)
    (hs : s = 0 ∧ m = u ∨ s = m) {a v ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ*√u) (hv : 0 ≤ v)
    (hmN : s+m ≤ N) (hNu : N*Real.exp (-(ℓ*√u)^2/2) ≤ tiny ℓ) :
    P.real {ω | walk X ω ∈ Below (2*N) a 0 ∩ Jump s m v} ≤
      60*ℓ^2*Real.exp (-v^2/2)*√u/√N + 36*ℓ*tiny ℓ := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hm : 0 < m := by omega
  have hN : 0 < N := by omega
  set p := Real.exp (-v^2/2)
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hrN : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hrm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hru : 0 < √(u:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hrum : √(u:ℝ) ≤ √(m:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hum)
  have hδ := tiny_pos ℓ
  have hδ1 := exp_tiny hℓ
  set δ := tiny ℓ
  have hrs : √((s+m : ℕ):ℝ) ≤ 2*√m := by
    rw [show 2*√(m:ℝ) = √(4*m) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    have : (s:ℝ) ≤ m := by exact_mod_cast hsm
    push_cast; linarith
  have hE (k : ℕ) (hk : k ≤ N) : (k:ℝ)*(2*Real.exp (-(ℓ*√u)^2/2)) ≤ 2*δ := by
    have : (k:ℝ) ≤ N := by exact_mod_cast hk
    calc _ ≤ (N:ℝ)*(2*Real.exp (-(ℓ*√u)^2/2)) := by gcongr
      _ = 2*(N*Real.exp (-(ℓ*√u)^2/2)) := by ring
      _ ≤ _ := by linarith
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
  have q2 : P.real {ω | after X (s+m) ω ∈ Below N a' 0} ≤ 5*ℓ*√m/√N + 2*δ := by
    rw [(after_brownian h (s+m)).2]
    refine (below_flat (after_brownian h (s+m) (Q := univ)).1 hN (b := ℓ*√u) (by positivity)
      (by positivity)).trans ?_
    refine add_le_add ?_ (hE N le_rfl)
    gcongr
    have : ℓ*√u ≤ ℓ*√m := by gcongr
    simp only [a']; linarith
  have q3 : P.real {ω | walk X ω ∈ A} ≤ (3*ℓ*√u/√m + 2*δ)*(4*p) := by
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
      rw [mul_div_assoc, div_self hrm.ne']
      linarith
    · refine (below_flat h hm (b := ℓ*√u) ha (by positivity)).trans ?_
      exact add_le_add (by gcongr; linarith) (hE s (by omega))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [past_future h mA (below_measurable _ _ _) eA]
  set P₂ := P.real {ω | after X (s+m) ω ∈ Below N a' 0}
  have P0 : 0 ≤ P₂ := measureReal_nonneg
  have P1 : P₂ ≤ 1 := measureReal_le_one
  have t1 : (3*ℓ*√u/√m + 2*δ)*(4*p)*P₂ ≤ 60*ℓ^2*p*√u/√N + 32*ℓ*δ := by
    have b1 : 3*ℓ*√u/√m ≤ 3*ℓ := by rw [div_le_iff₀ hrm]; gcongr
    have b2 : 3*ℓ*√u/√m*(4*p)*P₂ ≤ 3*ℓ*√u/√m*(4*p)*(5*ℓ*√m/√N + 2*δ) := by gcongr
    have b3 : 3*ℓ*√u/√m*(4*p)*(5*ℓ*√m/√N) = 60*ℓ^2*p*√u/√N := by field_simp; norm_num
    have b4 : 3*ℓ*√u/√m*(4*p)*(2*δ) ≤ 3*ℓ*(4*1)*(2*δ) := by gcongr
    have b5 : 2*δ*(4*p)*P₂ ≤ 2*δ*(4*1)*1 := by gcongr
    have b6 : δ ≤ ℓ*δ := le_mul_of_one_le_left hδ.le hℓ
    calc _ = 3*ℓ*√u/√m*(4*p)*P₂ + 2*δ*(4*p)*P₂ := by ring
      _ ≤ _ := by linarith
  have t2 := mul_le_mul_of_nonneg_right q3 P0
  have t4 : δ ≤ ℓ*δ := le_mul_of_one_le_left hδ.le hℓ
  linarith

/-- The same with a drift that is small at the scale √N. -/
theorem jump_below (h : IsPreBrownianReal X P) {N u s m : ℕ} (hu : 0 < u) (hum : u ≤ m)
    (hsm : s ≤ m) (hs : s = 0 ∧ m = u ∨ s = m) {a v ℓ θ : ℝ} (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ)
    (haℓ : a ≤ ℓ*√u) (hv : 1 ≤ v) (hmN : s+m ≤ N) (hθ : 0 ≤ θ) (hθ1 : θ*√(2*N : ℕ)*ℓ ≤ 1)
    (hNu : N*Real.exp (-(ℓ*√u)^2/2) ≤ tiny ℓ) :
    P.real {ω | walk X ω ∈ Below (2*N) a θ ∩ Jump s m v} ≤
      180*ℓ^2*Real.exp (-(v-1)^2/2)*√u/√N + 109*ℓ*tiny ℓ := by
  have hθ2 : θ*√(2*N : ℕ) ≤ 1 := (le_mul_of_one_le_right (by positivity) hℓ).trans hθ1
  have h1 := block_shift h (show 0 < 2*N by omega)
    ((below_measurable (2*N) a 0).inter (jump_measurable s m (v-1))) hθ hθ2 hℓ
  have h2 := jump_flat h hu hum hsm hs ha hℓ haℓ (show 0 ≤ v-1 by linarith) hmN hNu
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
  have t4 : tiny ℓ ≤ ℓ*tiny ℓ := le_mul_of_one_le_left hδ.le hℓ
  have t5 := mul_le_mul e1 h2 measureReal_nonneg (by norm_num)
  have t6 : Real.exp (-(ℓ-1)^2/2) = tiny ℓ := rfl
  rw [t6]
  refine (add_le_add_left t5 _).trans ?_
  have t7 : 3*(60*ℓ^2*Real.exp (-(v-1)^2/2)*√u/√N) = 180*ℓ^2*Real.exp (-(v-1)^2/2)*√u/√N := by ring
  linarith

/-- Staying below the line, without a jump. -/
theorem below_line (h : IsPreBrownianReal X P) {N u : ℕ} (hN : 0 < N) (hu : 0 < u) {a ℓ θ : ℝ}
    (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ*√u) (hθ : 0 ≤ θ) (hθ1 : θ*√(2*N : ℕ)*ℓ ≤ 1)
    (hNu : ((2*N : ℕ):ℝ)*Real.exp (-(ℓ*√u)^2/2) ≤ tiny ℓ) :
    P.real {ω | walk X ω ∈ Below (2*N) a θ} ≤ 9*ℓ*√u/√N + 7*tiny ℓ := by
  have hθ2 : θ*√(2*N : ℕ) ≤ 1 := (le_mul_of_one_le_right (by positivity) hℓ).trans hθ1
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu' : (0:ℝ) < √(u:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hu)
  have h1 := block_shift h (show 0 < 2*N by omega) (below_measurable (2*N) a 0) hθ hθ2 hℓ
  have h2 := below_flat h (show 0 < 2*N by omega) ha (show 0 < ℓ*√u by positivity)
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hδ := tiny_pos ℓ
  have hrN : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h3 : (a+2*(ℓ*√u))/√(2*N : ℕ) ≤ 3*ℓ*√u/√N := by
    have : √(N:ℝ) ≤ √(2*N : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    gcongr; linarith
  have h4 : ((2*N : ℕ):ℝ)*(2*Real.exp (-(ℓ*√u)^2/2)) ≤ 2*tiny ℓ := by linarith
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (h1.trans ?_)
  · intro j j1 j2
    have := hω j j1 j2
    simp only [min_eq_left j2, zero_mul, add_zero]; linarith
  have e1 : Real.exp (θ*√(2*N : ℕ)*ℓ) ≤ 3 :=
    (Real.exp_le_exp.mpr hθ1).trans (Real.exp_one_lt_three.le)
  have t5 := mul_le_mul e1 (h2.trans (add_le_add h3 h4)) measureReal_nonneg (by norm_num)
  have t6 : Real.exp (-(ℓ-1)^2/2) = tiny ℓ := rfl
  rw [t6]
  calc _ ≤ 3*(3*ℓ*√u/√N + 2*tiny ℓ) + tiny ℓ := by linarith
    _ = _ := by ring

/-! ### All scales, both sides -/

/-- A jump at one of the times 0, u, 2u, 4u, ..., 2^(J-1) u. -/
def Jumps (u J : ℕ) (v : ℝ) : Set (ℕ → ℝ) :=
  Jump 0 u v ∪ ⋃ i ∈ Finset.range J, Jump (2^i*u) (2^i*u) v

theorem jumps_measurable (u J : ℕ) (v : ℝ) : MeasurableSet (Jumps u J v) :=
  (jump_measurable _ _ _).union (Finset.measurableSet_biUnion _ fun _ _ => jump_measurable _ _ _)

theorem two_pow_le {i J : ℕ} (hi : i < J) (u : ℕ) : 2^i*u+2^i*u ≤ 2^J*u := by
  have : 2^i*u+2^i*u = 2^(i+1)*u := by ring
  rw [this]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi)

theorem jumps_early (u J : ℕ) (v : ℝ) : Early (2^J*u) (Jumps u J v) := by
  rintro x y hxy (hx | hx)
  · refine .inl (jump_early ?_ v x y hxy hx)
    rw [zero_add]; exact Nat.le_mul_of_pos_left _ (by positivity)
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    exact .inr (mem_iUnion₂.mpr
      ⟨i, hi, jump_early (two_pow_le (Finset.mem_range.mp hi) u) v x y hxy hx⟩)

/-- **A path without jumps stays small on all scales.** -/
theorem no_jumps {u J : ℕ} (hu : 0 < u) {v : ℝ} {x : ℕ → ℝ} (hv : 0 ≤ v) (h0 : x 0 = 0)
    (h : x ∉ Jumps u J v) {j : ℕ} (j2 : j ≤ 2^J*u) : |x j| ≤ 4*v*√(max j u : ℕ) := by
  simp only [Jumps, mem_union, not_or, mem_iUnion, not_exists, Finset.mem_range, Jump,
    mem_ofPred_eq, not_and, not_lt] at h
  obtain ⟨h1, h2⟩ := h
  simp only [zero_add, h0, sub_zero] at h1
  have key (i : ℕ) (hi : i ≤ J) : |x (2^i*u)| ≤ 3*v*√((2^i*u : ℕ):ℝ) := by
    induction i with
    | zero =>
      have := h1 u le_rfl
      have h3 : 0 ≤ v*√(u:ℝ) := by positivity
      rw [pow_zero, one_mul]; linarith
    | succ i ih =>
      have a1 := ih (by omega)
      have a2 := h2 i (by omega) (2^i*u) le_rfl
      have e : √((2^(i+1)*u : ℕ):ℝ) = √2*√((2^i*u : ℕ):ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
      have a3 : (4/3:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have a4 := abs_sub_abs_le_abs_sub (x (2^i*u+2^i*u)) (x (2^i*u))
      have e2 : 2^i*u+2^i*u = 2^(i+1)*u := by ring
      rw [e2] at a2 a4
      have a5 : 4/3*(3*v*√((2^i*u : ℕ):ℝ)) ≤ √2*(3*v*√((2^i*u : ℕ):ℝ)) := by gcongr
      rw [e]; linarith
  rcases le_or_gt j u with hju | hju
  · refine (h1 j hju).trans ?_
    rw [max_eq_right hju]
    have h3 : 0 ≤ v*√(u:ℝ) := by positivity
    linarith
  rw [max_eq_left hju.le]
  rcases Nat.eq_or_lt_of_le j2 with rfl | hlt
  · refine (key J le_rfl).trans ?_
    gcongr; norm_num
  · obtain ⟨i, hi⟩ : ∃ i, i = Nat.log 2 (j/u) := ⟨_, rfl⟩
    have hju1 : 1 ≤ j/u := (Nat.one_le_div_iff hu).mpr hju.le
    have b1 : 2^i*u ≤ j := (Nat.le_div_iff_mul_le hu).mp (hi ▸ Nat.pow_log_le_self 2 (by omega))
    have b2 : j < 2^(i+1)*u :=
      (Nat.div_lt_iff_lt_mul hu).mp (hi ▸ Nat.lt_pow_succ_log_self (by norm_num) (j/u))
    have b3 : i < J := by
      by_contra hn
      have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hn))
      omega
    clear hi
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le b1
    have a1 := key i b3.le
    have b4 : 2^(i+1)*u = 2^i*u+2^i*u := by ring
    have a2 := h2 i b3 t (by omega)
    have a4 := abs_sub_abs_le_abs_sub (x (2^i*u+t)) (x (2^i*u))
    have a6 : √((2^i*u : ℕ):ℝ) ≤ √((2^i*u+t : ℕ):ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast b1)
    calc _ ≤ 4*v*√((2^i*u : ℕ):ℝ) := by linarith
      _ ≤ _ := by gcongr

/-- Both sides stay below the line up to the time 4·2^J u, and one side has a jump. -/
def PeakJump (u J J' : ℕ) (a θ v : ℝ) (l r : ℕ → ℝ) : Prop :=
  l ∈ Below (4*(2^J*u)) a θ ∧ r ∈ Below (4*(2^J*u)) a θ ∧ (l ∈ Jumps u J' v ∨ r ∈ Jumps u J' v)

theorem below_mono {N N' : ℕ} (h : N ≤ N') (a θ : ℝ) : Below N' a θ ⊆ Below N a θ :=
  fun _ hx j j1 j2 => hx j j1 (j2.trans h)

/-- One side: below the line, with a jump. -/
theorem side_jump (h : IsPreBrownianReal X P) {u J : ℕ} (J' : ℕ) (hu : 0 < u) {a v ℓ θ : ℝ}
    (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ*√u) (hv : 1 ≤ v) (hθ : 0 ≤ θ)
    (hθ1 : θ*√(4*(2^J*u) : ℕ)*ℓ ≤ 1)
    (hNu : ((2*(2^J*u) : ℕ):ℝ)*Real.exp (-(ℓ*√u)^2/2) ≤ tiny ℓ) :
    P.real {ω | walk X ω ∈ Below (4*(2^J*u)) a θ ∩ Jumps u J' v} ≤
      (J'+1)*(180*ℓ^2*Real.exp (-(v-1)^2/2)/√(2^J) + 109*ℓ*tiny ℓ) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  set N := 2^J*u with hNdef
  have hN : 0 < N := by positivity
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hδ := tiny_pos ℓ
  have hrN : 0 < √(N:ℝ) := Real.sqrt_pos.mpr hN'
  have hru : 0 < √(u:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hu)
  set p := Real.exp (-(v-1)^2/2)
  have hp0 : 0 < p := Real.exp_pos _
  have eQ : √(u:ℝ)/√N = 1/√(2^J) := by
    rw [hNdef]; push_cast
    rw [Real.sqrt_mul (by positivity)]; field_simp
  have eB : Below (4*N) a θ = Below (2*(2*N)) a θ := by congr 1; ring
  have eN : 4*N = 2*(2*N) := by ring
  rw [eN] at hθ1
  set t := 180*ℓ^2*p/√(2^J) + 109*ℓ*tiny ℓ
  have ht : 0 ≤ t := by positivity
  have near {s m : ℕ} (hum : u ≤ m) (hsm : s ≤ m) (hs : s = 0 ∧ m = u ∨ s = m) (hmN : s+m ≤ 2*N) :
      P.real {ω | walk X ω ∈ Below (4*N) a θ ∩ Jump s m v} ≤ t := by
    rw [eB]
    refine (jump_below h hu hum hsm hs ha hℓ haℓ hv hmN hθ hθ1 hNu).trans ?_
    refine add_le_add_left ?_ _
    rw [mul_div_assoc, div_eq_mul_one_div (180*ℓ^2*p), ← eQ]
    have : √(N:ℝ) ≤ √(2*N : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    gcongr
  have far {s : ℕ} (hs : 2*N ≤ s) : P.real {ω | walk X ω ∈ Below (4*N) a θ ∩ Jump s s v} ≤ t := by
    have mU : MeasurableSet {x : ℕ → ℝ | ∃ j ≤ s, v*√s < |x j|} := by
      have : {x : ℕ → ℝ | ∃ j ≤ s, v*√s < |x j|} =
          ⋃ j ∈ Finset.range (s+1), {x : ℕ → ℝ | v*√s < |x j|} := by ext x; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_const
        (show Measurable fun x : ℕ → ℝ => |x j| by fun_prop)
    have hE : Early s (Below (2*N) a θ) := fun x y hxy hx =>
      below_early (2*N) a θ x y (fun j hj => hxy j (by omega)) hx
    have hsub : {ω | walk X ω ∈ Below (4*N) a θ ∩ Jump s s v} ⊆ {ω | walk X ω ∈ Below (2*N) a θ ∧
        after X s ω ∈ {x | ∃ j ≤ s, v*√s < |x j|}} := fun ω hω =>
      ⟨below_mono (by omega) a θ hω.1, hω.2⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [past_future h (below_measurable _ _ _) mU hE]
    have b1 := below_line h hN hu ha hℓ haℓ hθ (le_trans (by gcongr; omega) hθ1) hNu
    have b2 := after_large h s (show 0 < s by omega) (show 0 ≤ v by linarith)
    have b3 : Real.exp (-v^2/2) ≤ p := Real.exp_le_exp.mpr (by nlinarith)
    have b4 : p ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (v-1)])
    have b5 : tiny ℓ ≤ ℓ*tiny ℓ := le_mul_of_one_le_left hδ.le hℓ
    have b6 : ℓ ≤ ℓ^2 := le_self_pow₀ hℓ two_ne_zero
    calc _ ≤ (9*ℓ*√u/√N + 7*tiny ℓ)*(4*p) :=
          mul_le_mul b1 (b2.trans (by linarith)) measureReal_nonneg (by positivity)
      _ = 36*ℓ*p/√(2^J) + 28*tiny ℓ*p := by rw [mul_div_assoc, eQ]; ring
      _ ≤ 180*ℓ^2*p/√(2^J) + 28*tiny ℓ*1 := by gcongr; linarith
      _ ≤ _ := by linarith
  have e : {ω | walk X ω ∈ Below (4*N) a θ ∩ Jumps u J' v} ⊆
      {ω | walk X ω ∈ Below (4*N) a θ ∩ Jump 0 u v} ∪
        ⋃ i ∈ Finset.range J', {ω | walk X ω ∈ Below (4*N) a θ ∩ Jump (2^i*u) (2^i*u) v} := by
    rintro ω ⟨h1, h2 | h2⟩
    · exact .inl ⟨h1, h2⟩
    · obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp h2
      exact .inr (mem_iUnion₂.mpr ⟨i, hi, h1, h2⟩)
  have huN : u ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  refine (measureReal_mono e (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (near le_rfl (Nat.zero_le _) (.inl ⟨rfl, rfl⟩) (by omega))
      ((measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum (g := fun _ => t) fun i hi => ?_))).trans ?_))
  · have hu1 : u ≤ 2^i*u := Nat.le_mul_of_pos_left _ (by positivity)
    rcases le_or_gt i J with hi | hi
    · refine near hu1 le_rfl (.inr rfl) ?_
      have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi)
      omega
    · refine far ?_
      have := two_pow_le hi u
      omega
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith

/-- **A peak with a jump next to it is rare.** -/
theorem peak_jump (h : IsPreBrownianReal X P) {u J J' k : ℕ} (hJ : J+2 ≤ J') (hk : 2^J'*u ≤ k)
    (hu : 0 < u) {a v ℓ θ : ℝ} (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (haℓ : a ≤ ℓ*√u) (hv : 1 ≤ v) (hθ : 0 ≤ θ)
    (hθ1 : θ*√(4*(2^J*u) : ℕ)*ℓ ≤ 1)
    (hNu : ((4*(2^J*u) : ℕ):ℝ)*Real.exp (-(ℓ*√u)^2/2) ≤ tiny ℓ) :
    P.real {ω | PeakJump u J J' a θ v (before X k ω) (after X k ω)} ≤
      (J'+1)*(3240*ℓ^3*Real.exp (-(v-1)^2/2)/2^J + 2740*ℓ^2*tiny ℓ) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  set N := 2^J*u with hNdef
  have hN : 0 < N := by positivity
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hδ := tiny_pos ℓ
  set δ := tiny ℓ
  set p := Real.exp (-(v-1)^2/2)
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (v-1)])
  have hNu2 : ((2*N : ℕ):ℝ)*Real.exp (-(ℓ*√u)^2/2) ≤ δ := by
    refine le_trans ?_ hNu
    gcongr; norm_num
  set R : ℝ := √(2^J)
  have hR1 : 1 ≤ R := Real.one_le_sqrt.mpr (one_le_pow₀ one_le_two)
  have hR0 : 0 < R := by linarith
  have hRR : R*R = 2^J := Real.mul_self_sqrt (by positivity)
  set s₀ := 9*ℓ/R + 7*δ
  set s₁ := (J'+1)*(180*ℓ^2*p/R + 109*ℓ*δ)
  let B := Below (4*N) a θ
  let Q := B ∩ Jumps u J' v
  have h4 : 4*N ≤ 2^J'*u := by
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hJ)
    calc 4*N = 2^(J+2)*u := by rw [hNdef]; ring
      _ ≤ _ := this
  have mB : MeasurableSet B := below_measurable _ _ _
  have mQ : MeasurableSet Q := mB.inter (jumps_measurable u J' v)
  have eB : Early (2^J'*u) B := fun x y hxy hx =>
    below_early _ _ _ x y (fun j hj => hxy j (by omega)) hx
  have eQ : Early (2^J'*u) Q := fun x y hxy hx =>
    ⟨eB x y hxy hx.1, jumps_early u J' v x y hxy hx.2⟩
  have g0 {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P) : P.real {ω | walk Y ω ∈ B} ≤ s₀ := by
    have hsub : {ω | walk Y ω ∈ B} ⊆ {ω | walk Y ω ∈ Below (2*N) a θ} := fun ω hω =>
      below_mono (show 2*N ≤ 4*N by omega) a θ hω
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((below_line hY hN hu ha hℓ haℓ hθ
        (le_trans (by gcongr; norm_num) hθ1) hNu2).trans (le_of_eq ?_))
    have hru : 0 < √(u:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hu)
    have : √(N:ℝ) = R*√u := by
      rw [hNdef]; push_cast; exact Real.sqrt_mul (by positivity) _
    change _ = 9*ℓ/R + 7*tiny ℓ
    rw [this]; field_simp
  have g1 {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P) : P.real {ω | walk Y ω ∈ Q} ≤ s₁ :=
    side_jump hY J' hu ha hℓ haℓ hv hθ hθ1 hNu2
  have ind {A C : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hC : MeasurableSet C) :
      P.real {ω | before X k ω ∈ A ∧ after X k ω ∈ C} =
        P.real {ω | before X k ω ∈ A} * P.real {ω | after X k ω ∈ C} := by
    have := (sides_indep h k).symm.measure_inter_preimage_eq_mul A C hA hC
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
    exact congrArg _ this
  have L (A : Set (ℕ → ℝ)) (hA : Early (2^J'*u) A) {t : ℝ}
      (ht : ∀ Y : ℝ≥0 → Ω → ℝ, IsPreBrownianReal Y P → P.real {ω | walk Y ω ∈ A} ≤ t) :
      P.real {ω | before X k ω ∈ A} ≤ t ∧ P.real {ω | after X k ω ∈ A} ≤ t := by
    constructor
    · obtain ⟨Y, hY, e⟩ := before_brownian h hk hA
      rw [e]; exact ht Y hY
    · rw [(after_brownian h k).2]; exact ht _ (after_brownian h k (Q := univ)).1
  obtain ⟨b0, a0⟩ := L B eB fun Y hY => g0 hY
  obtain ⟨b1, a1⟩ := L Q eQ fun Y hY => g1 hY
  have hsub : {ω | PeakJump u J J' a θ v (before X k ω) (after X k ω)} ⊆
      {ω | before X k ω ∈ Q ∧ after X k ω ∈ B} ∪ {ω | before X k ω ∈ B ∧ after X k ω ∈ Q} := by
    rintro ω ⟨h1, h2, h3 | h3⟩
    · exact .inl ⟨⟨h1, h3⟩, h2⟩
    · exact .inr ⟨h1, h2, h3⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [ind mQ mB, ind mB mQ]
  have key {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ s₁) (y0 : 0 ≤ y) (y1 : y ≤ s₀) (y2 : y ≤ 1) :
      x*y ≤ (J'+1)*(1620*ℓ^3*p/2^J + 1370*ℓ^2*δ) := by
    have c1 : 180*ℓ^2*p/R*y ≤ 1620*ℓ^3*p/2^J + 1260*ℓ^2*δ := by
      calc _ ≤ 180*ℓ^2*p/R*s₀ := by gcongr
        _ = 1620*ℓ^3*p/(R*R) + 180*ℓ^2*p/R*(7*δ) := by simp only [s₀]; field_simp; ring
        _ ≤ 1620*ℓ^3*p/(R*R) + 180*ℓ^2*1/1*(7*δ) := by gcongr
        _ = _ := by rw [hRR]; ring
    have c3 : 109*ℓ*δ*y ≤ 109*ℓ^2*δ := by
      calc _ ≤ 109*ℓ*δ*1 := by gcongr
        _ = 109*δ*ℓ := by ring
        _ ≤ 109*δ*ℓ^2 := by gcongr; exact le_self_pow₀ hℓ two_ne_zero
        _ = _ := by ring
    have c4 : 0 ≤ ℓ^2*δ := by positivity
    calc x*y ≤ s₁*y := by gcongr
      _ = (J'+1)*(180*ℓ^2*p/R*y + 109*ℓ*δ*y) := by simp only [s₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k1 := key measureReal_nonneg b1 measureReal_nonneg a0 measureReal_le_one
  have k2 := key measureReal_nonneg a1 measureReal_nonneg b0 measureReal_le_one
  rw [mul_comm (P.real {ω | after X k ω ∈ Q})] at k2
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  ring

end GrownNoise
