import Greedy.FewWalk
import Greedy.FewShape

/-!
# A Brownian path follows a given shape with positive probability

`tube_prob`: the bound does not depend on the scale T. The window is cut into cells. Within the cells
and outside the window the path is calm with probability at least one half. This does not change if the
increment of the path over a cell is changed, so these increments can be prescribed one after the other.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GreedyFew
open GrownNoise

/-- In every cell the path is close to a straight line. -/
def Calm' (I0 h L : ℕ) (α : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ c < L, ∀ j ≤ h, |x (I0+c*h+j) - x (I0+c*h) - (j:ℝ)/h*(x (I0+c*h+h) - x (I0+c*h))| ≤ α

theorem calm_measurable' (I0 h L : ℕ) (α : ℝ) : MeasurableSet {x : ℕ → ℝ | Calm' I0 h L α x} := by
  simp only [Calm', ofPred_forall]
  exact .iInter fun c => .iInter fun _ => .iInter fun j => .iInter fun _ => measurableSet_le (by fun_prop) measurable_const

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem calm_prob (h : IsPreBrownianReal X P) (I0 : ℕ) {H L : ℕ} (hH : 0 < H) {α b : ℝ} (hb : 0 ≤ b)
    (hα : 2*(b*√H) ≤ α) : P.real {ω | ¬ Calm' I0 H L α (walk X ω)} ≤ L*(4*Real.exp (-b^2/2)) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  let B (c : ℕ) : Set Ω := {ω | ∃ j ≤ H, b*√H < |walk X ω (I0+c*H+j) - walk X ω (I0+c*H)|}
  have hB (c : ℕ) : P.real (B c) ≤ 4*Real.exp (-b^2/2) := after_large h _ hH hb
  have hsub : {ω | ¬ Calm' I0 H L α (walk X ω)} ⊆ ⋃ c ∈ Finset.range L, B c := by
    intro ω hω
    by_contra hno
    simp only [mem_iUnion, Finset.mem_range, not_exists] at hno
    refine hω fun c hc j hj => ?_
    have hc' := hno c hc
    simp only [B, mem_ofPred_eq, not_exists, not_and, not_lt] at hc'
    have a1 := hc' j hj
    have a2 := hc' H le_rfl
    have hj1 : 0 ≤ (j:ℝ)/H ∧ (j:ℝ)/H ≤ 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hH)).mpr (by exact_mod_cast hj)⟩
    have a3 : |(j:ℝ)/H*(walk X ω (I0+c*H+H) - walk X ω (I0+c*H))| ≤ b*√H := by
      rw [abs_mul, abs_of_nonneg hj1.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hj1.2).trans a2
    exact (abs_sub _ _).trans (by linarith)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun c _ => hB c).trans_eq ?_
  simp

/-- The value of `share` within the window. -/
theorem share_cell {I0 H c c' j : ℕ} (hH : 0 < H) (hj : j ≤ H) :
    share (I0+c*H) (I0+c*H+H) (I0+c'*H+j) = if c' < c then 0 else if c' = c then (j:ℝ)/H else 1 := by
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hden : (((I0+c*H+H : ℕ):ℝ) - ((I0+c*H : ℕ):ℝ)) = H := by push_cast; ring
  unfold share
  rw [hden]
  split_ifs with h1 h2
  · have : (c'+1)*H ≤ c*H := Nat.mul_le_mul_right _ h1
    rw [add_mul, one_mul] at this
    rw [min_eq_left (by omega), min_eq_left (by omega), sub_self, zero_div]
  · subst h2
    rw [min_eq_left (by omega), min_eq_right (by omega)]
    push_cast; congr 1; ring
  · have : (c+1)*H ≤ c'*H := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at this
    rw [min_eq_right (by omega), min_eq_right (by omega), hden, div_self hH']

theorem share_after {s t j : ℕ} (h : s < t) (hj : t ≤ j) : share s t j = 1 := by
  have : (0:ℝ) < t - s := sub_pos.mpr (by exact_mod_cast h)
  unfold share
  rw [min_eq_right hj, min_eq_right (h.le.trans hj), div_self this.ne']

theorem calm_inv {I0 H L c : ℕ} {α : ℝ} (hH : 0 < H) {x : ℕ → ℝ} (h : Calm' I0 H L α x) (r : ℝ) :
    Calm' I0 H L α (fun j => x j + share (I0+c*H) (I0+c*H+H) j * r) := by
  intro c' hc' j hj
  have h1 := h c' hc' j hj
  have e0 := share_cell (I0 := I0) (c := c) (c' := c') (j := 0) hH (Nat.zero_le _)
  rw [add_zero] at e0
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  beta_reduce
  rw [e0, share_cell hH hj, share_cell hH le_rfl]
  convert h1 using 2
  split_ifs
  · ring
  · field_simp; push_cast; ring
  · ring

theorem far_inv {V0 I0 H L c : ℕ} {Ks : Set ℕ} {T θ : ℝ} (hH : 0 < H) (hc : c < L) {x : ℕ → ℝ}
    (h : ¬ Far V0 Ks I0 (I0+L*H) T θ x) (r : ℝ) :
    ¬ Far V0 Ks I0 (I0+L*H) T θ (fun j => x j + share (I0+c*H) (I0+c*H+H) j * r) := by
  have hcL : (c+1)*H ≤ L*H := Nat.mul_le_mul_right _ hc
  rw [add_mul, one_mul] at hcL
  have hst : I0+c*H < I0+c*H+H := by omega
  rintro (⟨k, hk, v, hv, h1⟩ | ⟨k, hk, v, hv, hv0, h1⟩)
  · refine h (Or.inl ⟨k, hk, v, hv, ?_⟩)
    beta_reduce at h1
    rwa [share_after hst (by omega), share_after hst (by omega), add_sub_add_right_eq_sub] at h1
  · refine h (Or.inr ⟨k, hk, v, hv, hv0, ?_⟩)
    beta_reduce at h1
    rwa [share_before hst (by omega), share_before hst (by omega), zero_mul, add_zero, add_zero] at h1

/-- The increments over the first c cells are close to those of y. -/
def Steps (I0 H c : ℕ) (δ : ℝ) (y x : ℕ → ℝ) : Prop :=
  ∀ i < c, |x (I0+i*H+H) - x (I0+i*H) - (y (I0+i*H+H) - y (I0+i*H))| ≤ δ

theorem steps_measurable (I0 H c : ℕ) (δ : ℝ) (y : ℕ → ℝ) : MeasurableSet {x : ℕ → ℝ | Steps I0 H c δ y x} := by
  simp only [Steps, ofPred_forall]
  exact .iInter fun c => .iInter fun _ => measurableSet_le (by fun_prop) measurable_const

theorem steps_inv {I0 H c : ℕ} {δ : ℝ} (hH : 0 < H) {y x : ℕ → ℝ} (h : Steps I0 H c δ y x) (r : ℝ) :
    Steps I0 H c δ y (fun j => x j + share (I0+c*H) (I0+c*H+H) j * r) := by
  intro i hi
  have e0 := share_cell (I0 := I0) (c := c) (c' := i) (j := 0) hH (Nat.zero_le _)
  rw [add_zero, ite_eq_left hi] at e0
  have e1 := share_cell (I0 := I0) (c := c) (c' := i) (j := H) hH le_rfl
  rw [ite_eq_left hi] at e1
  have := h i hi
  simpa [e0, e1] using this

/-- Prescribing the increments cell by cell. -/
theorem steps_prob (h : IsPreBrownianReal X P) {V0 I0 H L : ℕ} {Ks : Set ℕ} {T θ α δ ρ : ℝ} {y : ℕ → ℝ} (hH : 0 < H)
    (hρ : 0 ≤ ρ) (hstep : ∀ c < L, ρ ≤ γ.real {z | |√(H:ℝ)*z - (y (I0+c*H+H) - y (I0+c*H))| ≤ δ}) :
    ∀ c ≤ L, P.real {ω | Calm' I0 H L α (walk X ω) ∧ ¬ Far V0 Ks I0 (I0+L*H) T θ (walk X ω)} * ρ^c ≤
      P.real {ω | walk X ω ∈ {x | (Calm' I0 H L α x ∧ ¬ Far V0 Ks I0 (I0+L*H) T θ x) ∧ Steps I0 H c δ y x}} := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  intro c
  induction c with
  | zero =>
    intro _
    rw [pow_zero, mul_one]
    refine measureReal_mono fun ω hω => ?_
    exact ⟨hω, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ c ih =>
    intro hc
    have hst : I0+c*H < I0+c*H+H := by omega
    have key := cell_step h hst
      (Q := {x | (Calm' I0 H L α x ∧ ¬ Far V0 Ks I0 (I0+L*H) T θ x) ∧ Steps I0 H c δ y x})
      (((calm_measurable' _ _ _ _).inter (far_measurable _ _ _ _ _ _).compl).inter (steps_measurable _ _ _ _ _))
      (fun x hx r => ⟨⟨calm_inv hH hx.1.1 r, far_inv hH hc hx.1.2 r⟩, steps_inv hH hx.2 r⟩)
      (y (I0+c*H+H) - y (I0+c*H)) δ
    rw [show ((I0+c*H+H : ℕ):ℝ) - ((I0+c*H : ℕ):ℝ) = H by push_cast; ring] at key
    calc _ = P.real {ω | Calm' I0 H L α (walk X ω) ∧ ¬ Far V0 Ks I0 (I0+L*H) T θ (walk X ω)} * ρ^c * ρ := by ring
      _ ≤ _ := mul_le_mul (ih (by omega)) (hstep c hc) hρ measureReal_nonneg
      _ = _ := key.symm
      _ ≤ _ := by
        refine measureReal_mono fun ω hω => ?_
        refine ⟨hω.1.1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
        · exact hω.1.2 i h1
        · exact hω.2

/-- From the cells to the shape. -/
theorem steps_shape {I0 H L : ℕ} {α δ μ : ℝ} {y x : ℕ → ℝ} (hH : 0 < H) (h1 : Calm' I0 H L α x)
    (h2 : Steps I0 H L δ y x) (hδ : 0 ≤ δ) (hy : ∀ i j, I0 ≤ i → i ≤ I0+L*H → j ≤ H → |y (i+j) - y i| ≤ μ) (hL : 0 < L)
    {i : ℕ} (i0 : I0 ≤ i) (i1 : i ≤ I0+L*H) : |x i - x I0 - (y i - y I0)| ≤ L*δ + α + δ + 2*μ := by
  have acc : ∀ c ≤ L, |x (I0+c*H) - x I0 - (y (I0+c*H) - y I0)| ≤ c*δ := by
    intro c
    induction c with
    | zero => intro _; simp
    | succ c ih =>
      intro hc
      have a1 := abs_le.mp (ih (by omega))
      have a2 := abs_le.mp (h2 c hc)
      rw [show I0+(c+1)*H = I0+c*H+H by ring]
      push_cast
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  obtain ⟨c, j, hc, hj, rfl⟩ : ∃ c j, c < L ∧ j ≤ H ∧ i = I0+c*H+j := by
    rcases Nat.lt_or_ge ((i-I0)/H) L with h | h
    · refine ⟨(i-I0)/H, (i-I0)%H, h, (Nat.mod_lt _ hH).le, ?_⟩
      have := Nat.div_add_mod (i-I0) H
      rw [mul_comm] at this; omega
    · have h3 := (Nat.le_div_iff_mul_le hH).mp h
      refine ⟨L-1, H, by omega, le_rfl, ?_⟩
      have : (L-1+1)*H = L*H := by rw [Nat.sub_add_cancel hL]
      rw [add_mul, one_mul] at this; omega
  have a1 := abs_le.mp (acc c hc.le)
  have a2 := abs_le.mp (h1 c hc j hj)
  have hcL : c*H ≤ L*H := Nat.mul_le_mul_right _ hc.le
  have a3 := abs_le.mp (hy (I0+c*H) j (by omega) (by omega) hj)
  have hj1 : 0 ≤ (j:ℝ)/H ∧ (j:ℝ)/H ≤ 1 :=
    ⟨by positivity, (div_le_one (by exact_mod_cast hH)).mpr (by exact_mod_cast hj)⟩
  have a4 : |x (I0+c*H+H) - x (I0+c*H)| ≤ δ+μ := by
    have b1 := abs_le.mp (h2 c hc)
    have b2 := abs_le.mp (hy (I0+c*H) H (by omega) (by omega) le_rfl)
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have a5 : |(j:ℝ)/H*(x (I0+c*H+H) - x (I0+c*H))| ≤ δ+μ := by
    rw [abs_mul, abs_of_nonneg hj1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hj1.2).trans a4
  have a6 := abs_le.mp a5
  have a7 : (c:ℝ)*δ ≤ L*δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) hδ
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a6.1, a6.2]

/-- **The path follows a shape** y on a window of about C T² steps, and grows slowly outside, with a
probability p that does not depend on T, on the place I0, or on the shape. -/
theorem tube_prob {θ V C Λ : ℝ} (hθ : 0 < θ) (hC : 0 < C) (hΛ : 0 ≤ Λ) {k0 : ℕ}
    (hk : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal X P →
      ∀ (V0 I0 I1 : ℕ) (T : ℝ), 0 < V0 → 0 < T → V0 ≤ V*T^2 →
        P.real {ω | Far V0 (Ici k0) I0 I1 T θ (walk X ω)} ≤ 1/4) :
    ∃ p > 0, ∃ T0 : ℝ, 0 < T0 ∧ ∀ T ≥ T0, ∃ W : ℕ, C*T^2 ≤ W ∧ W ≤ 2*(C+1)*T^2 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal X P →
        ∀ (n V0 I0 : ℕ) (y : ℕ → ℝ), 0 < V0 → V0 ≤ V*T^2 →
          (∀ i j : ℕ, I0 ≤ i → i ≤ I0+W → (j:ℝ) ≤ T^2 → |y (i+j) - y i| ≤ Λ*j/T) →
            p ≤ P.real {ω | Tame n V0 (Ici k0) I0 (I0+W) T θ y (walk X ω)} := by
  -- the number N of cells per T² steps
  have hlim : Tendsto (fun N : ℕ => (C*N+1)*(4*Real.exp (-(θ^2/256)*N))) atTop (𝓝 0) := by
    have hc : 0 < θ^2/256 := by positivity
    have a1 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
    have a2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp a1
    have a3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp a1
    have a4 := (a2.const_mul (4*C/(θ^2/256))).add (a3.const_mul 4)
    simp only [mul_zero, add_zero] at a4
    refine a4.congr fun N => ?_
    simp only [Function.comp, pow_one, neg_mul]
    field_simp
  obtain ⟨N, hN1, hN2, hN3⟩ := ((hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).and
    ((eventually_ge_atTop 2).and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (32*Λ/θ)))).exists
  have hN2'' : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0:ℝ) < N := by linarith
  have hN2' : (1:ℝ) ≤ N := by linarith
  set L := ⌈C*N⌉₊ with hLdef
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hL1 : C*N ≤ L := Nat.le_ceil _
  have hL2 : (L:ℝ) ≤ C*N+1 := (Nat.ceil_lt_add_one (by positivity)).le
  set ε := θ/(8*L) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hnorm⟩ := normal_low (R := 2*Λ/√N) (w := ε*√N/2) (by positivity)
  refine ⟨1/2*ρ^L, by positivity, √N, Real.sqrt_pos.mpr hN0, fun T hT => ?_⟩
  have hT0 : 0 < T := (Real.sqrt_pos.mpr hN0).trans_le hT
  have hT2 : (N:ℝ) ≤ T^2 := (Real.sqrt_le_left hT0.le).mp hT
  set H := ⌈T^2/N⌉₊ with hHdef
  have hH : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have hH0 : (0:ℝ) < H := by exact_mod_cast hH
  have hH1 : T^2/N ≤ H := Nat.le_ceil _
  have hH2 : (H:ℝ) ≤ 2*(T^2/N) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ T^2/N)).le
    have h2 : 1 ≤ T^2/N := (one_le_div hN0).mpr hT2
    linarith
  have hHT : (H:ℝ) ≤ T^2 := by
    refine hH2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ hN0]
    nlinarith [sq_nonneg T]
  refine ⟨L*H, ?_, ?_, ?_⟩
  · push_cast
    calc C*T^2 = C*N*(T^2/N) := by field_simp
      _ ≤ _ := mul_le_mul hL1 hH1 (by positivity) hL0.le
  · push_cast
    calc (L:ℝ)*H ≤ (C*N+1)*(2*(T^2/N)) := mul_le_mul hL2 hH2 hH0.le (by positivity)
      _ = 2*C*T^2 + 2*T^2/N := by field_simp
      _ ≤ 2*C*T^2 + 2*T^2 := by gcongr; exact div_le_self (by positivity) hN2'
      _ = _ := by ring
  intro Ω _ P X h n V0 I0 y hV0 hV hy
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hs0 : 0 < √(H:ℝ) := Real.sqrt_pos.mpr hH0
  have hsq : √(H:ℝ)*√H = H := Real.mul_self_sqrt hH0.le
  have hsN : √(N:ℝ)*√N = N := Real.mul_self_sqrt hN0.le
  have hsN0 : 0 < √(N:ℝ) := Real.sqrt_pos.mpr hN0
  have hsH : √(H:ℝ)*√N ≤ 2*T := by
    rw [← Real.sqrt_mul hH0.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_right hH2 hN0.le
    have e : 2*(T^2/N)*N = 2*T^2 := by field_simp
    rw [e] at this
    nlinarith [sq_nonneg T]
  -- the calm event
  set α := θ*T/4 with hα
  have pc := calm_prob h I0 (H := H) (L := L) hH (α := α) (b := θ*T/(8*√H)) (by positivity)
    (by rw [hα]; refine le_of_eq ?_; field_simp; norm_num)
  have pc2 : (L:ℝ)*(4*Real.exp (-(θ*T/(8*√(H:ℝ)))^2/2)) ≤ 1/4 := by
    refine le_trans (mul_le_mul hL2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      (by positivity) (by positivity)) hN1.le
    have e : (θ*T/(8*√(H:ℝ)))^2 = θ^2*T^2/(64*H) := by rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hH0.le]; norm_num
    have : θ^2/128*N ≤ θ^2*T^2/(64*H) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hH2 (by positivity : 0 ≤ θ^2/2*N)
      have e2 : θ^2/2*N*(2*(T^2/N)) = θ^2*T^2 := by field_simp
      linarith
    rw [e]; linarith
  have pf := hk h V0 I0 (I0+L*H) T hV0 hT0 hV
  have half : 1/2 ≤ P.real {ω | Calm' I0 H L α (walk X ω) ∧ ¬ Far V0 (Ici k0) I0 (I0+L*H) T θ (walk X ω)} := by
    have hsub : (univ : Set Ω) ⊆ {ω | Calm' I0 H L α (walk X ω) ∧ ¬ Far V0 (Ici k0) I0 (I0+L*H) T θ (walk X ω)} ∪
        ({ω | ¬ Calm' I0 H L α (walk X ω)} ∪ {ω | Far V0 (Ici k0) I0 (I0+L*H) T θ (walk X ω)}) := by
      intro ω _
      by_cases h1 : Calm' I0 H L α (walk X ω)
      · by_cases h2 : Far V0 (Ici k0) I0 (I0+L*H) T θ (walk X ω)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl h1)
    have h1 := (measureReal_mono (μ := P) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    rw [probReal_univ] at h1
    linarith
  -- the increments
  have yH (i : ℕ) (j : ℕ) (h0 : I0 ≤ i) (hi : i ≤ I0+L*H) (hj : j ≤ H) : |y (i+j) - y i| ≤ Λ*H/T := by
    have hj' : (j:ℝ) ≤ H := by exact_mod_cast hj
    exact (hy i j h0 hi (hj'.trans hHT)).trans (by gcongr)
  have hstep (c : ℕ) (hc : c < L) : ρ ≤ γ.real {z | |√(H:ℝ)*z - (y (I0+c*H+H) - y (I0+c*H))| ≤ ε*T} := by
    have hcL : c*H ≤ L*H := Nat.mul_le_mul_right _ hc.le
    set d := y (I0+c*H+H) - y (I0+c*H)
    have hd : |d| ≤ Λ*H/T := yH _ _ (by omega) (by omega) le_rfl
    refine (hnorm (d/√H) ?_).trans (measureReal_mono fun z hz => ?_)
    · rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
      refine hd.trans ?_
      rw [div_le_iff₀ hT0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hsN0]
      have := mul_le_mul_of_nonneg_left hsH (by positivity : 0 ≤ Λ*√H)
      calc Λ*H*√N = Λ*√H*(√H*√N) := by linear_combination (-(Λ*√(N:ℝ)))*hsq
        _ ≤ _ := this
        _ = _ := by ring
    · have h1 : |z - d/√H| ≤ ε*√N/2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      change |√(H:ℝ)*z - d| ≤ ε*T
      rw [show √(H:ℝ)*z - d = √H*(z - d/√H) by field_simp, abs_mul, abs_of_pos hs0]
      refine (mul_le_mul_of_nonneg_left h1 hs0.le).trans ?_
      have := mul_le_mul_of_nonneg_left hsH hε0.le
      linarith
  have main := steps_prob (α := α) (T := T) (θ := θ) (V0 := V0) (Ks := Ici k0) h hH hρ.le hstep L le_rfl
  refine (mul_le_mul_of_nonneg_right half (by positivity)).trans (main.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  rintro ω ⟨⟨h1, h2⟩, h3⟩
  refine ⟨fun i i0 i1 => (steps_shape hH h1 h3 (by positivity) yH hL i0 i1).trans ?_, fun k hk v hv _ => ?_, fun k hk v hv hv0 => ?_⟩
  · have e1 : (L:ℝ)*(ε*T) = θ*T/8 := by rw [hε]; field_simp
    have e2 : ε*T ≤ L*(ε*T) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hL)
    have e3 : Λ*H/T ≤ θ*T/16 := by
      rw [div_le_iff₀ hT0]
      have h4 := mul_le_mul_of_nonneg_left hH2 hΛ
      have h5 : 32*Λ ≤ N*θ := (div_le_iff₀ hθ).mp hN3
      have h6 : Λ*(2*(T^2/N)) ≤ θ*T^2/16 := by
        rw [show Λ*(2*(T^2/N)) = 2*Λ*T^2/N by ring, div_le_iff₀ hN0]
        nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg T)]
      linarith
    have : 0 ≤ θ*T := by positivity
    rw [hα]; linarith
  · by_contra hno
    exact h2 (Or.inl ⟨k, hk, v, hv, not_le.mp hno⟩)
  · by_contra hno
    exact h2 (Or.inr ⟨k, hk, v, hv, hv0, not_le.mp hno⟩)

end GreedyFew
