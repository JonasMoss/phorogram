import Greedy.NoiseShift
import Mathlib.Probability.BrownianMotion.Basic

/-!
# A path below a line is rarely calm

X is Brownian motion at the times 0, 1, 2, ... The increment of X over a block of times is
independent of what is left of the path after subtracting its linear share. So `inner_prob` applies to
one block after the other. `calm_below`: among the paths that stay below a line a + θj, those with
|X_j| ≤ c√j at all times j₀ 4^i are rare, by a factor that is geometric in the number of these times.
This replaces the comparison with the three-dimensional Bessel process in oracle/note/cart-width.tex.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace GrownNoise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- The path at natural times. -/
def walk (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (j : ℕ) : ℝ := X j ω

/-- How much of the block from s to t lies before j. -/
def share (s t j : ℕ) : ℝ := ((min j t : ℕ) - (min j s : ℕ) : ℝ) / (t - s)

theorem share_nonneg {s t : ℕ} (h : s < t) (j : ℕ) : 0 ≤ share s t j := by
  have h1 : (min j s : ℕ) ≤ min j t := min_le_min_left _ h.le
  have h2 : (s:ℝ) < t := by exact_mod_cast h
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h1)) (by linarith)

theorem share_before {s t j : ℕ} (h : s < t) (hj : j ≤ s) : share s t j = 0 := by
  simp [share, min_eq_left hj, min_eq_left (hj.trans h.le)]

/-- The normalised increment and the rest of the path. -/
theorem block (h : IsPreBrownianReal X P) {s t : ℕ} (hst : s < t) :
    ∃ (Z : Ω → ℝ) (R : Ω → ℕ → ℝ), AEMeasurable Z P ∧ AEMeasurable R P ∧ P.map Z = γ ∧
      IndepFun Z R P ∧ (∀ ω, X t ω - X s ω = √((t:ℝ)-s) * Z ω) ∧
      ∀ ω j, walk X ω j = R ω j + share s t j * (√((t:ℝ)-s) * Z ω) := by
  have hprob := h.isGaussianProcess.isProbabilityMeasure
  have hd : (0:ℝ) < (t:ℝ) - s := sub_pos.mpr (by exact_mod_cast hst)
  have hr : 0 < √((t:ℝ)-s) := Real.sqrt_pos.mpr hd
  let D : Unit → Ω → ℝ := fun _ ω => X t ω - X s ω
  let R : ℕ → Ω → ℝ := fun j ω => X j ω - share s t j * (X t ω - X s ω)
  have mX (u : ℝ≥0) : AEMeasurable (X u) P := h.aemeasurable u
  have mD (i : Unit) : AEMeasurable (D i) P := (mX _).sub (mX _)
  have mR (j : ℕ) : AEMeasurable (R j) P := (mX _).sub (((mX _).sub (mX _)).const_mul _)
  have m2 (u : ℝ≥0) : MemLp (X u) 2 P := (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have hG : IsGaussianProcess (Sum.elim D R) P := by
    classical
    refine h.isGaussianProcess.of_isGaussianProcess ?_
    rintro (_ | j)
    · exact ⟨{(t:ℝ≥0), (s:ℝ≥0)},
        { toFun x := x ⟨t, by simp⟩ - x ⟨s, by simp⟩
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun ω => rfl⟩
    · exact ⟨{(j:ℝ≥0), (t:ℝ≥0), (s:ℝ≥0)},
        { toFun x := x ⟨j, by simp⟩ - share s t j * (x ⟨t, by simp⟩ - x ⟨s, by simp⟩)
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun ω => rfl⟩
  have cX (i j : ℕ) : cov[X (i:ℝ≥0), X (j:ℝ≥0); P] = ((min i j : ℕ):ℝ) := by
    rw [h.covariance_eval]; push_cast; rfl
  have hcov : ∀ i j, cov[D i, R j; P] = 0 := by
    intro _ j
    have e1 : D () = X t - X s := rfl
    have e2 : R j = X j - fun ω => share s t j * (X t - X s) ω := rfl
    have m3 : MemLp (X t - X s) 2 P := (m2 _).sub (m2 _)
    have m4 : MemLp (fun ω => share s t j * (X t - X s) ω) 2 P := m3.const_mul _
    rw [e1, e2, covariance_sub_right m3 (m2 _) m4, covariance_const_mul_right,
      covariance_sub_left (m2 _) (m2 _) (m2 _), covariance_sub_left (m2 _) (m2 _) m3,
      covariance_sub_right (m2 _) (m2 _) (m2 _), covariance_sub_right (m2 _) (m2 _) (m2 _)]
    simp only [cX, min_self, min_eq_left hst.le, min_eq_right hst.le]
    rw [share, min_comm t j, min_comm s j]
    field_simp
    ring
  have hi := hG.indepFun_of_covariance_eq_zero mD mR hcov
  have hD : HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 (nnDist ((t:ℝ≥0):ℝ) ((s:ℝ≥0):ℝ))) P :=
    h.hasLaw_sub t s
  refine ⟨fun ω => (√((t:ℝ)-s))⁻¹ * D () ω, fun ω j => R j ω, (mD ()).const_mul _,
    aemeasurable_pi_iff.mpr mR, ?_, ?_, fun ω => ?_, fun ω j => ?_⟩
  · have h1 := (gaussianReal_const_mul hD (√((t:ℝ)-s))⁻¹).map_eq
    refine h1.trans ?_
    rw [mul_zero]
    congr 1
    apply NNReal.eq
    have e : ((nnDist ((t:ℝ≥0):ℝ) ((s:ℝ≥0):ℝ) : ℝ≥0):ℝ) = (t:ℝ) - s := by
      rw [coe_nnDist, Real.dist_eq]; simp only [NNReal.coe_natCast]; exact abs_of_pos hd
    rw [NNReal.coe_mul, e]
    change ((√((t:ℝ)-s))⁻¹)^2 * _ = 1
    rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  · exact hi.comp (φ := fun x : Unit → ℝ => (√((t:ℝ)-s))⁻¹ * x ()) (ψ := id) (by fun_prop)
      measurable_id
  · change _ = √((t:ℝ)-s) * ((√((t:ℝ)-s))⁻¹ * (X t ω - X s ω))
    rw [mul_inv_cancel_left₀ hr.ne']
  · change X j ω = (X j ω - _) + share s t j * (√((t:ℝ)-s) * ((√((t:ℝ)-s))⁻¹ * (X t ω - X s ω)))
    rw [mul_inv_cancel_left₀ hr.ne']; ring

variable {Q : Set (ℕ → ℝ)}

/-- Asking for a small increment over one block, for an event that gets easier when the path is
lowered along this block. -/
theorem block_inner (h : IsPreBrownianReal X P) {s t : ℕ} (hst : s < t) (hQ : MeasurableSet Q)
    (hlow : ∀ x ∈ Q, ∀ r : ℝ, 0 ≤ r → (fun j => x j - share s t j * r) ∈ Q) (c : ℝ) :
    P.real {ω | walk X ω ∈ Q ∧ |X t ω - X s ω| ≤ c * √((t:ℝ)-s)} ≤
      (1 - γ.real (Iio (-c))) * P.real {ω | walk X ω ∈ Q} := by
  have hprob := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, R, hZ, hR, hl, hi, hD, hX⟩ := block h hst
  have hr : 0 < √((t:ℝ)-s) := Real.sqrt_pos.mpr (sub_pos.mpr (by exact_mod_cast hst))
  let A : Set (ℝ × (ℕ → ℝ)) := {p | (fun j => p.2 j + share s t j * (√((t:ℝ)-s) * p.1)) ∈ Q}
  have hA : MeasurableSet A := by
    refine (measurable_pi_iff.mpr fun j => ?_ : Measurable fun p : ℝ × (ℕ → ℝ) =>
      fun j => p.2 j + share s t j * (√((t:ℝ)-s) * p.1)) hQ
    fun_prop
  have key := inner_prob hZ hR hl hi hA (fun y z z' hz' hz => by
    change (fun j => y j + share s t j * (√((t:ℝ)-s) * z')) ∈ Q
    have := hlow _ hz (√((t:ℝ)-s) * (z - z')) (mul_nonneg hr.le (sub_nonneg.mpr hz'))
    convert this using 2
    ring) c
  have e1 : {ω | walk X ω ∈ Q} = {ω | (Z ω, R ω) ∈ A} := by
    ext ω; simp only [mem_ofPred_eq, A]; rw [← funext (hX ω)]
  have e2 : {ω | walk X ω ∈ Q ∧ |X t ω - X s ω| ≤ c * √((t:ℝ)-s)} =
      {ω | (Z ω, R ω) ∈ A ∧ |Z ω| ≤ c} := by
    ext ω
    simp only [mem_ofPred_eq, A]
    rw [← funext (hX ω), hD ω, abs_mul, abs_of_pos hr, mul_comm c, mul_le_mul_iff_right₀ hr]
  rw [e1, e2]
  exact key

/-- A drift that moves the end of the path by at most one standard deviation. -/
theorem block_shift (h : IsPreBrownianReal X P) {N : ℕ} (hN : 0 < N) (hQ : MeasurableSet Q)
    {σ a : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ * √N ≤ 1) (ha : 1 ≤ a) :
    P.real {ω | (fun j => walk X ω j - σ * (min j N : ℕ)) ∈ Q} ≤
      Real.exp (σ*√N*a) * P.real {ω | walk X ω ∈ Q} + Real.exp (-(a-1)^2/2) := by
  have hprob := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, R, hZ, hR, hl, hi, hD, hX⟩ := block h hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hr : 0 < √(N:ℝ) := Real.sqrt_pos.mpr hN'
  simp only [Nat.cast_zero, sub_zero] at hX
  let A : Set (ℝ × (ℕ → ℝ)) := {p | (fun j => p.2 j + share 0 N j * (√(N:ℝ) * p.1)) ∈ Q}
  have hA : MeasurableSet A := by
    refine (measurable_pi_iff.mpr fun j => ?_ : Measurable fun p : ℝ × (ℕ → ℝ) =>
      fun j => p.2 j + share 0 N j * (√(N:ℝ) * p.1)) hQ
    fun_prop
  have key := shift_prob hZ hR hl hi hA (s := σ * √N) (by positivity) hσ1 ha
  have e1 : {ω | walk X ω ∈ Q} = {ω | (Z ω, R ω) ∈ A} := by
    ext ω; simp only [mem_ofPred_eq, A]; rw [← funext (hX ω)]
  have e2 : {ω | (fun j => walk X ω j - σ * (min j N : ℕ)) ∈ Q} =
      {ω | (Z ω - σ * √N, R ω) ∈ A} := by
    ext ω
    simp only [mem_ofPred_eq, A]
    have e : (fun j => walk X ω j - σ * (min j N : ℕ)) =
        fun j => R ω j + share 0 N j * (√(N:ℝ) * (Z ω - σ * √N)) := by
      funext j
      rw [hX ω j]
      have : √(N:ℝ) * √N = N := Real.mul_self_sqrt hN'.le
      have e3 : share 0 N j * N = (min j N : ℕ) := by
        unfold share; simp only [Nat.min_zero, Nat.cast_zero, sub_zero]; field_simp
      calc _ = R ω j + share 0 N j * (√(N:ℝ) * Z ω) - σ * (share 0 N j * N) := by rw [e3]
        _ = R ω j + share 0 N j * (√(N:ℝ) * Z ω) - σ * (share 0 N j * (√(N:ℝ) * √N)) := by rw [this]
        _ = _ := by ring
    rw [e]
  rw [e1, e2]
  exact key

/-! ### Calm paths below a line -/

/-- Paths below the line a + θj up to time N. -/
def Below (N : ℕ) (a θ : ℝ) : Set (ℕ → ℝ) := {x | ∀ j, 1 ≤ j → j ≤ N → x j ≤ a + θ * j}

theorem below_measurable (N : ℕ) (a θ : ℝ) : MeasurableSet (Below N a θ) := by
  have : Below N a θ = ⋂ j, {x : ℕ → ℝ | 1 ≤ j → j ≤ N → x j ≤ a + θ * j} := by
    ext x; simp [Below]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases h : 1 ≤ j ∧ j ≤ N
  · simp only [h.1, h.2, true_imp_iff]
    exact measurableSet_le (measurable_pi_apply j) measurable_const
  · have : {x : ℕ → ℝ | 1 ≤ j → j ≤ N → x j ≤ a + θ * j} = univ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun h1 h2 => absurd ⟨h1, h2⟩ h
    rw [this]; exact MeasurableSet.univ

/-- The drift costs at most the factor e^b, up to a normal tail. -/
theorem below_drift (h : IsPreBrownianReal X P) {N : ℕ} (hN : 0 < N) {a θ b : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ * √N ≤ 1) (hb : 1 ≤ b) :
    P.real {ω | walk X ω ∈ Below N a θ} ≤
      Real.exp b * P.real {ω | walk X ω ∈ Below N a 0} + Real.exp (-(b-1)^2/2) := by
  refine le_trans (le_of_eq ?_) ((block_shift h hN (below_measurable N a 0) hθ hθ1 hb).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left (by linarith) hθ1)) measureReal_nonneg) _))
  congr 1; ext ω
  simp only [mem_ofPred_eq, Below]
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => ?_
  rw [min_eq_left hj]
  constructor <;> intro h <;> linarith

/-- |x| is at most c√j at the times j = j₀ 4^i up to j₀ 4^J. -/
def Calm (j₀ J : ℕ) (c : ℝ) : Set (ℕ → ℝ) := {x | ∀ i ≤ J, |x (j₀*4^i)| ≤ c * √((j₀*4^i : ℕ):ℝ)}

theorem calm_below (h : IsPreBrownianReal X P) {N j₀ J : ℕ} (hj₀ : 0 < j₀) {a θ c : ℝ} (hc : 0 ≤ c) :
    P.real {ω | walk X ω ∈ Below N a θ ∩ Calm j₀ J c} ≤
      (1 - γ.real (Iio (-(2*c))))^J * P.real {ω | walk X ω ∈ Below N a θ} := by
  have hprob := h.isGaussianProcess.isProbabilityMeasure
  let t (i : ℕ) : ℕ := j₀*4^i
  have ht (i : ℕ) : t i < t (i+1) := by
    have : 0 < j₀*4^i := by positivity
    simp only [t, pow_succ, ← mul_assoc]
    omega
  have htm : StrictMono t := strictMono_nat_of_lt_succ ht
  let B (i : ℕ) : Set (ℕ → ℝ) := {x | |x (t (i+1)) - x (t i)| ≤ 2*c * √((t (i+1):ℝ) - t i)}
  have hB (i : ℕ) : MeasurableSet (B i) := measurableSet_le
    (f := fun x : ℕ → ℝ => |x (t (i+1)) - x (t i)|) (by fun_prop) measurable_const
  let Q (i : ℕ) : Set (ℕ → ℝ) := Below N a θ ∩ {x | ∀ l < i, x ∈ B l}
  have hQm (i : ℕ) : MeasurableSet (Q i) := by
    refine (below_measurable N a θ).inter ?_
    have : {x : ℕ → ℝ | ∀ l < i, x ∈ B l} = ⋂ l ∈ Finset.range i, B l := by ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun l _ => hB l
  have step (i : ℕ) : P.real {ω | walk X ω ∈ Q i} ≤
      (1 - γ.real (Iio (-(2*c))))^i * P.real {ω | walk X ω ∈ Below N a θ} := by
    induction i with
    | zero => simp [Q]
    | succ i ih =>
      have h1 := block_inner h (ht i) (hQm i) (fun x hx r hr => by
        refine ⟨fun j h1 h2 => ?_, fun l hl => ?_⟩
        · have := hx.1 j h1 h2
          have := mul_nonneg (share_nonneg (ht i) j) hr
          change x j - _ ≤ _
          linarith
        · change |(x (t (l+1)) - share _ _ (t (l+1)) * r) - (x (t l) - share _ _ (t l) * r)| ≤ _
          rw [share_before (ht i) (htm.monotone hl), share_before (ht i) (htm.monotone hl.le)]
          simp only [zero_mul, sub_zero]
          exact hx.2 l hl) (2*c)
      have e : {ω | walk X ω ∈ Q (i+1)} = {ω | walk X ω ∈ Q i ∧
          |X (t (i+1) : ℕ) ω - X (t i : ℕ) ω| ≤ 2*c * √((t (i+1):ℝ) - t i)} := by
        ext ω
        constructor
        · exact fun h => ⟨⟨h.1, fun l hl => h.2 l (by omega)⟩, h.2 i (by omega)⟩
        · refine fun h => ⟨h.1.1, fun l hl => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h' | rfl
          · exact h.1.2 l h'
          · exact h.2
      rw [e]
      refine h1.trans ((mul_le_mul_of_nonneg_left ih ?_).trans (le_of_eq (by ring)))
      linarith [measureReal_le_one (μ := γ) (s := Iio (-(2*c)))]
  refine le_trans (measureReal_mono (s₂ := {ω | walk X ω ∈ Q J})
    (fun ω hω => ⟨hω.1, fun l hl => ?_⟩) (measure_ne_top _ _)) (step J)
  have h1 := hω.2 l hl.le
  have h2 := hω.2 (l+1) hl
  change |walk X ω (t (l+1)) - walk X ω (t l)| ≤ _
  change |walk X ω (t l)| ≤ c * √((t l : ℕ):ℝ) at h1
  change |walk X ω (t (l+1))| ≤ c * √((t (l+1) : ℕ):ℝ) at h2
  have e : ((t (l+1) : ℕ):ℝ) = 4 * (t l : ℕ) := by simp only [t]; push_cast; ring
  have e2 : √((t (l+1) : ℕ):ℝ) = 2 * √((t l : ℕ):ℝ) := by
    rw [e, Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e3 : 3/2 * √((t l : ℕ):ℝ) ≤ √((t (l+1) : ℕ) - (t l : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), e]
    have : (0:ℝ) ≤ (t l : ℕ) := Nat.cast_nonneg _
    linarith
  rw [e2] at h2
  have := abs_sub (walk X ω (t (l+1))) (walk X ω (t l))
  have := mul_le_mul_of_nonneg_left e3 hc
  linarith

end GrownNoise
