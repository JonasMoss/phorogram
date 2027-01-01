module

public import TameBins.FlatCompare
public import TameBins.FlatMain
import Mathlib.Tactic

/-!
# The comparison on flat intervals: the theorem

`flat_good`: off an unlikely event, a sample is good for the counting arguments of `FlatMove`.
`flat_compare`: the error is `√(n V)`. `V` is a small constant, plus a large constant times the
indicators of five unlikely events, plus small multiples of variables with bounded means.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (IsBest knots)
open OracleCount (iidLaw draw uniformLaw)
open OracleCount.CLT (winHi)

/-- An integrable variable with values ≥ 0 and mean at most `b`. -/
structure Mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ V x
  int : Integrable V μ
  le : ∫ x, V x ∂μ ≤ b

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V V' : Ω → ℝ} {b b' : ℝ}

theorem Mean.add (h : Mean μ V b) (h' : Mean μ V' b') : Mean μ (fun x => V x + V' x) (b + b') :=
  ⟨fun x => add_nonneg (h.nonneg x) (h'.nonneg x), h.int.add h'.int, by
    rw [integral_add h.int h'.int]; exact add_le_add h.le h'.le⟩

theorem Mean.smul (h : Mean μ V b) {c : ℝ} (hc : 0 ≤ c) : Mean μ (fun x => c * V x) (c * b) :=
  ⟨fun x => mul_nonneg hc (h.nonneg x), h.int.const_mul c, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.le hc⟩

theorem mean_const [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) : Mean μ (fun _ => c) c :=
  ⟨fun _ => hc, integrable_const _, by simp⟩

theorem mean_ind [IsProbabilityMeasure μ] {B : Set Ω} (hB : MeasurableSet B) (h : μ.real B ≤ b) :
    Mean μ (B.indicator fun _ => 1) b :=
  ⟨fun x => indicator_nonneg (fun _ _ => zero_le_one) x, (integrable_const _).indicator hB, by
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]; exact h⟩

end

variable {f : ℝ → ℝ} {D : Set ℝ}

/-- **Good samples.** Off an event whose indicator has a mean of at most `5 ε₁`, the deviations at the
two ends of a flat interval are small for all padded best cores, and the numbers of up-crossings are
stable. -/
theorem flat_good (hf : Shape f) (hD : IsDomain f D) {K' : ℕ} {J : Fin K' → Set ℝ} (hJ : Flats f J)
    (k : Fin K') {ε ε₁ : ℝ} (hε : 0 < ε) (hεε : ε ≤ ε₁) : ∃ K : ℕ, 0 < K ∧ ∃ η : ℝ,
      ∀ᶠ n : ℕ in atTop, ∃ I : (Fin n → ℝ) → ℝ, Mean (samples f n) I (5*ε₁) ∧
        ∀ᵐ X ∂samples f n, I X < 1 → 0 < num' (sInf (J k)) (sSup (J k)) X ∧
          Stable K η ε (smp (sInf (J k)) (sSup (J k)) X) ∧
          ∃ e : ℝ, 4*e ≤ η*√(num' (sInf (J k)) (sSup (J k)) X) ∧ ∀ s, IsBest f D X s → Padded D s →
            Small f X s (sInf (J k)) e ∧ Small f X s (sSup (J k)) e := by
  classical
  have hε₁ : 0 < ε₁ := hε.trans_le hεε
  have hden := hf.density
  have hprob := hden.prob
  have hint := hden.integrable
  obtain ⟨C₁, hC₁, E1⟩ := err_moment
  obtain ⟨cc, -, hlt, -, -⟩ := (hJ.flat k).shape hden
  obtain ⟨hp0, hp1⟩ := flat_ends hden (hJ.flat k)
  have hR (n : ℕ) := flat_restricts hden (hJ.flat k) n
  obtain ⟨edα, edβ⟩ := edges hf hD hJ k
  have hset (n : ℕ) := ae_setup hden hD (hJ.flat k) n
  have hlocα {ε ρ₀ : ℝ} := err_local (ε := ε) (ρ₀ := ρ₀) hden D (sInf (J k))
  have hlocβ {ε ρ₀ : ℝ} := err_local (ε := ε) (ρ₀ := ρ₀) hden D (sSup (J k))
  have hmany {ε : ℝ} := many_near (ε := ε) hden (sInf (J k)) (sSup (J k)) (hp1 ▸ hp0)
  set α := sInf (J k)
  set β := sSup (J k)
  set p := (law f).real (Ico α β)
  have hp : 0 < p := hp1 ▸ hp0
  obtain ⟨K, η, hK, hη, hst⟩ := tube_stable hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hst
  choose F hF1 hF2 hF3 using hN₀
  refine ⟨K, hK, η, ?_⟩
  let Q₀ : ℝ := 1 + C₁/ε₁
  have hQ₀ : 1 ≤ Q₀ := le_add_of_nonneg_right (by positivity)
  let η' : ℝ := η*√(p/2)
  have hη' : 0 < η' := by positivity
  let ω : ℝ := min ε₁ (η'/16)
  have hω : 0 < ω := by positivity
  let ρ₀ : ℝ := min 1 (η'/(16*(Q₀+1)))
  have hρ₀ : 0 < ρ₀ := by positivity
  obtain ⟨ρ₁, r1, r1', L1⟩ := hlocα hω hρ₀
  obtain ⟨ρ₂, r2, r2', L2⟩ := hlocβ hω hρ₀
  obtain ⟨κ₁, k1, M1⟩ := edα.near hint (sq_pos_of_pos r1)
  obtain ⟨κ₂, k2, M2⟩ := edβ.near hint (sq_pos_of_pos r2)
  let κ : ℝ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min k1 k2
  have hsq : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hmany hε₁, hsq.eventually_gt_atTop ((Q₀+1)/κ),
    hsq.eventually_ge_atTop (16/η'), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(N₀+1)/p)]
    with n hn2 hmany e2 e3 e4
  have hn : 0 < n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 hn1
  have hs2 : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn0.le
  have hsamp : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := E1 f D hden n hn2
  obtain ⟨B₁, b1, b1', b1''⟩ := L1 n hn
  obtain ⟨B₂, b2, b2', b2''⟩ := L2 n hn
  let G (j : ℕ) : (Fin j → ℝ) → ℝ := if h : N₀ ≤ j then (F j h).indicator fun _ => 1 else fun _ => 0
  have hG (j : ℕ) : Mean (iidLaw uniformLaw j) (G j) ε := by
    by_cases h : N₀ ≤ j
    · simp only [G, h, dite_true]; exact mean_ind (hF1 j h) (hF2 j h)
    · simp only [G, h, dite_false]; exact ⟨fun _ => le_rfl, integrable_const _, by simpa using hε.le⟩
  let G' (X : Fin n → ℝ) : ℝ := G _ (smp α β X)
  have mG : Mean (samples f n) G' ε₁ := by
    obtain ⟨h1, h2⟩ := split_integral measurableSet_Ico (hR n) (V := G) (fun j => (hG j).int)
      fun j => (hG j).le
    exact ⟨fun X => (hG _).nonneg _, h1, h2.trans hεε⟩
  let A₁ : Set (Fin n → ℝ) := {X | (num α β X : ℝ) < p/2*n}
  let A₂ : Set (Fin n → ℝ) := {X | Q₀ < q X}
  have m1 : Mean (samples f n) (A₁.indicator fun _ => 1) ε₁ := mean_ind
    (measurableSet_lt (measurable_from_top.comp (measurable_num α β)) measurable_const) hmany
  have m2 : Mean (samples f n) (A₂.indicator fun _ => 1) ε₁ := by
    refine mean_ind (measurableSet_lt measurable_const q1) ?_
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => pow_nonneg (q2 X) 32) q3
      (Q₀^32)
    have h2 : (samples f n).real A₂ ≤ (samples f n).real {X | Q₀^32 ≤ q X^32} :=
      measureReal_mono (fun X (hX : Q₀ < q X) =>
        (pow_le_pow_left₀ (by linarith) hX.le 32 : Q₀^32 ≤ q X^32)) (measure_ne_top _ _)
    have h3 : Q₀ ≤ Q₀^32 := le_self_pow₀ hQ₀ (by norm_num)
    have h4 : C₁ ≤ ε₁*Q₀ := by
      simp only [Q₀]; rw [mul_add, mul_div_cancel₀ _ hε₁.ne']; linarith
    have h5 : Q₀ * (samples f n).real A₂ ≤ Q₀ * ε₁ := by
      calc Q₀ * (samples f n).real A₂ ≤ Q₀^32 * (samples f n).real {X | Q₀^32 ≤ q X^32} := by gcongr
        _ ≤ C₁ := h1.trans q4
        _ ≤ Q₀*ε₁ := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  have m3 : Mean (samples f n) (B₁.indicator fun _ => 1) ε₁ := mean_ind b1 (b1'.trans (min_le_left _ _))
  have m4 : Mean (samples f n) (B₂.indicator fun _ => 1) ε₁ := mean_ind b2 (b2'.trans (min_le_left _ _))
  let I (X : Fin n → ℝ) : ℝ := G' X + A₁.indicator (fun _ => 1) X + A₂.indicator (fun _ => 1) X +
    B₁.indicator (fun _ => 1) X + B₂.indicator (fun _ => 1) X
  have mI : Mean (samples f n) I (ε₁+ε₁+ε₁+ε₁+ε₁) := (((mG.add m1).add m2).add m3).add m4
  refine ⟨I, ⟨mI.nonneg, mI.int, mI.le.trans (le_of_eq (by ring))⟩, ?_⟩
  obtain ⟨c₀, hset⟩ := hset n
  have hstab : ∀ᵐ X ∂samples f n, N₀ ≤ num' α β X → G' X < 1 → Stable K η ε (smp α β X) :=
    split_ae measurableSet_Ico (hR n) (p := fun j Y => N₀ ≤ j → G j Y < 1 → Stable K η ε Y)
      fun j _ => by
        by_cases h : N₀ ≤ j
        · filter_upwards [hF3 j h] with Y hY _ hg
          refine hY fun hYF => ?_
          simp only [G, h, dite_true, indicator_of_mem hYF, lt_irrefl] at hg
        · exact ae_of_all _ fun Y h' => absurd h' h
  filter_upwards [hset, hstab, q5, b1'', b2''] with X x1 x3 x5 x6 x7 hI1
  have hαD : α ∈ D := x1.sub ⟨le_rfl, hlt.le⟩
  have hβD : β ∈ D := x1.sub ⟨hlt.le, le_rfl⟩
  set S := √n * q X + 1
  have hS0 : 0 ≤ S := by have := q2 X; positivity
  have i1 : 0 ≤ A₁.indicator (fun _ => (1:ℝ)) X := m1.nonneg X
  have i2 : 0 ≤ A₂.indicator (fun _ => (1:ℝ)) X := m2.nonneg X
  have i3 : 0 ≤ B₁.indicator (fun _ => (1:ℝ)) X := m3.nonneg X
  have i4 : 0 ≤ B₂.indicator (fun _ => (1:ℝ)) X := m4.nonneg X
  have i5 := mG.nonneg X
  simp only [I] at hI1
  have out {A : Set (Fin n → ℝ)} (h : A.indicator (fun _ => (1:ℝ)) X < 1) : X ∉ A := fun hA => by
    rw [indicator_of_mem hA] at h; exact lt_irrefl _ h
  have g1 : p/2*n ≤ num' α β X := not_lt.1 (out (A := A₁) (by linarith))
  have g2 : q X ≤ Q₀ := not_lt.1 (out (A := A₂) (by linarith))
  have g3 := x6 (out (by linarith))
  have g4 := x7 (out (by linarith))
  have g5 : (N₀:ℝ) + 1 ≤ num' α β X := by
    rw [div_le_iff₀ hp] at e4; linarith
  have g6 : N₀ ≤ num' α β X := by exact_mod_cast (by linarith : (N₀:ℝ) ≤ num' α β X)
  have g7 : 0 < num' α β X := by
    have : (0:ℝ) < num' α β X := by
      have : (0:ℝ) ≤ N₀ := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hSQ : S ≤ √n * (Q₀+1) := by
    have := mul_le_mul_of_nonneg_left g2 hs.le
    simp only [S]; linarith
  have hSκ : S < κ*n := by
    rw [div_lt_iff₀ hκ] at e2
    calc S ≤ √n*(Q₀+1) := hSQ
      _ < √n*(√n*κ) := by gcongr
      _ = κ*n := by rw [← mul_assoc, hs2, mul_comm]
  let e : ℝ := ω*√n + 1 + ρ₀*S
  have hω0 : 0 ≤ ω*√n + 1 := by positivity
  have he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e := by
    intro s h hP
    have t1 := small_near g3 x5 hS0 hω0 r1 (r1'.trans (min_le_left _ _)) hαD h
      (M1 n X S s hn hS0 x5 (hSκ.trans_le (by gcongr; exact min_le_left _ _)) h hP)
    have t2 := small_near g4 x5 hS0 hω0 r2 (r2'.trans (min_le_left _ _)) hβD h
      (M2 n X S s hn hS0 x5 (hSκ.trans_le (by gcongr; exact min_le_right _ _)) h hP)
    have z1 : ω*√n + 1 + ρ₁*S ≤ e := by simp only [e]; gcongr
    have z2 : ω*√n + 1 + ρ₂*S ≤ e := by simp only [e]; gcongr
    exact ⟨⟨t1.1.trans z1, fun u v h1 h2 h3 => (t1.2 u v h1 h2 h3).trans z1⟩,
      ⟨t2.1.trans z2, fun u v h1 h2 h3 => (t2.2 u v h1 h2 h3).trans z2⟩⟩
  refine ⟨g7, x3 g6 (by linarith), e, ?_, he⟩
  have y1 : ω*√n ≤ η'/16*√n := by gcongr; exact min_le_right _ _
  have y2 : ρ₀*S ≤ η'/16*√n := by
    calc ρ₀*S ≤ η'/(16*(Q₀+1)) * (√n*(Q₀+1)) := by gcongr; exact min_le_right _ _
      _ = η'/16*√n := by field_simp
  have y3 : 1 ≤ η'/16*√n := by
    rw [div_le_iff₀ hη'] at e3; linarith
  have y4 : η'*√n ≤ η*√(num' α β X) := by
    simp only [η']
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    gcongr
  simp only [e]
  have : 0 ≤ η'*√n := by positivity
  linarith

theorem flat_compare : Rest.FlatCompare := by
  intro f D hf hD K' J hJ k δ hδ
  classical
  have hden := hf.density
  have hprob := hden.prob
  have hint := hden.integrable
  obtain ⟨C₁, hC₁, E1⟩ := err_moment
  obtain ⟨C₂, hC₂, T1⟩ := tube_all
  obtain ⟨cc, -, hlt, hE, -⟩ := (hJ.flat k).shape hden
  have hR (n : ℕ) := flat_restricts hden (hJ.flat k) n
  have hset (n : ℕ) := ae_setup hden hD (hJ.flat k) n
  have hhi (n : ℕ) (hn : 0 < n) := flat_hi hden (hJ.flat k) hn
  set α := sInf (J k)
  set β := sSup (J k)
  -- the constants
  let Q : ℝ := 18^12*(1+C₁)
  let θ : ℝ := δ/(4*(C₂+Q+1))
  have hθ : 0 < θ := by positivity
  let c : ℝ := 18 + 1/(4*θ^3)
  have hc : 0 < c := by positivity
  let ε₁ : ℝ := δ/(20*c)
  have hε₁ : 0 < ε₁ := by positivity
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  let ε : ℝ := min ε₁ (√δ/12)
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK, η, hgood⟩ := flat_good hf hD hJ k hε (min_le_left ε₁ (√δ/12))
  have hsq : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hgood, hsq.eventually_ge_atTop (4*(K+4)/√δ)]
    with n hn2 ⟨I, mI, hI⟩ e1
  have hn : 0 < n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 hn1
  have hs2 : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn0.le
  have hsamp : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := E1 f D hden n hn2
  obtain ⟨W, w1, w2⟩ := T1 n hn
  -- the parts of the error
  let W' (X : Fin n → ℝ) : ℝ := W _ (smp α β X)
  have mW : Mean (samples f n) W' C₂ := by
    obtain ⟨h1, h2⟩ := split_integral measurableSet_Ico (hR n) (V := W) (fun j => (w1 j).2.2.1)
      fun j => (w1 j).2.2.2
    exact ⟨fun X => (w1 _).2.1 _, h1, h2⟩
  have mq : Mean (samples f n) (fun X => 18^12*(1+q X^32)) Q := by
    have h : Mean (samples f n) (fun X => q X^32) C₁ := ⟨fun X => pow_nonneg (q2 X) 32, q3, q4⟩
    exact ((mean_const zero_le_one).add h).smul (by positivity)
  let V (X : Fin n → ℝ) : ℝ := δ/4 + c * I X + θ * (W' X + 18^12*(1+q X^32))
  have mV : Mean (samples f n) V δ := by
    have h := ((mean_const (μ := samples f n) (by positivity : 0 ≤ δ/4)).add (mI.smul hc.le)).add
      ((mW.add mq).smul hθ.le)
    refine ⟨h.nonneg, h.int, h.le.trans ?_⟩
    have h1 : c*(5*ε₁) = δ/4 := by simp only [ε₁]; field_simp; ring
    have h2 : θ*(C₂+Q) ≤ δ/4 := by
      have : 0 ≤ C₂+Q := by positivity
      simp only [θ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [h1]; linarith
  have hsqV (X) : √(n*V X)^2 = n*V X := Real.sq_sqrt (mul_nonneg hn0.le (mV.nonneg X))
  refine ⟨fun X => √(n*V X), ?_, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact (mV.int.const_mul _).aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
    · simpa only [hsqV] using mV.int.const_mul (n:ℝ)
  · simp only [hsqV]
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right mV.le hn0.le
  obtain ⟨c₀, hset⟩ := hset n
  have hnice : ∀ᵐ X ∂samples f n, Nice (smp α β X) :=
    split_ae measurableSet_Ico (hR n) (p := fun _ Y => Nice Y) fun j _ => ae_nice j
  have htube : ∀ᵐ X ∂samples f n, ∀ r d R : ℝ, 1 ≤ R → |r| ≤ R*√n → |r+d-num' α β X| ≤ R*√n →
      (ups (line r d) (smp α β X) (Ioc 0 1) : ℝ)^4 ≤ (2*R)^5 * n^2 * W' X :=
    split_ae measurableSet_Ico (hR n) (p := fun j Y => ∀ r d R : ℝ, 1 ≤ R → |r| ≤ R*√n →
      |r+d-j| ≤ R*√n → (ups (line r d) Y (Ioc 0 1) : ℝ)^4 ≤ (2*R)^5 * n^2 * W j Y) w2
  filter_upwards [hset, hnice, hI, htube, q5, hhi n hn] with X x1 x2 x3 x4 x5 x8 s hbest
  have hIcc : Icc α β ⊆ D := x1.sub
  have hαD : α ∈ D := hIcc ⟨le_rfl, hlt.le⟩
  have hβD : β ∈ D := hIcc ⟨hlt.le, le_rfl⟩
  have hflat : (onFlat winHi f (J k) n (draw n X) : ℝ) = meetNo (smp α β X) := by rw [x8]; rfl
  rw [hflat, hE]
  obtain ⟨s₀, f1, f2, f3⟩ := few_flat hn x1 hbest
  -- it is enough to have both bounds
  suffices h : (Rest.inside (Icc α β) s : ℝ) ≤ meetNo (smp α β X) + √(n*V X) ∧
      ∃ s', IsBest f D X s' ∧ (∀ z ∈ s, z ∈ s') ∧ (∀ z ∈ s', z ∉ s → z.1 ∈ Ioo α β) ∧
        meetNo (smp α β X) - √(n*V X) ≤ Rest.inside (Icc α β) s' from ⟨h.1, h.2, s₀, f1, f2, f3⟩
  set S := √n * q X + 1
  have hS0 : 0 ≤ S := by have := q2 X; positivity
  have hI0 := mI.nonneg X
  have hW0 := mW.nonneg X
  by_cases hbad : 1 ≤ I X
  · -- a sample that is not good
    have he : ∀ s, IsBest f D X s → Padded D s → Small f X s α S ∧ Small f X s β S := fun s h _ =>
      ⟨small_all x5 hS0 hαD h, small_all x5 hS0 hβD h⟩
    have hq0 := q2 X
    obtain ⟨u1, u2⟩ := all_bound hint hn hD.closed x1 x2 he (R := 5+4*q X) (W := W' X) (θ := θ)
      (by linarith) (by simp only [S]; nlinarith) hW0 hθ x4
    have hV : √(n * (θ*W' X + θ*(2*(5+4*q X))^12 + (18 + 1/(4*θ^3)))) ≤ √(n*V X) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hn0.le)
      have h1 : θ*(2*(5+4*q X))^12 ≤ θ*(18^12*(1+q X^32)) :=
        mul_le_mul_of_nonneg_left (pow_twelve hq0) hθ.le
      have h2 : c*1 ≤ c*I X := mul_le_mul_of_nonneg_left hbad hc.le
      simp only [V]; simp only [c] at h2 ⊢
      linarith
    refine ⟨?_, s, hbest, fun _ => id, fun z h h' => absurd h h', ?_⟩
    · have := u1 s hbest
      have : (0:ℝ) ≤ meetNo (smp α β X) := Nat.cast_nonneg _
      linarith
    · have : (0:ℝ) ≤ Rest.inside (Icc α β) s := Nat.cast_nonneg _
      linarith
  -- a good sample
  obtain ⟨g7, hT, e, heη, he⟩ := x3 (not_le.1 hbad)
  have hskn : √(num' α β X : ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast num_le α β X)
  have hVn : √δ/2*√n ≤ √(n*V X) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : δ/4 ≤ V X := by
      have := mul_nonneg hc.le hI0
      have := mul_nonneg hθ.le ((mW.add mq).nonneg X)
      simp only [V]; linarith
    calc (√δ/2*√n)^2 = (√δ)^2/4*(√n*√n) := by ring
      _ = n*(δ/4) := by rw [Real.sq_sqrt hδ.le, hs2]; ring
      _ ≤ n*V X := by gcongr
  have hKn : (K:ℝ)+4 ≤ √δ/4*√n := by
    rw [div_le_iff₀ hsδ] at e1; linarith
  have hεn : 3*ε*√(num' α β X) ≤ √δ/4*√n := by
    have : ε ≤ √δ/12 := min_le_right _ _
    calc 3*ε*√(num' α β X) ≤ 3*(√δ/12)*√n := by gcongr
      _ = _ := by ring
  have hε0 : 0 ≤ ε*√(num' α β X) := by positivity
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · have := good_upper hint hn hD.closed x1 x2 he hK hε.le hT heη g7 hbest
    linarith
  · obtain ⟨s', v1, v2, v3, v4⟩ := inside_ge hint hn hD.closed x1 x2 he hK hε.le hT heη hbest
    refine ⟨s', v1, v2, v3, ?_⟩
    have h3 : (meetNo (smp α β X) : ℝ) ≤ ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) + 3 := by
      exact_mod_cast meet_le x2
    linarith

end TameBins.FlatPiece
