module

public import PhiFinite.TiesPath
public import PhiFinite.SlopesMean
public import PhiFinite.LongBin
public import PhiFinite.ClusterBad
import Mathlib.Tactic

/-! # Ties are rare

Stage 9, part D, 9.8 in `oracle/notes/phi-law-finite.md`. `ties_mean` is the mean of `ties_bound`.
The order of the choices in `ties_rare` is t, γ, N, a, ε, δ, L. A block has 2a² intervals of H
cells, and the pins are flat up to 2aH cells. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

/-- The number of the events of a family that happen. -/
theorem count_mean {A : ℕ → Set (ℕ → ℝ)} {q : ℝ} {J : ℕ} (hm : ∀ i, MeasurableSet (A i))
    (hq : ∀ i, gaussLaw.real (A i) ≤ q) :
    Integrable (fun g => ∑ i ∈ Finset.range J, (A i).indicator (1 : (ℕ → ℝ) → ℝ) g) gaussLaw ∧
    ∫ g, ∑ i ∈ Finset.range J, (A i).indicator (1 : (ℕ → ℝ) → ℝ) g ∂gaussLaw ≤ J*q := by
  have hi (i : ℕ) : Integrable ((A i).indicator (1 : (ℕ → ℝ) → ℝ)) gaussLaw :=
    (integrable_const (1:ℝ)).indicator (hm i)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  calc _ ≤ ∑ _i ∈ Finset.range J, q := Finset.sum_le_sum fun i _ => by
        rw [integral_indicator_one (hm i)]; exact hq i
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The mean of `ties_bound`.** -/
theorem ties_mean : ∃ C : ℝ, 0 < C ∧ ∀ (δ e γ t σ' q p : ℝ) (G Λ N H b z M : ℕ) (S : Set ℕ)
    (A : ℕ → Set (ℕ → ℝ)), 0 < δ → δ ≤ 1/128 → 0 < e → e ≤ 1 → 0 < γ → γ ≤ 1/64 →
    γ/2 ≤ G*δ → G*δ ≤ γ → 2*G ≤ Λ → 2*Λ*(4*δ^2/γ^2 + 2*(δ*√δ)) ≤ γ/2 → 0 < N → Even Λ →
    0 < H → H*δ ≤ 1 → 0 < b → Even b → 2*z ≤ b → 2*N*Λ = z*H → (∀ k ∈ S, Odd k) → Even M →
    0 < M → 0 < t → t ≤ 1 → 0 < σ' → (∀ c, gaussLaw.real (NoPin δ γ Λ N c) ≤ q) →
    (∀ i, MeasurableSet (A i)) → (∀ i, gaussLaw.real (A i) ≤ p) →
    (∀ g, ∀ i < M/H/b, g ∉ A i → ∀ Q : Finset ℕ, Part Q M → (∀ k ∈ Q, k ∉ S) →
      chainCost δ e g Q ≤ cost δ e S M g + 1 → NoLong δ Λ (b*H) Q i) →
    ∫⁻ g, (∑ k ∈ Finset.range (M/H), {g | Tied δ e S M H γ σ' g k}.indicator 1 g : ℝ≥0∞)
      ∂gaussLaw ≤ ENNReal.ofReal (
      ((M/H/b : ℕ) * (b * (C*t^2)) + b * (2*(∫ g, cost δ e S M g ∂gaussLaw -
        ∫ g, best (cst δ (path δ g)) 0 M ∂gaussLaw) + 40*γ*(M/H/b : ℕ))) / (2*t*(σ'*(H*δ))) +
      (b + 2*z*(M/H/b : ℕ) + b*((M/H/b : ℕ)*q + (M/H/b : ℕ)*q + (M/H/b : ℕ)*p))) := by
  classical
  obtain ⟨C, hC, hsec⟩ := second_sum
  refine ⟨C, hC, fun δ e γ t σ' q p G Λ N H b z M S A hδ hδ1 he he1 hγ hγ1 hG hG1 hGΛ hκ hN hΛ hH hr
    hb hbe hz hZ hS hM hM0 ht ht1 hσ hq hAm hAp hA => ?_⟩
  obtain ⟨iS, eS⟩ := hsec δ γ t Λ N H b z M hδ (by linarith) hH hr ht ht1 hN hz hZ
  obtain ⟨i1, e1⟩ := noPin_mean hq (M/H/b) fun i => i*(b*H)
  obtain ⟨i2, e2⟩ := noPin_mean hq (M/H/b) fun i => i*(b*H)+(b*H-z*H)
  obtain ⟨i3, e3⟩ := count_mean (J := M/H/b) hAm hAp
  have iB := best_cst_integrable hδ 0 M
  have iV : Integrable (fun g => cost δ e S M g) gaussLaw := chain_integrable δ e hδ he S M
  have hH' : (0:ℝ) < H := Nat.cast_pos.2 hH
  have hbd (g : ℕ → ℝ) := ties_bound (e := e) hδ hδ1 he he1 hγ hγ1 hG hG1 hGΛ hκ hN hΛ hH hb hbe hz
    hZ hS hM hM0 ht hσ g A (hA g)
  obtain ⟨s, hs⟩ : ∃ s, s = 2*t*(σ'*(H*δ)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hs]
  simp only [← hs] at hbd
  set J := M/H/b
  set X : (ℕ → ℝ) → ℝ := fun g => ∑ i ∈ Finset.range J, ∑ k ∈ blockCore b z i,
      second δ (path δ g) t (k*H) H (pinL δ γ Λ N (b*H) g i) (pinR δ γ Λ N (b*H) (z*H) g i)
  set n1 : (ℕ → ℝ) → ℝ := fun g =>
    ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*(b*H))).indicator (1 : (ℕ → ℝ) → ℝ) g
  set n2 : (ℕ → ℝ) → ℝ := fun g =>
    ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*(b*H)+(b*H-z*H))).indicator (1 : (ℕ → ℝ) → ℝ) g
  set n3 : (ℕ → ℝ) → ℝ := fun g => ∑ i ∈ Finset.range J, (A i).indicator (1 : (ℕ → ℝ) → ℝ) g
  set V : (ℕ → ℝ) → ℝ := fun g => cost δ e S M g
  set F : (ℕ → ℝ) → ℝ := fun g => best (cst δ (path δ g)) 0 M
  let Φ (g : ℕ → ℝ) : ℝ := (X g + b * (2*(V g - F g) + 40*γ*J)) / s +
    (b + 2*z*J + b*(n1 g + n2 g + n3 g))
  have hbd' (g : ℕ → ℝ) : ∑ k ∈ Finset.range (M/H),
      {g | Tied δ e S M H γ σ' g k}.indicator (1 : (ℕ → ℝ) → ℝ) g ≤ Φ g := hbd g
  have j1 : Integrable (fun g => V g - F g) gaussLaw := iV.sub iB
  have j2 : Integrable (fun g => 2*(V g - F g) + 40*γ*J) gaussLaw :=
    (j1.const_mul 2).add (integrable_const _)
  have j3 : Integrable (fun g => X g + b * (2*(V g - F g) + 40*γ*J)) gaussLaw :=
    iS.add (j2.const_mul _)
  have j4 : Integrable (fun g => n1 g + n2 g + n3 g) gaussLaw := (i1.add i2).add i3
  have j5 : Integrable (fun g => b + 2*z*J + b*(n1 g + n2 g + n3 g)) gaussLaw :=
    (integrable_const _).add (j4.const_mul _)
  have hΦ : Integrable Φ gaussLaw := (j3.div_const s).add j5
  have eΦ : ∫ g, Φ g ∂gaussLaw = (∫ g, X g ∂gaussLaw + b * (2*(∫ g, V g ∂gaussLaw -
      ∫ g, F g ∂gaussLaw) + 40*γ*J)) / s + (b + 2*z*J + b*(∫ g, n1 g ∂gaussLaw +
      ∫ g, n2 g ∂gaussLaw + ∫ g, n3 g ∂gaussLaw)) := by
    have a1 := integral_add (j3.div_const s) j5
    have a2 := integral_add iS (j2.const_mul (b:ℝ))
    have a3 := integral_add (j1.const_mul 2) (integrable_const (μ := gaussLaw) (40*γ*J))
    have a4 := integral_sub iV iB
    have a5 := integral_add (integrable_const (μ := gaussLaw) ((b:ℝ) + 2*z*J))
      (j4.const_mul (b:ℝ))
    have a6 := integral_add (i1.add i2) i3
    have a7 := integral_add i1 i2
    simp only [Pi.add_apply, integral_div, integral_const_mul, integral_const, probReal_univ,
      one_smul] at a1 a2 a3 a4 a5 a6 a7
    rw [a1, a2, a3, a4, a5, a6, a7]
  have pos (g : ℕ → ℝ) (k : ℕ) :
      0 ≤ {g | Tied δ e S M H γ σ' g k}.indicator (1 : (ℕ → ℝ) → ℝ) g :=
    indicator_nonneg (fun _ _ => zero_le_one) g
  have h0 (g : ℕ → ℝ) : 0 ≤ Φ g := (Finset.sum_nonneg fun k _ => pos g k).trans (hbd' g)
  have le (g : ℕ → ℝ) : (∑ k ∈ Finset.range (M/H),
      {g | Tied δ e S M H γ σ' g k}.indicator 1 g : ℝ≥0∞) ≤ ENNReal.ofReal (Φ g) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hbd' g))
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => pos g k]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : g ∈ {g | Tied δ e S M H γ σ' g k}
    · rw [indicator_of_mem h, indicator_of_mem h]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  refine (lintegral_mono le).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hΦ (ae_of_all _ h0), eΦ]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

/-- The seven terms of `ties_mean`. Here h = Hδ, j is the number of the blocks and l the length. -/
theorem seven_terms {C t γ q p ε σ' y r h j l a N D : ℝ} (hC : 0 < C) (ht : 0 < t) (hγ : 0 < γ)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hσ : 0 < σ') (hy : 0 < y) (hr : 0 < r)
    (hh : r/2 ≤ h) (hj : 0 ≤ j) (hl : 0 ≤ l) (ha : 1 ≤ a) (hN : 0 < N) (hjl : j*(2*a^2*h) ≤ l)
    (hD : D ≤ ε*l) (c1 : 16*C*t ≤ y*σ'*r^2) (c2 : 32*a^2*ε ≤ y*t*σ'*r)
    (c3 : 640*γ ≤ y*t*σ'*r^2) (c4 : 16*a^2 ≤ y*l) (c5 : 64*N ≤ y*r*a) (c6 : 32*q ≤ y*r)
    (c7 : 16*p ≤ y*r) :
    (j*(2*a^2*(C*t^2)) + 2*a^2*(2*D + 40*γ*j))/(2*t*(σ'*h)) +
      (2*a^2 + 2*(4*N*a)*j + 2*a^2*(j*q + j*q + j*p)) ≤ y*l := by
  have h0 : 0 < h := by linarith
  have ha0 : 0 < a := by linarith
  -- the number of the intervals in the blocks
  have hjb : j*(2*a^2)*r ≤ 2*l := by
    have : j*(2*a^2)*(r/2) ≤ j*(2*a^2)*h := by gcongr
    linarith
  have t1 : j*(2*a^2*(C*t^2))/(2*t*(σ'*h)) ≤ y*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : j*(2*a^2)*r*(16*C*t) ≤ 2*l*(y*σ'*r^2) := by gcongr
    have h2 : 2*l*(y*σ'*r^2) ≤ 2*l*(y*σ'*(r*(2*h))) := by
      have : r^2 ≤ r*(2*h) := by nlinarith
      gcongr
    have h3 : r*t*(j*(2*a^2*(C*t^2))) ≤ r*t*(y*l/8*(2*t*(σ'*h))) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ t^2/16 by positivity)
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have t2 : 2*a^2*(2*D)/(2*t*(σ'*h)) ≤ y*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2*a^2*(2*D) ≤ 2*a^2*(2*(ε*l)) := by gcongr
    have h2 : 32*a^2*ε*l ≤ y*t*σ'*r*l := by gcongr
    have h3 : y*t*σ'*l*r ≤ y*t*σ'*l*(2*h) := by gcongr; linarith
    linarith
  have t3 : 2*a^2*(40*γ*j)/(2*t*(σ'*h)) ≤ y*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : j*(2*a^2)*r*(640*γ) ≤ 2*l*(y*t*σ'*r^2) := by gcongr
    have h2 : 2*l*(y*t*σ'*r^2) ≤ 2*l*(y*t*σ'*(r*(2*h))) := by
      have : r^2 ≤ r*(2*h) := by nlinarith
      gcongr
    have h3 : r*(2*a^2*(40*γ*j)) ≤ r*(y*l/8*(2*t*(σ'*h))) := by linarith
    exact le_of_mul_le_mul_left h3 hr
  have t4 : 2*a^2 ≤ y*l/8 := by linarith
  have t5 : 2*(4*N*a)*j ≤ y*l/8 := by
    have h1 : j*(2*a^2)*r*(64*N) ≤ 2*l*(64*N) := by gcongr
    have h2 : 2*l*(64*N) ≤ 2*l*(y*r*a) := by gcongr
    have h3 : r*a*(2*(4*N*a)*j) ≤ r*a*(y*l/8) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have t6 : 2*a^2*(j*q + j*q) ≤ y*l/8 := by
    have h1 : j*(2*a^2)*r*(32*q) ≤ 2*l*(y*r) := by gcongr
    have h3 : r*(2*a^2*(j*q + j*q)) ≤ r*(y*l/8) := by linarith
    exact le_of_mul_le_mul_left h3 hr
  have t7 : 2*a^2*(j*p) ≤ y*l/8 := by
    have h1 : j*(2*a^2)*r*(16*p) ≤ 2*l*(y*r) := by gcongr
    have h3 : r*(2*a^2*(j*p)) ≤ r*(y*l/8) := by linarith
    exact le_of_mul_le_mul_left h3 hr
  have e : (j*(2*a^2*(C*t^2)) + 2*a^2*(2*D + 40*γ*j))/(2*t*(σ'*h)) =
      j*(2*a^2*(C*t^2))/(2*t*(σ'*h)) + 2*a^2*(2*D)/(2*t*(σ'*h)) +
        2*a^2*(40*γ*j)/(2*t*(σ'*h)) := by ring
  have hyl : 0 ≤ y*l := by positivity
  rw [e]
  linarith

/-- Outside of a small event no nearly optimal chain has a long bin that meets a given block. The
event does not depend on S. -/
theorem long_event : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (δ : ℝ) (Λ B M : ℕ), K ≤ Λ*δ/2 → 4 ≤ Λ*δ/2 →
    0 < δ → δ ≤ 1/K → δ ≤ 1/64 → Even M → ∃ A : ℕ → Set (ℕ → ℝ), (∀ i, MeasurableSet (A i)) ∧
      (∀ i, gaussLaw.real (A i) ≤ (B*δ+2) * (K * Real.exp (-c * (Λ*δ/2)^3))) ∧
      ∀ (e : ℝ) (S : Set ℕ) (g : ℕ → ℝ) (i : ℕ), 0 < e → e ≤ 1 → (∀ k ∈ S, Odd k) →
        (i+1)*B ≤ M → g ∉ A i → ∀ Q : Finset ℕ, Part Q M → (∀ k ∈ Q, k ∉ S) →
          chainCost δ e g Q ≤ cost δ e S M g + 1 → NoLong δ Λ B Q i := by
  obtain ⟨K, c, hK, hc, hlong⟩ := long_bin
  refine ⟨K, c, hK, hc, fun δ Λ B M hΛ hΛ4 hδ hδK hδ1 hM => ?_⟩
  choose E hEm hEp hE using fun v : ℕ => hlong (Λ*δ/2) δ M v hΛ hδ hδK hM
  let T := ⌊B*δ⌋₊ + 2
  have hT : (T:ℝ) ≤ B*δ + 2 := by
    have := Nat.floor_le (show 0 ≤ B*δ by positivity)
    simp only [T]; push_cast; linarith
  refine ⟨fun i => ⋃ v ∈ Finset.range T, E (⌊δ*(i*B : ℕ)⌋₊ + v), fun i =>
    Finset.measurableSet_biUnion _ fun v _ => hEm _, fun i => ?_,
    fun e S g i he he1 hS hi hg Q hQ hQS hc x hx hx' => ?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun v _ => hEp _).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  · have h1 : ⌊δ*(i*B : ℕ)⌋₊ ≤ ⌊δ*x⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hx) hδ.le)
    have f1 : (⌊δ*x⌋₊ : ℝ) ≤ δ*x := Nat.floor_le (by positivity)
    have f2 : δ*x < ⌊δ*x⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊δ*x⌋₊ < ⌊δ*(i*B : ℕ)⌋₊ + T := by
      have a1 : δ*(i*B : ℕ) < ⌊δ*(i*B : ℕ)⌋₊ + 1 := Nat.lt_floor_add_one _
      have a2 : B*δ < ⌊B*δ⌋₊ + 1 := Nat.lt_floor_add_one _
      have a3 : (x:ℝ) ≤ (i*B : ℕ) + B := by
        rw [Nat.add_mul, one_mul] at hx'
        exact_mod_cast hx'.le
      have a4 := mul_le_mul_of_nonneg_left a3 hδ.le
      have a5 : ((⌊δ*x⌋₊ : ℕ) : ℝ) < ((⌊δ*(i*B : ℕ)⌋₊ + T : ℕ) : ℝ) := by
        simp only [T]; push_cast at a1 a4 ⊢; linarith
      exact_mod_cast a5
    have hgE : g ∉ E ⌊δ*x⌋₊ := fun h => hg <| mem_iUnion₂.2
      ⟨⌊δ*x⌋₊ - ⌊δ*(i*B : ℕ)⌋₊, Finset.mem_range.2 (by omega), by rwa [Nat.add_sub_cancel' h1]⟩
    refine long_none (n := ⌊δ*x⌋₊) hδ hδ1 he he1 hΛ4 hS
      (hE ⌊δ*x⌋₊ g hgE (path δ g) fun k _ => ?_) hQ hQS hc (hx'.trans_le hi) f1 f2.le
    have : path δ g k = √δ * MeshExcess.psum g k := rfl
    rw [this, sub_self, abs_zero]; norm_num

/-- **Ties are rare.** Both chains belong to the same S. No windows occur. -/
theorem ties_rare : ∀ e r σ' y : ℝ, 0 < e → e ≤ 1 → 0 < r → r ≤ 1 → 0 < σ' → 0 < y →
    ∃ γ δ₀ : ℝ, 0 < γ ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ L : ℝ, ∀ (M H : ℕ) (S : Set ℕ),
      Even M → L ≤ δ*M → r/2 ≤ H*δ → H*δ ≤ r → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (∑ k ∈ Finset.range (M/H), {g | Tied δ e S M H γ σ' g k}.indicator 1 g : ℝ≥0∞)
          ∂gaussLaw ≤ ENNReal.ofReal (y * (δ*M)) := by
  intro e r σ' y he he1 hr hr1 hσ hy
  obtain ⟨C, hC, hmean⟩ := ties_mean
  obtain ⟨K, c, hK, hc, hlong⟩ := long_event
  -- the constants
  obtain ⟨t, ht, ht1, c1⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ 16*C*t ≤ y*σ'*r^2 := by
    refine ⟨min 1 (y*σ'*r^2/(16*C)), by positivity, min_le_left _ _, ?_⟩
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (y*σ'*r^2/(16*C)))
    linarith
  obtain ⟨γ, hγ, hγ1, c3⟩ : ∃ γ, 0 < γ ∧ γ ≤ 1/64 ∧ 640*γ ≤ y*t*σ'*r^2 := by
    refine ⟨min (1/64) (y*t*σ'*r^2/640), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1/64) (y*t*σ'*r^2/640)
    linarith
  obtain ⟨p, δ₁, hp, hδ₁, -, hflat⟩ := flat_prob hγ hγ1
  have hp1 : p ≤ 1 := (hflat δ₁ hδ₁ le_rfl 0 0 le_rfl).trans measureReal_le_one
  obtain ⟨N, hN, c6⟩ : ∃ N : ℕ, 0 < N ∧ 32*(1-p)^N ≤ y*r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < y*r/32 by positivity)
      (show 1-p < 1 by linarith)
    refine ⟨n+1, n.succ_pos, ?_⟩
    have : (1-p)^(n+1) ≤ (1-p)^n :=
      pow_le_pow_of_le_one (by linarith) (by linarith) n.le_succ
    linarith
  obtain ⟨a, ha⟩ := exists_nat_ge
    (1 + 2*(K+4)/r + 4*N + 64*N/(y*r) + 8192*K/(c^2*r^7*y))
  have q1 : 0 < 2*(K+4)/r := by positivity
  have q2 : (0:ℝ) ≤ 64*N/(y*r) := by positivity
  have q3 : 0 ≤ 8192*K/(c^2*r^7*y) := by positivity
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha1 : (1:ℝ) ≤ a := by linarith
  have har : K + 4 ≤ a*(r/2) := by
    have : 2*(K+4)/r ≤ a := by linarith
    rw [div_le_iff₀ hr] at this
    linarith
  have haN : 4*N ≤ a := by
    have : (4*N : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have c5 : 64*N ≤ y*r*a := by
    have : 64*N/(y*r) ≤ a := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have c8 : 8192*K ≤ c^2*r^7*y*a := by
    have : 8192*K/(c^2*r^7*y) ≤ a := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have ha0' : (0:ℝ) < a := by linarith
  have ha0 : 0 < a := by exact_mod_cast ha0'
  obtain ⟨ε, hε, c2⟩ : ∃ ε, 0 < ε ∧ 32*(a:ℝ)^2*ε ≤ y*t*σ'*r :=
    ⟨y*t*σ'*r/(32*a^2), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨δ₂, hδ₂, hchain⟩ := chain_mean e ε he he1 hε
  refine ⟨γ, min (min δ₁ δ₂) (min (min (1/128) (γ/2)) (min (1/K) (min (γ^3/(64*a))
    ((γ/(32*a))^2)))), hγ, by positivity, fun δ hδ hδ0 => ?_⟩
  have d1 := (hδ0.trans (min_le_left _ _)).trans (min_le_left _ _)
  have d2 := (hδ0.trans (min_le_left _ _)).trans (min_le_right _ _)
  have d3 := hδ0.trans (min_le_right _ _)
  have d4 := (d3.trans (min_le_left _ _)).trans (min_le_left _ _)
  have d5 := (d3.trans (min_le_left _ _)).trans (min_le_right _ _)
  have d6 := d3.trans (min_le_right _ _)
  have d7 := d6.trans (min_le_left _ _)
  have d8 := (d6.trans (min_le_right _ _)).trans (min_le_left _ _)
  have d9 := (d6.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨L, hL⟩ := hchain δ hδ d2
  refine ⟨max L (16*a^2/y), fun M H S hM hLM hh hh1 hS => ?_⟩
  have l1 := (le_max_left _ _).trans hLM
  have l2 := (le_max_right _ _).trans hLM
  have hh0 : 0 < H*δ := by linarith
  have hH : 0 < H := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hh0; exact hh0.false
  have c4 : 16*(a:ℝ)^2 ≤ y*(δ*M) := by
    rw [div_le_iff₀ hy] at l2; linarith
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, mul_zero, mul_zero] at c4
    have : 0 < 16*(a:ℝ)^2 := by positivity
    linarith
  -- the guard
  obtain ⟨G, hGe⟩ : ∃ G, G = ⌊γ/δ⌋₊ := ⟨_, rfl⟩
  have hG1 : G*δ ≤ γ := by
    have : (G:ℝ) ≤ γ/δ := by rw [hGe]; exact Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hδ] at this
  have hG : γ/2 ≤ G*δ := by
    have : γ/δ < G + 1 := by rw [hGe]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hah : a*(r/2) ≤ a*(H*δ) := by gcongr
  have hah1 : a*(H*δ) ≤ a := mul_le_of_le_one_right ha0'.le (hh1.trans hr1)
  have hGΛ : 2*G ≤ 2*(a*H) := by
    have h1 : (G:ℝ)*δ ≤ (a*H : ℕ)*δ := by push_cast; linarith
    have h2 : (G:ℝ) ≤ (a*H : ℕ) := le_of_mul_le_mul_right h1 hδ
    have h3 : G ≤ a*H := by exact_mod_cast h2
    omega
  have eΛ : ((2*(a*H) : ℕ):ℝ)*δ/2 = a*(H*δ) := by push_cast; ring
  -- penalty and tax of the new bins
  have hκ : 2*((2*(a*H) : ℕ):ℝ)*(4*δ^2/γ^2 + 2*(δ*√δ)) ≤ γ/2 := by
    have h1 : √δ ≤ γ/(32*a) := Real.sqrt_le_iff.2 ⟨by positivity, d9⟩
    rw [le_div_iff₀ (by positivity)] at d8
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 4*(a:ℝ)*(4*δ/γ^2) ≤ γ/4 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have e1 : 2*((2*(a*H) : ℕ):ℝ)*(4*δ^2/γ^2 + 2*(δ*√δ)) =
        4*(a*(H*δ))*(4*δ/γ^2 + 2*√δ) := by push_cast; ring
    rw [e1]
    calc 4*(a*(H*δ))*(4*δ/γ^2 + 2*√δ) ≤ 4*a*(4*δ/γ^2 + 2*√δ) := by gcongr
      _ ≤ γ/2 := by linarith
  -- the blocks
  have hq : ∀ c, gaussLaw.real (NoPin δ γ (2*(a*H)) N c) ≤ (1-p)^N := fun c =>
    no_pin (fun c hc => hflat δ hδ d1 _ c hc) hp1 c N
  have hz : 2*(4*N*a) ≤ 2*(a*a) := by
    have := Nat.mul_le_mul_right a haN
    omega
  obtain ⟨A, hAm, hAp, hA⟩ := hlong δ (2*(a*H)) (2*(a*a)*H) M (by rw [eΛ]; linarith)
    (by rw [eΛ]; linarith) hδ d7 (by linarith) hM
  obtain ⟨u, hu⟩ : ∃ u, u = ((2*(a*a)*H : ℕ)*δ+2) *
    (K * Real.exp (-c * (((2*(a*H) : ℕ):ℝ)*δ/2)^3)) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have c7 : 16*u ≤ y*r := by
    have h1 : ((2*(a*a)*H : ℕ):ℝ)*δ+2 ≤ 4*a^2 := by
      have h2 : ((2*(a*a)*H : ℕ):ℝ)*δ = 2*a^2*(H*δ) := by push_cast; ring
      have h3 : 2*(a:ℝ)^2*(H*δ) ≤ 2*a^2*1 := by gcongr; linarith
      have h4 : (1:ℝ) ≤ (a:ℝ)^2 := one_le_pow₀ ha1
      rw [h2]; linarith
    have h2 : Real.exp (-c * (((2*(a*H) : ℕ):ℝ)*δ/2)^3) ≤ 2/(c*(a*(r/2))^3)^2 := by
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_small (by positivity))
      rw [eΛ, neg_mul]
      gcongr
    have h3 : u ≤ 4*a^2*(K*(2/(c*(a*(r/2))^3)^2)) := by rw [hu]; gcongr
    have h4 : 4*(a:ℝ)^2*(K*(2/(c*(a*(r/2))^3)^2)) = 512*K/(c^2*r^6*a^4) := by
      field_simp; ring
    have h5 : 512*K/(c^2*r^6*a^4) ≤ y*r/16 := by
      rw [div_le_iff₀ (by positivity)]
      have h6 : (a:ℝ) ≤ (a:ℝ)^4 := le_self_pow₀ ha1 (by norm_num)
      have h7 : c^2*r^7*y*a ≤ c^2*r^7*y*(a:ℝ)^4 := by gcongr
      linarith
    linarith
  refine (hmean δ e γ t σ' ((1-p)^N) u G (2*(a*H)) N H (2*(a*a)) (4*N*a) M S A hδ d4 he he1 hγ hγ1
    hG hG1 hGΛ hκ hN (even_two_mul _) hH (hh1.trans hr1) (by positivity) (even_two_mul _) hz
    (by ring) hS hM hM0 ht ht1 hσ hq hAm (fun i => hu ▸ hAp i) fun g i hi hg =>
      hA e S g i he he1 hS (block_end hi) hg).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hJ : ((M/H/(2*(a*a)) : ℕ) : ℝ)*(2*(a:ℝ)^2*(H*δ)) ≤ δ*M := by
    have h1 : M/H/(2*(a*a))*(2*(a*a))*H ≤ M :=
      (Nat.mul_le_mul_right H (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
    have h2 : ((M/H/(2*(a*a)) : ℕ) : ℝ)*(2*(a*a))*H ≤ M := by exact_mod_cast h1
    calc _ = δ*(((M/H/(2*(a*a)) : ℕ) : ℝ)*(2*(a*a))*H) := by ring
      _ ≤ _ := by gcongr
  have hD : ∫ g, cost δ e S M g ∂gaussLaw - ∫ g, best (cst δ (path δ g)) 0 M ∂gaussLaw ≤
      ε*(δ*M) := by
    have h1 : ∫ g, cost δ e S M g ∂gaussLaw ≤ (sharpC + ε) * (δ*M) := hL M S hM l1 hS
    have h2 := best_mean_ge hδ M
    linarith
  have key := seven_terms (N := N) hC ht hγ (pow_nonneg (by linarith) N) hu0 hσ hy hr hh
    (Nat.cast_nonneg (M/H/(2*(a*a)))) (show 0 ≤ δ*M by positivity) ha1 (by linarith) hJ hD c1 c2 c3
    c4 c5 c6 c7
  refine le_trans (le_of_eq ?_) key
  push_cast
  ring

end OracleCount.PhiFinite
