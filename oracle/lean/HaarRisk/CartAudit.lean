module
public import HaarRisk.CartPeaks
import Mathlib.Tactic

/-! Survival moments and a sharper conditional CART gap. See cart-audit.md.
The conditional bridge law, the coupling bounds and the octave test's
probabilistic and numerical hypotheses are inputs. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Audit

open MeasureTheory Long

/-- The retained exterior part of A's gap is fixed by the turn before
the window is drawn. The incoming strip at the other end fits in 2w. -/
theorem fraction {l b c w : ℝ} (hb : 0 ≤ b) (hc : c ≤ 2*w)
    (ha : 0 < l/2-w-b) :
    (l/2-w-b)/(l-b-c) ∈ Set.Icc (0:ℝ) (1/2) := by
  have hg : 0 < l-b-c := by linarith
  exact ⟨div_nonneg ha.le hg.le, (div_le_iff₀ hg).mpr (by linarith)⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The increase in the common-noise term at a split of lengths a,b
with respective increments x,y is the squared standardized residual. -/
theorem split_noise {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x^2/a + y^2/b - (x+y)^2/(a+b) =
      (x - a/(a+b)*(x+y))^2 / (a*b/(a+b)) := by
  field_simp
  ring

section Position
open Depth
variable {α : Type*} (G : Growth α)

/-- On a fixed grown tree the location determines which charges are
counted. Uniformity is used only through each node's inclusion probability. -/
def atPoint (A : α → Set Ω) (l q : α → ℝ) (L : ℝ) (n : ℕ) (i : α) (ω : Ω) :=
  accumulated G (fun j => (A j).indicator (fun _ => L * q j / l j) ω) n i

theorem position_mean {A : α → Set Ω} {l : α → ℝ} {R : ℝ}
    (ha : ∀ j, MeasurableSet (A j)) (hl : ∀ j, 0 < l j)
    (hp : ∀ j, μ.real (A j) = l j / R) (q : α → ℝ) (L : ℝ) (n : ℕ) (i : α) :
    Integrable (atPoint G A l q L n i) μ ∧
    ∫ ω, atPoint G A l q L n i ω ∂μ = L / R * accumulated G q n i := by
  induction n generalizing i with
  | zero => exact ⟨integrable_const 0, by simp [atPoint, accumulated]⟩
  | succ n ih =>
    obtain ⟨h₁,e₁⟩ := ih (G.left i)
    obtain ⟨h₂,e₂⟩ := ih (G.right i)
    have h₀ := (integrable_const (μ := μ) (L * q i / l i)).indicator (ha i)
    have hadd : Integrable (fun ω => (A i).indicator (fun _ => L * q i / l i) ω +
        atPoint G A l q L n (G.left i) ω) μ := h₀.add h₁
    refine ⟨hadd.add h₂, ?_⟩
    change (∫ ω, (A i).indicator (fun _ => L * q i / l i) ω +
      atPoint G A l q L n (G.left i) ω + atPoint G A l q L n (G.right i) ω ∂μ) = _
    rw [integral_add hadd h₂, integral_add h₀ h₁, e₁, e₂, integral_indicator_const _ (ha i),
      smul_eq_mul, hp, accumulated]
    have hi := hl i
    rw [show l i / R * (L * q i / l i) = L / R * q i by
      rw [div_eq_mul_inv (l i), div_eq_mul_inv L]; field_simp]
    ring

/-- Capping is harmless. This holds for every pruning on the very
same path, even if chosen with full knowledge of that path. -/
theorem branch_cost {A : α → Set Ω} {l q : α → ℝ} {L R c : ℝ} {i : α}
    (ha : ∀ j, MeasurableSet (A j)) (hl : ∀ j, 0 < l j)
    (hp : ∀ j, μ.real (A j) = l j / R)
    (hL : 0 ≤ L) (hR : 0 < R) (d n : ℕ) (hq : ∀ j, q j ≤ charge G d j)
    (hc : Pays G i c) :
    (∫ ω, min 8 (atPoint G A l q L n i ω) ∂μ) ≤ L / R * c := by
  obtain ⟨hi,he⟩ := position_mean G ha hl hp q L n i
  apply (integral_mono ((integrable_const (8:ℝ)).inf hi) hi (fun ω => min_le_right _ _)).trans
  rw [he]
  exact mul_le_mul_of_nonneg_left ((accumulated_bounds G d hq n i).2.trans
    (any_pruning G hc n)) (div_nonneg hL hR.le)

end Position

/-- V is the proposed normalized total, before this step's comparisons.
The history must see entry S. It need not see survival S' after the draw. -/
theorem moment_step {history : MeasurableSpace Ω} (hm : history ≤ m)
    {S S' : Set Ω} (hs : MeasurableSet[history] S) (hsub : S' ⊆ S)
    {U V p : Ω → ℝ} (hu : IntegrableOn (fun ω => U ω ^ 2) S μ)
    (hv : Integrable (fun ω => V ω ^ 2) μ)
    (hp : ∀ ω ∈ S, p ω ∈ Set.Icc (0:ℝ) (1/2))
    (hlaw : ∀ᵐ ω ∂μ.restrict S,
      μ[fun t => V t ^ 2 | history] ω = 1 - p ω + p ω * U ω ^ 2) :
    (∫ ω in S', V ω ^ 2 ∂μ) ≤ 1 + (∫ ω in S, U ω ^ 2 ∂μ) / 2 := by
  calc
    _ ≤ ∫ ω in S, V ω ^ 2 ∂μ :=
      setIntegral_mono_set hv.integrableOn (ae_of_all _ fun ω => sq_nonneg (V ω))
        (ae_of_all _ fun _ => @hsub _)
    _ = ∫ ω in S, μ[fun t => V t ^ 2 | history] ω ∂μ :=
      (setIntegral_condExp hm hv hs).symm
    _ ≤ ∫ ω in S, 1 + (1/2:ℝ) * U ω ^ 2 ∂μ := by
      apply integral_mono_ae integrable_condExp.integrableOn
        ((integrable_const _).add (hu.const_mul _))
      filter_upwards [hlaw, ae_restrict_mem (hm S hs)] with ω hw hω
      change μ[fun t => V t ^ 2 | history] ω ≤ 1 + (1/2:ℝ) * U ω ^ 2
      rw [hw]
      linarith [(hp ω hω).1, mul_le_mul_of_nonneg_right (hp ω hω).2 (sq_nonneg (U ω))]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hu.const_mul _), integral_const_mul,
        setIntegral_const, smul_eq_mul]
      linarith [measureReal_le_one (μ := μ) (s := S)]

/-- Second moment on surviving histories, then rescaling from gap
length to nominal length using g/s ≤ 9/8. -/
theorem moments {M : ℕ → ℝ} {n : ℕ} (h₀ : M 0 ≤ 1)
    (hstep : ∀ j < n, M (j+1) ≤ 1 + M j / 2) :
    M n ≤ 2 ∧ 1.125 * M n ≤ 1.5^2 := by
  have h : M n ≤ 2 := by
    induction n with
    | zero => linarith
    | succ n ih => linarith [ih (fun j hj => hstep j (by omega)), hstep n (by omega)]
  exact ⟨h, by linarith⟩

/-- Fixed-address expectation, with both variables zeroed on failure.
Use two quadratic majorants so no independence is needed. -/
theorem draw {z x : Ω → ℝ}
    (hz : Integrable (fun ω => z ω ^ 2) μ) (hx : Integrable (fun ω => x ω ^ 2) μ)
    (hi : Integrable (fun ω => z ω * (0.8 + 1.15 * |x ω|)) μ)
    (hz' : ∫ ω, z ω ^ 2 ∂μ ≤ 1.9^2) (hx' : ∫ ω, x ω ^ 2 ∂μ ≤ 1.5^2) :
    ∫ ω, z ω * (0.8 + 1.15 * |x ω|) ∂μ ≤ 1.9 * (0.8 + 1.15 * 1.5) := by
  let a : ℝ := (0.8 + 1.15 * 1.5) / (2 * 1.9)
  let b : ℝ := 1.15 * 1.9 / (2 * 1.5)
  calc
    _ ≤ ∫ ω, a * z ω ^ 2 + b * x ω ^ 2 + 0.76 ∂μ := by
      apply integral_mono hi (((hz.const_mul a).add (hx.const_mul b)).add (integrable_const _))
      intro ω
      change z ω * (0.8 + 1.15 * |x ω|) ≤ a * z ω ^ 2 + b * x ω ^ 2 + 0.76
      dsimp [a, b]
      have h := sq_nonneg (1.5 * z ω - 1.9 * |x ω|)
      rw [sub_sq, mul_pow, mul_pow, sq_abs] at h
      linarith [sq_nonneg (z ω - 1.9)]
    _ ≤ _ := by
      have hj : Integrable (fun ω => a * z ω ^ 2 + b * x ω ^ 2) μ :=
        (hz.const_mul a).add (hx.const_mul b)
      rw [integral_add hj (integrable_const _),
        integral_add (hz.const_mul a) (hx.const_mul b), integral_const_mul,
        integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      dsimp [a, b]
      linarith

/-- The two contributions to the draw charge (length and strip)
have equal weights after averaging the bits. All charges in units of 1/R. -/
theorem accumulate {n u T draws cuts stale : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ u) (ht : 0 ≤ T)
    (hd : draws ≤ 2 * 1.9 * (0.8 + 1.15 * 1.5) * n)
    (hc : cuts ≤ 4.45 * (0.574*1.9*T + 1.85*2.5*n + 13.3*1.9*0.3025*u + 0.92*1.9*u))
    (hs : stale ≤ T) :
    draws + cuts + stale ≤ 31*n + 42*u + 5.86*T := by
  linarith

/-- For a single marginal on a common path, H is its good event, Z its
path score, and X the terminal contributions, zeroed outside H.
This identity uses a finite uniform average over addresses. -/
theorem address_mean {ι : Type*} [Fintype ι] [Nonempty ι] {H : Set Ω}
    (hh : MeasurableSet H) {Z : Ω → ℝ} (hz : Integrable Z μ)
    (hb : ∀ ω, Z ω ∈ Set.Icc (0:ℝ) 8)
    {X : ι → Ω → ℝ} (hx : ∀ i, Integrable (X i) μ)
    (havg : ∀ ω, (∑ i, X i ω) / (Fintype.card ι : ℝ) = H.indicator Z ω) :
    (∫ ω, Z ω ∂μ) - (∑ i, ∫ ω, X i ω ∂μ) / (Fintype.card ι : ℝ) ∈
      Set.Icc (0:ℝ) (8 * μ.real Hᶜ) := by
  rw [← integral_finsetSum _ (fun i _ => hx i), ← integral_div,
    show (fun ω => (∑ i, X i ω) / (Fintype.card ι : ℝ)) = H.indicator Z from funext havg,
    integral_indicator hh, ← integral_add_compl hh hz]
  rw [add_sub_cancel_left]
  refine ⟨setIntegral_nonneg hh.compl (fun ω _ => (hb ω).1), ?_⟩
  apply (setIntegral_mono_on hz.integrableOn (integrable_const (8:ℝ)) hh.compl
    (fun ω _ => (hb ω).2)).trans
  rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Compare the two zeroed observables under a coupling (the coupling
can depend on the address). F includes either path failing its checks. -/
theorem match_loss {X Y : Ω → ℝ} {F : Set Ω} (hf : MeasurableSet F)
    (hx : Integrable X μ) (hy : Integrable Y μ)
    (hb : ∀ ω, X ω ≤ 10 ∧ 0 ≤ Y ω) (he : ∀ ω ∉ F, X ω = Y ω) :
    (∫ ω, X ω ∂μ) - (∫ ω, Y ω ∂μ) ≤ 10 * μ.real F := by
  rw [← integral_sub hx hy, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hf]
  apply integral_mono (hx.sub hy) ((integrable_const _).indicator hf)
  intro ω
  by_cases h : ω ∈ F
  · simp only [Pi.sub_apply, Set.indicator_of_mem h]
    linarith [(hb ω).1, (hb ω).2]
  · simp [h, he ω h]

/-- Data at the kth doubling of a starting length in [2^20,2^21].
The terminal nominal length T is in [64u,128u), u³ = log₂ R.
Only the indicated inequalities on u³ are needed. -/
structure Scale (k : ℕ) where
  R : ℝ
  u : ℝ
  T : ℝ
  n : ℕ
  lo : 1048576 * (2:ℝ)^k ≤ R
  hi : R ≤ 2097152 * (2:ℝ)^k
  ulo : 20 ≤ u^3
  uhi : u^3 ≤ 21 + (k:ℝ)
  tlo : 64*u ≤ T
  thi : T < 128*u
  decomp : R = T * 2^n

variable {k : ℕ}

theorem Scale.bounds (s : Scale k) :
    2 < s.u ∧ s.u ≤ 2.76 + k/20 ∧ s.n ≤ k+13 := by
  have hu : 2 < s.u := by
    by_contra! hu
    nlinarith [s.ulo, mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ s.u^2+2*s.u+4 by
      nlinarith [sq_nonneg (s.u+1)])]
  refine ⟨hu, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by decide : 3 ≠ 0)).mp
    nlinarith [s.uhi, show 0 ≤ (k:ℝ)^3 by positivity]
  · by_contra! h
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k+14 ≤ s.n by omega)
    rw [pow_add] at hp
    have ht : 128 < s.T := by linarith [s.tlo]
    have hm := mul_lt_mul_of_pos_right ht (show 0 < (2:ℝ)^s.n by positivity)
    linarith [s.hi, s.decomp]

/-- Preserve the dyadic rounding of T. Taking T ≤ 128u everywhere
would lose much of the improvement on the first several doublings. -/
theorem Scale.terminal (s : Scale k) :
    (1048576 * (2:ℝ)^k) * s.T ≤ (256 + 6.4*k) * s.R := by
  have ht : 0 ≤ s.T := by linarith [s.bounds.1, s.tlo]
  have hr : 0 ≤ s.R := le_trans (by positivity) s.lo
  by_cases h : k+12 ≤ s.n
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    rw [pow_add] at hp
    linarith [s.decomp, mul_le_mul_of_nonneg_left hp ht,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr]
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show s.n ≤ k+11 by omega)
  rw [pow_add] at hp
  have ht' : 512 ≤ s.T := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^k by positivity)
    linarith [s.lo, s.decomp, mul_le_mul_of_nonneg_left hp ht]
  have hu : 4 < s.u := by linarith [s.thi]
  have hk : 44 ≤ k := by
    have hc := pow_lt_pow_left₀ hu (by norm_num) (by decide : 3 ≠ 0)
    have hh : (43:ℝ) < k := by linarith [s.uhi]
    exact_mod_cast (show 43 < k by exact_mod_cast hh)
  have hu' : s.u ≤ 2 + k/20 := by
    apply (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by decide : 3 ≠ 0)).mp
    have hh : (44:ℝ) ≤ k := by exact_mod_cast hk
    have hc : 0 ≤ ((k:ℝ)-44)^3 := pow_nonneg (by linarith) _
    nlinarith [s.uhi, sq_nonneg ((k:ℝ)-44)]
  calc
    _ ≤ s.R * s.T := mul_le_mul_of_nonneg_right s.lo ht
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [s.thi]) hr

def Scale.loss (s : Scale k) :=
  10 * (31*s.n + 42*s.u + 5.86*s.T) / s.R + 40 / s.R^6
/-- X and Y are the marginal means at each address, with the
respective bad paths zeroed. The F probabilities come from separate
couplings, one per address. B is the forest score, B' the long-root score. -/
theorem Scale.compare (s : Scale k) {ι : Type*} [Fintype ι] [Nonempty ι]
    {X Y F : ι → ℝ} {B B' : ℝ}
    (hx : B - (∑ i, X i) / (Fintype.card ι : ℝ) ≤ 8 * (1 / s.R^6))
    (hy : (∑ i, Y i) / (Fintype.card ι : ℝ) ≤ B')
    (hd : ∀ i, X i - Y i ≤ 10 * F i)
    (hf : (∑ i, F i) / (Fintype.card ι : ℝ) ≤
      (31*s.n + 42*s.u + 5.86*s.T) / s.R + 1 / s.R^6) :
    B - B' ≤ s.loss := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  rw [sub_div, mul_div_assoc] at hh
  unfold Scale.loss
  rw [mul_div_assoc, show 40 / s.R^6 = 40 * (1 / s.R^6) by ring]
  linarith [show 0 ≤ 1 / s.R^6 by positivity]


def rate (k : ℕ) : ℝ := (20200 + 710*k) / (1048576 * 2^k)
def reserve (k : ℕ) : ℝ := (41820 + 1420*k) / (1048576 * 2^k)

theorem Scale.loss_le (s : Scale k) : s.loss ≤ rate k := by
  have hd : 0 < 1048576 * (2:ℝ)^k := by positivity
  have hr := hd.trans_le s.lo
  have hr' : 40 ≤ s.R := by
    linarith [s.lo, one_le_pow₀ (show 1 ≤ (2:ℝ) by norm_num) (n := k)]
  have he : 40 / s.R^6 ≤ 1 / s.R := by
    rw [div_le_div_iff₀ (by positivity) hr, pow_succ]
    have h : 40 ≤ s.R^5 := by
      linarith [pow_le_pow_left₀ (by norm_num) hr' 5]
    linarith [mul_le_mul_of_nonneg_right h hr.le]
  have hn : (s.n:ℝ) ≤ k + 13 := by exact_mod_cast s.bounds.2.2
  have h : 10 * (31*s.n + 42*s.u) + 1 ≤ 5191 + 331*(k:ℝ) := by
    linarith [s.bounds.2.1, Nat.cast_nonneg (α := ℝ) k]
  unfold Scale.loss rate
  apply (add_le_add le_rfl he).trans
  rw [← add_div, div_le_div_iff₀ hr hd]
  have hk : 0 ≤ (k:ℝ) * s.R := by positivity
  linarith [mul_le_mul_of_nonneg_right h hd.le,
    mul_le_mul_of_nonneg_left s.lo (show 0 ≤ 5191 + 331*(k:ℝ) by positivity), s.terminal]

theorem telescope (k : ℕ) : reserve k - reserve (k+1) = rate k := by
  unfold reserve rate
  rw [pow_succ, Nat.cast_succ]
  field_simp
  ring

theorem branch_gap {B C : ℕ → Phase → ℝ}
    (hstart : ∀ s, 3.08 ≤ B 0 s)
    (hdrop : ∀ k s, ∃ d : Scale k, B k s - B (k+1) s ≤ d.loss)
    (hcost : ∀ k s, B k s ≤ C k s) :
    ∃ ε > 0, ∀ k s, 3.040 + ε ≤ C k s := by
  refine ⟨3.08 - reserve 0 - 3.040, by norm_num [reserve], ?_⟩
  intro k s
  have h : 3.08 - reserve 0 + reserve k ≤ B k s := by
    induction k with
    | zero => linarith [hstart s]
    | succ k ih =>
      obtain ⟨d,hd⟩ := hdrop k s
      linarith [hd.trans d.loss_le, telescope k]
  have ht : 0 ≤ reserve k := by unfold reserve; positivity
  linarith [hcost k s]

open Peaks

/-- Same decision and same probability as Peaks.gap_test, using the
smaller conditional loss bound. No observed sample enters the proof. -/
theorem gap_test {initial : Set Ω} {first second : Fin 4096 → Set Ω}
    {B C : ℕ → Phase → ℝ} (scale : Phase → ℝ)
    (hs : ∀ s, scale s ∈ Set.Icc (1:ℝ) 2)
    (hp : ∀ s, B 0 s ≤ 3.08 → scale s ≤ 1+128/4096 → μ.real initial ≤ 0.0001)
    (h₁ : ∀ s, B 0 s ≤ 3.08 → ∀ i : Fin 4096, 128 ≤ i.val →
      scale s ∈ Sweep.slab i → μ.real (first i) ≤ 0.00005)
    (h₂ : ∀ s, B 0 s ≤ 3.08 → ∀ i : Fin 4096, 128 ≤ i.val →
      scale s ∈ Sweep.slab i → μ.real (second i) ≤ 0.00005)
    (hdrop : ∀ n s, ∃ d : Scale n, B n s - B (n+1) s ≤ d.loss)
    (hcost : ∀ n s, B n s ≤ C n s)
    (hnull : ¬ ∃ ε > 0, ∀ n s, 3.040 + ε ≤ C n s) :
    μ.real (accept initial first second) ≤ 0.0001 := by
  have hbad : ¬ ∀ s, 3.08 ≤ B 0 s := fun h => hnull (branch_gap h hdrop hcost)
  push Not at hbad
  obtain ⟨s,hsmall⟩ := hbad
  exact joint (hs s) (hp s hsmall.le) (h₁ s hsmall.le) (h₂ s hsmall.le)

end OracleCount.Cart.Audit
