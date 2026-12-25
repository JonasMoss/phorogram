module

public import TameBins.GapBaseList
public import TameBins.GapBaseShort
public import TameBins.GapBaseNoise
public import TameBins.EdgePole
public import TameBins.GapLastInterface
import Mathlib.Tactic

/-!
# A common knot at an observation in a curved interval

`baseKnot : BaseKnot`. Take three places `t₁ < t₂ < t₃` in the interval, at equal distances. If a best
core has no force at any knot in the interval, the errors of the counts at the knots next to these
places are almost on a line (`free_row`), so their second difference is of a smaller order than `√n`
(`second_small`). By `second_spread` the probability of this tends to zero. A knot with a force lies at
an observation (`obs_of_force`) and is common to all best cores (`Gap.common_knots`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Base
open FreeCuts (Knot below upto)
open Gap (err IsBest curved_cont)
open Rigid (force)
open Long (CalmAt)
open Profile.Tails.Cut (pop dist_mono)
open OracleCount.LineCount (LWHP LMostly)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {a b : ℝ}

/-- The error of the count up to a knot. -/
def off (f : ℝ → ℝ) (n : ℕ) (z : Knot) : ℝ := z.2 - n * Profile.Tails.Cut.dist f z.1

theorem off_sub (hf : Density f) (hn : 0 < n) (p q : Knot) : off f n q - off f n p = n * err f n p q := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  unfold off err
  rw [← Long.dist_sub hf]; field_simp; ring

/-- **Three places**: if the errors at the knots next to them are almost on a line, the second difference
of the errors is small. -/
theorem second_small {t₁ τ η A B G γ : ℝ} {d₁ d₂ d₃ o₁ o₂ o₃ x₁ x₂ x₃ : ℝ} (hτ : 0 < τ) (hη : η ≤ τ)
    (h1 : t₁ < x₁ ∧ x₁ < t₁ + η) (h2 : t₁ + τ < x₂ ∧ x₂ < t₁ + τ + η)
    (h3 : t₁ + 2 * τ < x₃ ∧ x₃ < t₁ + 2 * τ + η) (a1 : |o₁ - d₁| ≤ A) (a2 : |o₂ - d₂| ≤ A)
    (a3 : |o₃ - d₃| ≤ A) (hG : |d₃ - d₁| ≤ G) (b1 : |o₂ - o₁ - γ * (x₂ - x₁)| ≤ B)
    (b2 : |o₃ - o₂ - γ * (x₃ - x₂)| ≤ B) (b3 : |o₃ - o₁ - γ * (x₃ - x₁)| ≤ B) :
    |d₁ - 2 * d₂ + d₃| ≤ 4 * A + 2 * B + 2 * η * ((G + 2 * A + B) / τ) := by
  have k1 : |γ| ≤ (G + 2 * A + B) / τ := by
    rw [le_div_iff₀ hτ]
    have e1 : 0 < x₃ - x₁ := by linarith
    have e2 : |γ| * (x₃ - x₁) ≤ G + 2 * A + B := by
      rw [← abs_of_pos e1, ← abs_mul]
      rw [abs_le] at *
      constructor <;> linarith [a1.1, a1.2, a3.1, a3.2, hG.1, hG.2, b3.1, b3.2]
    refine le_trans ?_ e2
    gcongr
    linarith
  have k2 : |γ * ((x₃ - x₂) - (x₂ - x₁))| ≤ 2 * η * ((G + 2 * A + B) / τ) := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul ?_ k1 (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> linarith
  rw [abs_le] at a1 a2 a3 b1 b2 k2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1.1, b1.2, b2.1, b2.2, k2.1, k2.2]

/-- A best core without a force in the interval has a small second difference of the errors. -/
theorem force_or_small (hf : Density f) (h : Curved f a b) {t₁ τ : ℝ} (hτ : 0 < τ) (h1 : a < t₁)
    (h3 : t₁ + 3 * τ < b) : ∃ c K r : ℝ, 0 < c ∧ 0 < K ∧ 0 < r ∧
      ∀ (D : Set ℝ) (n : ℕ) (X : Fin n → ℝ) (s : List Knot) (A G η : ℝ), 0 < n → η ≤ r → η ≤ τ →
        IsBest f D X s → (∀ y ∈ Icc t₁ (t₁ + 2 * τ), ∃ z ∈ s, z.1 ∈ Ioo y (y + η)) →
        (∀ y, y = t₁ ∨ y = t₁ + τ ∨ y = t₁ + 2 * τ → ∀ z ∈ s, z.1 ∈ Ioo y (y + η) →
          |off f n z - dif f X y| ≤ A) → |dif f X (t₁ + 2 * τ) - dif f X t₁| ≤ G →
        G + 2 * A ≤ n * (c * τ) →
          (∃ u p z q v, s = u ++ p :: z :: q :: v ∧ z.1 ∈ Ioo a b ∧ force f n p z q ≠ 0) ∨
          |dif f X t₁ - 2 * dif f X (t₁ + τ) + dif f X (t₁ + 2 * τ)| ≤
            4 * A + 2 * (n * (K * η ^ 2)) + 2 * η * ((G + 2 * A + n * (K * η ^ 2)) / τ) := by
  obtain ⟨c, K, r, hc, hK, hr, H⟩ := free_row hf h (u := t₁) (w := t₁ + 3 * τ) h1 (by linarith) h3
  refine ⟨c, K * (3 * τ), r, hc, by positivity, hr,
    fun D n X s A G η hn hηr hητ hs hshort hcalm hG hroom => ?_⟩
  by_cases hno : ∃ u p z q v, s = u ++ p :: z :: q :: v ∧ z.1 ∈ Ioo a b ∧ force f n p z q ≠ 0
  · exact .inl hno
  right
  push Not at hno
  obtain ⟨k₁, m1, l1, l1'⟩ := hshort t₁ ⟨le_rfl, by linarith⟩
  obtain ⟨k₂, m2, l2, l2'⟩ := hshort (t₁ + τ) ⟨by linarith, by linarith⟩
  obtain ⟨k₃, m3, l3, l3'⟩ := hshort (t₁ + 2 * τ) ⟨by linarith, le_rfl⟩
  have a1 := hcalm _ (.inl rfl) k₁ m1 ⟨l1, l1'⟩
  have a2 := hcalm _ (.inr (.inl rfl)) k₂ m2 ⟨l2, l2'⟩
  have a3 := hcalm _ (.inr (.inr rfl)) k₃ m3 ⟨l3, l3'⟩
  obtain ⟨z, i, N, hi, hN, z0, zi, zN, hstep, hsplit⟩ := list_row (Zone.Cell.core_facts hs.1).1
    m1 m2 m3 (by linarith) (by linarith)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have mono : ∀ j ≤ N, k₁.1 ≤ (z j).1 := by
    intro j
    induction j with
    | zero => intro _; rw [z0]
    | succ j ih => intro hj; exact (ih (by omega)).trans (hstep j (by omega)).1.le
  have mono' : ∀ l ≤ N, (z (N - l)).1 ≤ k₃.1 := by
    intro l
    induction l with
    | zero => intro _; rw [Nat.sub_zero, zN]
    | succ l ih =>
      intro hl
      have := (hstep (N - (l + 1)) (by omega)).1
      rw [show N - (l + 1) + 1 = N - l by omega] at this
      exact this.le.trans (ih (by omega))
  have top (j) (hj : j ≤ N) : (z j).1 ≤ k₃.1 := by
    have := mono' (N - j) (by omega)
    rwa [show N - (N - j) = j by omega] at this
  have o13 := off_sub hf hn k₁ k₃
  obtain ⟨g, hg⟩ := H n N z η hn hN hηr (fun j hj => by
      obtain ⟨s1, s2, s3⟩ := hstep j hj
      refine ⟨s1, ?_, s2⟩
      by_contra! hlong
      have e1 : (z j).1 < t₁ + 2 * τ := by
        by_contra! k
        have := top (j + 1) hj
        linarith
      obtain ⟨y, hy, y1, y2⟩ := hshort (z j).1 ⟨l1.le.trans (mono j hj.le), e1.le⟩
      exact s3 y hy ⟨y1, y2.trans hlong⟩)
    (by rw [z0]; exact l1.le) (by rw [zN]; linarith) (fun j hj => by
      obtain ⟨u, v, e⟩ := hsplit j hj
      refine hno u _ _ _ v e ⟨?_, ?_⟩
      · have := mono (j + 1) hj.le; linarith
      · have := top (j + 1) hj.le; linarith)
    (by
      rw [z0, zN]
      have e1 : -(G + 2 * A) ≤ n * err f n k₁ k₃ := by
        rw [← o13]; rw [abs_le] at a1 a3 hG
        linarith [a1.1, a1.2, a3.1, a3.2, hG.1, hG.2]
      have e2 : (n : ℝ) * (c * τ) ≤ n * (c * (k₃.1 - k₁.1)) := by gcongr; linarith
      have e3 : (n : ℝ) * -(c * (k₃.1 - k₁.1)) ≤ n * err f n k₁ k₃ := by linarith
      exact le_of_mul_le_mul_left e3 hn')
  have line {p q : Knot} (h0 : p.1 ≤ q.1) (h1 : q.1 - p.1 ≤ 3 * τ)
      (h : |err f n p q - g * (q.1 - p.1)| ≤ K * η ^ 2 * (q.1 - p.1)) :
      |off f n q - off f n p - n * g * (q.1 - p.1)| ≤ n * (K * (3 * τ) * η ^ 2) := by
    rw [off_sub hf hn, show (n : ℝ) * err f n p q - n * g * (q.1 - p.1) =
      n * (err f n p q - g * (q.1 - p.1)) by ring, abs_mul, abs_of_pos hn']
    refine mul_le_mul_of_nonneg_left (h.trans ?_) hn'.le
    calc K * η ^ 2 * (q.1 - p.1) ≤ K * η ^ 2 * (3 * τ) := by gcongr
      _ = _ := by ring
  have b1 := hg 0 i (by omega) hi
  have b2 := hg i N hi le_rfl
  have b3 := hg 0 N (by omega) le_rfl
  rw [z0, zi] at b1
  rw [zi, zN] at b2
  rw [z0, zN] at b3
  exact second_small hτ hητ ⟨l1, l1'⟩ ⟨l2, l2'⟩ ⟨l3, l3'⟩ a1 a2 a3 hG
    (line (by linarith) (by linarith) b1) (line (by linarith) (by linarith) b2)
    (line (by linarith) (by linarith) b3)

/-- All errors at the three places are of the orders that we need. -/
theorem sizes {Φ ε c K r τ μ : ℝ} (hε : 0 < ε) (hc : 0 < c) (hr : 0 < r) (hτ : 0 < τ) (hμ : 0 < μ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1536 * Real.log n ≤ ten n ∧ 1 ≤ ten n ∧ len n ≤ r ∧ len n ≤ τ ∧
      ten n ^ 6 + 2 * (Φ * ten n ^ 4) ≤ n * (c * τ) ∧ ten n ^ 6 < n * μ ∧
      4 * (Φ * ten n ^ 4) + 2 * (n * (K * len n ^ 2)) + 2 * len n *
        ((ten n ^ 6 + 2 * (Φ * ten n ^ 4) + n * (K * len n ^ 2)) / τ) ≤ ε * √n := by
  have hlog : ∀ᶠ x : ℝ in atTop, 15360 * Real.log x ≤ x := by
    filter_upwards [Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / 15360 by norm_num),
      eventually_ge_atTop 1] with x hx h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hx
    linarith
  set M := 4 * |Φ| + 2 * |K| + 2 * ((1 + 2 * |Φ| + |K|) / τ) with hM
  have M0 : 0 ≤ M := by positivity
  filter_upwards [eventually_gt_atTop 0, ten_atTop.eventually hlog, ten_atTop.eventually_ge_atTop 1,
    len_zero.eventually_le_const hr, len_zero.eventually_le_const hτ,
    ten_atTop.eventually_ge_atTop ((1 + 2 * |Φ|) / (c * τ)), ten_atTop.eventually_ge_atTop (2 / μ),
    ten_atTop.eventually_ge_atTop (M / ε)] with n hn h1 h2 h3 h4 h5 h6 h7
  set x := ten n with hx
  have x0 : 0 < x := by linarith
  have e10 : (n : ℝ) = x ^ 10 := (ten_pow n).symm
  rw [div_le_iff₀ (by positivity)] at h5 h6 h7
  have hΦ : Φ ≤ |Φ| := le_abs_self _
  have hK : K ≤ |K| := le_abs_self _
  have p46 : x ^ 4 ≤ x ^ 6 := pow_le_pow_right₀ h2 (by norm_num)
  have p710 : x ^ 7 ≤ x ^ 10 := pow_le_pow_right₀ h2 (by norm_num)
  have hl : len n = 1 / x ^ 3 := by rw [len, one_div]
  refine ⟨hn, ?_, h2, h3, h4, ?_, ?_, ?_⟩
  · rw [e10, Real.log_pow]; push_cast; linarith
  · rw [e10]
    calc x ^ 6 + 2 * (Φ * x ^ 4) ≤ x ^ 6 + 2 * (|Φ| * x ^ 6) := by gcongr
      _ = (1 + 2 * |Φ|) * x ^ 6 := by ring
      _ ≤ x * (c * τ) * x ^ 6 := by gcongr
      _ = x ^ 7 * (c * τ) := by ring
      _ ≤ _ := by gcongr
  · rw [e10]
    calc x ^ 6 < 2 * x ^ 6 := by linarith [pow_pos x0 6]
      _ ≤ x * μ * x ^ 6 := by gcongr
      _ = x ^ 7 * μ := by ring
      _ ≤ _ := by gcongr
  · have e1 : (n : ℝ) * (K * len n ^ 2) = K * x ^ 4 := by rw [e10, hl]; field_simp
    rw [e1, hl, ten_sqrt, ← hx]
    have e2 : x ^ 6 + 2 * (Φ * x ^ 4) + K * x ^ 4 ≤ (1 + 2 * |Φ| + |K|) * x ^ 6 := by
      calc _ ≤ x ^ 6 + 2 * (|Φ| * x ^ 6) + |K| * x ^ 6 := by gcongr
        _ = _ := by ring
    calc _ ≤ 4 * (|Φ| * x ^ 4) + 2 * (|K| * x ^ 4) +
          2 * (1 / x ^ 3) * ((1 + 2 * |Φ| + |K|) * x ^ 6 / τ) := by gcongr
      _ = 4 * (|Φ| * x ^ 4) + 2 * (|K| * x ^ 4) + 2 * ((1 + 2 * |Φ| + |K|) / τ) * x ^ 3 := by
          field_simp
      _ ≤ 4 * (|Φ| * x ^ 4) + 2 * (|K| * x ^ 4) + 2 * ((1 + 2 * |Φ| + |K|) / τ) * x ^ 4 := by
          gcongr; norm_num
      _ = M * x ^ 4 := by rw [hM]; ring
      _ ≤ x * ε * x ^ 4 := by gcongr
      _ = _ := by ring

/-- `Long.CalmAt` at a place, in the form that we need. -/
theorem calm_off (hf : Density f) {x Φ η y : ℝ} (hΦ : 0 ≤ Φ) (hx : 1 ≤ x) (hn : (n : ℝ) = x ^ 10)
    (hη : η = 1 / x ^ 3) (hK : 1536 * Real.log n ≤ x) (_ : 0 ≤ Real.log n)
    (h : CalmAt f X (1536 * Real.log n) (1536 * Real.log n) y)
    (hlip : ∀ z ∈ Icc y (y + η), Profile.Tails.Cut.dist f z - Profile.Tails.Cut.dist f y ≤ Φ * (z - y)) :
    (∀ z : Knot, below X z.1 ≤ z.2 → z.2 ≤ upto X z.1 → z.1 ∈ Ioo y (y + η) →
      |off f n z - dif f X y| ≤ (1 + Φ) * x ^ 4) ∧ ∀ z, |dif f X z - dif f X y| ≤ x ^ 6 := by
  have x0 : 0 < x := by linarith
  set κ := 1536 * Real.log n with hκ
  have κ0 : 0 ≤ κ := by positivity
  have pop0 (z : ℝ) : pop f n y z ≤ x ^ 10 := by
    unfold pop
    rw [hn]
    refine mul_le_of_le_one_right (by positivity) ?_
    have := hf.tail
    have l1 := ProbabilityTheory.cdf_nonneg (OracleCount.tailLaw f) z
    have l2 := ProbabilityTheory.cdf_le_one (OracleCount.tailLaw f) z
    have l3 := ProbabilityTheory.cdf_nonneg (OracleCount.tailLaw f) y
    have l4 := ProbabilityTheory.cdf_le_one (OracleCount.tailLaw f) y
    unfold Profile.Tails.Cut.dist
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro z z1 z2 z3
    have k := h.knot hf ⟨z1, z2⟩
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine k.trans ?_
    have p1 : pop f n y z.1 ≤ Φ * x ^ 7 := by
      unfold pop
      rw [abs_of_nonneg (sub_nonneg.2 (dist_mono f z3.1.le)), hn]
      calc _ ≤ x ^ 10 * (Φ * η) := by
            gcongr
            refine (hlip z.1 (Ioo_subset_Icc_self z3)).trans ?_
            gcongr; linarith [z3.2]
        _ = Φ * x ^ 7 := by rw [hη]; field_simp
    have p2 : max κ (pop f n y z.1) ≤ (1 + Φ) * x ^ 7 := by
      have : x ≤ x ^ 7 := le_self_pow₀ hx (by norm_num)
      have : 0 ≤ Φ * x ^ 7 := by positivity
      exact max_le (by linarith) (by linarith [pow_pos x0 7])
    calc κ * max κ (pop f n y z.1) ≤ x * ((1 + Φ) * x ^ 7) := by gcongr
      _ = (1 + Φ) * x ^ 8 := by ring
      _ ≤ (1 + Φ) ^ 2 * x ^ 8 := by gcongr; nlinarith
      _ = _ := by ring
  · intro z
    refine abs_le_of_sq_le_sq ((h z).trans ?_) (by positivity)
    have : max κ (pop f n y z) ≤ x ^ 10 :=
      max_le (hK.trans (le_self_pow₀ hx (by norm_num))) (pop0 z)
    calc κ * max κ (pop f n y z) ≤ x * x ^ 10 := by gcongr
      _ = x ^ 11 := by ring
      _ ≤ x ^ 12 := pow_le_pow_right₀ hx (by norm_num)
      _ = _ := by ring

/-- **A common knot at an observation** in every curved interval. -/
theorem baseKnot : Last.BaseKnot := by
  intro f D a b hf hD hab h
  -- the places
  set τ := (b - a) / 5 with hτd
  have hτ : 0 < τ := by have : 0 < b - a := sub_pos.2 hab
                        positivity
  set t₁ := a + τ with ht₁
  have hb : b = a + 5 * τ := by rw [hτd]; ring
  have w1 : a < t₁ := by linarith
  have w3 : t₁ + 3 * τ < b := by linarith
  obtain ⟨c, K, r, hc, hK, hr, H⟩ := force_or_small hf h hτ w1 w3
  obtain ⟨Φ, _, hΦ, -, hst⟩ := exists_stretch h w1 (w := t₁ + 3 * τ) (by linarith) w3
  have lip : ∀ y ∈ Icc t₁ (t₁ + 2 * τ), ∀ z ∈ Icc y (y + τ),
      Profile.Tails.Cut.dist f z - Profile.Tails.Cut.dist f y ≤ Φ * (z - y) := by
    intro y hy z hz
    rw [Long.dist_sub hf]
    have k : ∫ t in y..z, f t ≤ ∫ _ in y..z, Φ :=
      intervalIntegral.integral_mono_on hz.1 hf.integrable.intervalIntegrable (by simp) fun t ht =>
        (hst t₁ (t₁ + 3 * τ) le_rfl (by linarith) le_rfl).top t
          ⟨hy.1.trans ht.1, by linarith [ht.2, hz.2, hy.2]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at k
    exact k
  set μ := ∫ t in t₁..(t₁ + 2 * τ), f t with hμd
  have hμ : 0 < μ := intervalIntegral.intervalIntegral_pos_of_pos_on
    hf.integrable.intervalIntegrable (fun z hz => h.pos z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    (by linarith)
  refine LWHP.of_mostly fun δ hδ => ?_
  have h4 : 0 < δ / 4 := by positivity
  obtain ⟨ε, hε, hspread⟩ := second_spread hf (t₁ := t₁) (t₂ := t₁ + τ) (t₃ := t₁ + 2 * τ)
    (by linarith) (by linarith) (fun x hx => h.pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩) h4
  have hshort := (short_likely hf hD h w1 (w := t₁ + 2 * τ) (by linarith) (by linarith)).mostly h4
  have hcom := (LWHP.of_ae (f := f) (P := fun n X => Gap.Common f D X) fun n =>
    Gap.common_knots hf hD.interval n).mostly h4
  have hcalm : LMostly f (δ / 4) fun n X =>
      CalmAt f X (1536 * Real.log n) (1536 * Real.log n) t₁ ∧
      CalmAt f X (1536 * Real.log n) (1536 * Real.log n) (t₁ + τ) ∧
      CalmAt f X (1536 * Real.log n) (1536 * Real.log n) (t₁ + 2 * τ) := by
    have l1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (two_ne_zero)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [Edge.Pole.calm_three, l1.eventually_le_const h4] with n k1 k2
    have := hf.prob_samples n
    have k3 := (k1 f hf t₁ (t₁ + τ) (t₁ + 2 * τ)).trans k2
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (samples f n) _) h4.le).2 k3
  refine (((hspread.and hshort h4.le h4.le).and hcom (by positivity) h4.le).and hcalm
    (by positivity) h4.le).transfer (by linarith) ?_
  filter_upwards [sizes (Φ := 1 + Φ) (K := K) hε hc hr hτ hμ] with n ⟨hn, s1, s2, s3, s4, s5, s6, s7⟩
    X ⟨⟨⟨hX1, hX2⟩, hX3⟩, c1, c2, c3⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hl : len n = 1 / ten n ^ 3 := by rw [len, one_div]
  have calm (y : ℝ) (hy : y ∈ Icc t₁ (t₁ + 2 * τ))
      (hc : CalmAt f X (1536 * Real.log n) (1536 * Real.log n) y) :=
    calm_off hf hΦ.le s2 (ten_pow n).symm hl s1 hlog hc
      fun z hz => lip y hy z ⟨hz.1, hz.2.trans (by linarith)⟩
  have d1 := calm t₁ ⟨le_rfl, by linarith⟩ c1
  have d2 := calm (t₁ + τ) ⟨by linarith, by linarith⟩ c2
  have d3 := calm (t₁ + 2 * τ) ⟨by linarith, le_rfl⟩ c3
  by_cases hex : ∃ s, IsBest f D X s
  · obtain ⟨s, hs⟩ := hex
    have hfit := hs.1.count
    rcases H D n X s ((1 + Φ) * ten n ^ 4) (ten n ^ 6) (len n) hn s3 s4 hs (hX2 s hs)
      (fun y hy z hz hzy => by
        obtain ⟨z1, z2⟩ := hfit z hz
        rcases hy with rfl | rfl | rfl
        exacts [d1.1 z z1 z2 hzy, d2.1 z z1 z2 hzy, d3.1 z z1 z2 hzy])
      (d1.2 _) s5 with ⟨u, p, z, q, v, rfl, hz, hφ⟩ | hsmall
    · have hcz : ContinuousAt f z.1 := (curved_cont h).continuousAt (isOpen_Ioo.mem_nhds hz)
      obtain ⟨i, hi⟩ := obs_of_force hf hD.interval hn hs hcz hφ
      refine ⟨i, z.2, hi ▸ hz, fun s' hs' => ?_⟩
      rw [hi]
      exact hX3 _ s' hs hs' u p z q v rfl hcz hφ
    · exact absurd (hsmall.trans s7) hX1.not_ge
  · -- there is an observation in the interval
    push Not at hex
    by_contra! hno
    have k0 (i : Fin n) : X i ∉ Ioo a b := fun hi => by
      obtain ⟨s, hs, -⟩ := hno i 0 hi; exact hex s hs
    have k1 : below X (t₁ + 2 * τ) = below X t₁ := by
      refine le_antisymm (Finset.card_le_card fun i hi => ?_) (FreeCuts.below_mono X (by linarith))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra! k
      exact k0 i ⟨by linarith, by linarith⟩
    have k2 := d1.2 (t₁ + 2 * τ)
    have k3 := Long.dist_sub hf t₁ (t₁ + 2 * τ)
    rw [← hμd] at k3
    have k4 : dif f X (t₁ + 2 * τ) - dif f X t₁ = -(n * μ) := by
      rw [dif, dif, k1, ← k3]; ring
    rw [k4, abs_neg, abs_of_pos (by positivity)] at k2
    linarith

end TameBins.Base
