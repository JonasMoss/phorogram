module

public import TameBins.SureWeak
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The exponent improves itself

`weak_step` and `weak_all`: `Weak κ` holds for each `κ > 2 / 3`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount hiding flat_piece

variable {κ a : ℝ}

/-- A power times an exponential of a power, against an exponential of a smaller power. -/
theorem absorb (A : ℝ) {d e c : ℝ} (hd : 0 < d) (hc : 0 < c) (hce : c < e) :
    ∀ᶠ x : ℝ in atTop, A * x * Real.exp (-(d * x ^ e)) ≤ Real.exp (-(x ^ c)) / 4 := by
  have he : 0 < e := hc.trans hce
  have h1 := (isLittleO_log_rpow_atTop he).bound (show 0 < d / 4 by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, x ^ c ≤ d / 4 * x ^ e := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hce)).eventually_ge_atTop (4 / d),
      eventually_gt_atTop 0] with x h3 h4
    have h5 : x ^ e = x ^ (e - c) * x ^ c := by rw [← Real.rpow_add h4]; ring_nf
    have h6 : 1 ≤ d / 4 * x ^ (e - c) := by
      rw [div_le_iff₀ hd] at h3; linarith
    rw [h5, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h6
  have h3 := (tendsto_rpow_atTop he).eventually_ge_atTop (Real.log (4 * (|A| + 1)) / (d / 4))
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with x g1 g2 g3 g4
  have hx : 0 < x := by linarith
  have hx' : 0 < x ^ e := by positivity
  rw [Real.norm_of_nonneg (Real.log_nonneg g4), Real.norm_of_nonneg hx'.le] at g1
  rw [div_le_iff₀ (by positivity)] at g3
  have hA : 0 < 4 * (|A| + 1) := by positivity
  have h4 : 4 * (|A| + 1) * x * Real.exp (-(d * x ^ e)) ≤ Real.exp (-(x ^ c)) := by
    rw [← Real.exp_log (mul_pos hA hx), ← Real.exp_add, Real.log_mul hA.ne' hx.ne']
    exact Real.exp_le_exp.2 (by nlinarith)
  have h5 : A * x * Real.exp (-(d * x ^ e)) ≤ (|A| + 1) * x * Real.exp (-(d * x ^ e)) := by
    have := le_abs_self A
    gcongr; linarith
  linarith

/-- The conditional mean, if the number of observations is close to its mean. -/
theorem mean_close {k s : ℝ} (hk : 0 ≤ k) (hs : 1 ≤ s) (h : |k - s| ≤ s ^ (2 / 3 : ℝ)) :
    k ^ (2 / 3 : ℝ) + 1 + (k - s) ^ 2 / s ^ (2 / 3 : ℝ) ≤ 4 * s ^ (2 / 3 : ℝ) := by
  have hs0 : 0 < s := by linarith
  have h1 : 1 ≤ s ^ (2 / 3 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have h2 : s ^ (2 / 3 : ℝ) ≤ s := by
    calc s ^ (2 / 3 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
      _ = s := Real.rpow_one s
  have h3 : k ^ (2 / 3 : ℝ) ≤ 2 * s ^ (2 / 3 : ℝ) := by
    calc k ^ (2 / 3 : ℝ) ≤ (2 * s) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hk (by linarith [(abs_le.1 h).2]) (by norm_num)
      _ = 2 ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) := Real.mul_rpow two_pos.le hs0.le
      _ ≤ _ := by
          gcongr
          calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 2 := Real.rpow_one 2
  have h4 : (k - s) ^ 2 / s ^ (2 / 3 : ℝ) ≤ s ^ (2 / 3 : ℝ) := by
    rw [div_le_iff₀ (by positivity), ← sq_abs]
    nlinarith [abs_nonneg (k - s)]
  linarith

/-- The bound of `Weak`, with its constants. -/
def WeakWith (κ C c ν₀ : ℝ) : Prop := ∀ (D : Set ℝ) (f : ℝ → ℝ),
  Density f → D.OrdConnected → ∀ u w, Good f u w → ∀ n : ℕ, ν₀ ≤ size f n u w →
    (samples f n).real {X | ¬AtMost D f (Ico u (u + w)) (C * size f n u w ^ κ) X} ≤
      Real.exp (-(size f n u w ^ c))

/-- One piece, cut into `K` blocks. The sizes of the blocks are between `s₀` and `s₁`. -/
theorem blocks_bound : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {κ C₀ c₀ ν₀ : ℝ}, 0 < C₀ → 0 < c₀ → 1 ≤ ν₀ → 0 ≤ κ →
    WeakWith κ C₀ c₀ ν₀ → ∀ {f : ℝ → ℝ} {D : Set ℝ} {u w s₀ s₁ : ℝ} {n K : ℕ}, Density f →
    D.OrdConnected → Good f u w → 0 < K → ν₀ ≤ s₀ → s₀ ≤ size f n u w / (4 * K) →
    4 * size f n u w / K ≤ s₁ → (samples f n).real {X | ¬AtMost D f (Ico u (u + w))
      (K * ((4 * C₁ + 1) * s₁ ^ (2 / 3 : ℝ))) X} ≤
        K * Real.exp (-(s₀ ^ c₀)) + K * (2 * Real.exp (-(s₀ ^ (1 / 3 : ℝ) / 9))) +
          Real.exp (-(2 * K * s₁ ^ (4 / 3 : ℝ) / (C₀ * s₁ ^ κ) ^ 2)) := by
  classical
  obtain ⟨C₁, hC₁, h₁⟩ := flat_local
  refine ⟨C₁, hC₁, fun {κ C₀ c₀ ν₀} hC₀ hc₀ hν₀ hκ h₀ {f D u w s₀ s₁ n K} hf hD hg hK hs₀ h2 h3 => ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have := hf.prob_samples n
  have := hf.tail
  let v (i : Fin K) : ℝ := u + i * (w / K)
  let d : ℝ := w / K
  let q (i : Fin K) : ℝ := ∫ x in v i..v i + d, f x
  let s (i : Fin K) : ℝ := size f n (v i) d
  have hsq : ∀ i, n * q i = s i := fun i => rfl
  have hB : ∀ i, Good f (v i) d ∧ s₀ ≤ s i ∧ s i ≤ s₁ := fun i => by
    obtain ⟨g1, g2, g3⟩ := hg.block (n := n) hf hK i
    exact ⟨g1, h2.trans g2, g3.trans h3⟩
  have hs1 : ∀ i, 1 ≤ s i := fun i => by linarith [(hB i).2.1]
  have hs₁ : 1 ≤ s₁ := (hs1 ⟨0, hK⟩).trans (hB ⟨0, hK⟩).2.2
  have hs₁0 : 0 < s₁ := by linarith
  have hW : ∀ i, Win f (v i) d (q i) := fun i => (hB i).1.win hf
  choose V V1 V2 V3 V4 using fun i => h₁ hf hD (v i) d (q i) (hW i) (hB i).1.flat n (hs1 i)
  let φ (i : Fin K) : ℝ → ℝ := ext (unitFun f (v i) d (q i))
  set b : ℝ≥0 := ⟨C₀ * s₁ ^ κ, by positivity⟩ with hb
  have hbr : (b : ℝ) = C₀ * s₁ ^ κ := rfl
  have hpr : ∀ i, IsProbabilityMeasure (densLaw (φ i)) := fun i => (hW i).h1.dens.prob
  let R : ℝ := s₁ ^ (2 / 3 : ℝ)
  have hR : 0 < R := by positivity
  let m (i : Fin K) (k : ℕ) : ℝ := if |(k : ℝ) - s i| ≤ s i ^ (2 / 3 : ℝ) then 4 * C₁ * R else b
  have hint : ∀ i k, Integrable (fun y => min (V i k y) b) (iidLaw (densLaw (φ i)) k) := fun i k =>
    (V1 i k).inf (integrable_const _)
  have hm : ∀ i k, (∫ y, min (V i k y) b ∂iidLaw (densLaw (φ i)) k) ≤ m i k := fun i k => by
    simp only [m]
    split_ifs with h
    · refine (integral_mono (hint i k) (V1 i k) fun y => min_le_left _ _).trans ((V2 i k).trans ?_)
      rw [hsq]
      have g1 := mean_close (Nat.cast_nonneg k) (hs1 i) h
      have g2 : s i ^ (2 / 3 : ℝ) ≤ R :=
        Real.rpow_le_rpow (by linarith [hs1 i]) (hB i).2.2 (by norm_num)
      calc _ ≤ C₁ * (4 * s i ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left g1 hC₁.le
        _ ≤ C₁ * (4 * R) := by gcongr
        _ = _ := by ring
    · refine (integral_mono (hint i k) (integrable_const (b : ℝ)) fun y => min_le_right _ _).trans ?_
      simp
  have hH := window_hoeffding (n := n) (f := f) hf (fun i => (hW i).piece) (blocks_disjoint hg.pos)
    (V := fun i k y => min (V i k y) b) (fun i k => (hint i k).aestronglyMeasurable) (b := b)
    (fun i k => by
      filter_upwards [V3 i k] with y hy using ⟨le_min hy b.2, min_le_right _ _⟩)
    (m := m) hm (t := K * R) (by positivity)
  set E₃ := {X : Fin n → ℝ | ∑ i, m i (tally X (Ico (v i) (v i + d))) + K * R ≤
    ∑ i, min (V i _ (sub (v i) d (inside X (Ico (v i) (v i + d))) X)) b}
  let E₁ (i : Fin K) := {X : Fin n → ℝ | ¬AtMost D f (Ico (v i) (v i + d)) (C₀ * s i ^ κ) X}
  let E₂ (i : Fin K) := {X : Fin n → ℝ |
    s i ^ (2 / 3 : ℝ) < |(tally X (Ico (v i) (v i + d)) : ℝ) - s i|}
  have hE₁ : ∀ i, (samples f n).real (E₁ i) ≤ Real.exp (-(s₀ ^ c₀)) := fun i => by
    refine (h₀ D f hf hD _ _ (hB i).1 n (hs₀.trans (hB i).2.1)).trans (Real.exp_le_exp.2 ?_)
    exact neg_le_neg (Real.rpow_le_rpow (by linarith) (hB i).2.1 hc₀.le)
  have hE₂ : ∀ i, (samples f n).real (E₂ i) ≤ 2 * Real.exp (-(s₀ ^ (1 / 3 : ℝ) / 9)) := fun i => by
    have g1 := tally_dev (n := n) (P := tailLaw f) (S := Ico (v i) (v i + d)) measurableSet_Ico
      (by rw [(hB i).1.real hf]; exact hs1 i)
    rw [(hB i).1.real hf] at g1
    refine g1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
    have g2 := Real.rpow_le_rpow (z := (1 / 3 : ℝ)) (by linarith) (hB i).2.1 (by norm_num)
    linarith
  have hE₃ : (samples f n).real E₃ ≤
      Real.exp (-(2 * K * s₁ ^ (4 / 3 : ℝ) / (C₀ * s₁ ^ κ) ^ 2)) := by
    refine hH.trans (le_of_eq ?_)
    congr 1
    have g1 : R ^ 2 = s₁ ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs₁0.le]; norm_num
    push_cast
    rw [hbr, ← g1]
    have : C₀ * s₁ ^ κ ≠ 0 := by positivity
    field_simp
  have hsub : {X : Fin n → ℝ | ¬AtMost D f (Ico u (u + w)) (K * ((4 * C₁ + 1) * R)) X}
      ≤ᵐ[samples f n] ((⋃ i, E₁ i) ∪ ⋃ i, E₂ i) ∪ E₃ := by
    filter_upwards [ae_all_iff.2 V4] with X hX hbad
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    refine hbad ?_
    have e1 : ∀ i, AtMost D f (Ico (v i) (v i + d)) (C₀ * s i ^ κ) X := fun i => not_not.1 (c1 i)
    have e2 : ∀ i, |(tally X (Ico (v i) (v i + d)) : ℝ) - s i| ≤ s i ^ (2 / 3 : ℝ) :=
      fun i => not_lt.1 (c2 i)
    have e3 : ∑ i, min (V i _ (sub (v i) d (inside X (Ico (v i) (v i + d))) X)) b <
        ∑ i, m i (tally X (Ico (v i) (v i + d))) + K * R := not_le.1 c3
    have e4 : ∑ i, m i (tally X (Ico (v i) (v i + d))) = K * (4 * C₁ * R) := by
      simp only [m, e2, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨τ₁, t1, t2⟩ := TameBins.Finite.common_tol (D := D) (f := f) (X := X) Finset.univ fun i _ => e1 i
    obtain ⟨τ₂, t3, t4⟩ := TameBins.Finite.common_tol (D := D) (f := f) (X := X) Finset.univ fun i _ => hX i
    refine ⟨min τ₁ τ₂, lt_min t1 t3, fun B hB' => ?_⟩
    have k1 : ∀ i, (meets X B (Ico (v i) (v i + d)) : ℝ) ≤
        min (V i _ (sub (v i) d (inside X (Ico (v i) (v i + d))) X)) b := fun i => by
      refine le_min (t4 B (hB'.mono (min_le_right _ _)) i (Finset.mem_univ i)) ?_
      refine (t2 B (hB'.mono (min_le_left _ _)) i (Finset.mem_univ i)).trans ?_
      rw [hbr]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hs1 i]) (hB i).2.2 hκ) hC₀.le
    have k2 : (meets X B (Ico u (u + w)) : ℝ) ≤ ∑ i, (meets X B (Ico (v i) (v i + d)) : ℝ) := by
      exact_mod_cast (meets_mono (blocks_cover hg.pos hK)).trans (meets_iUnion X B _)
    have k3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k1 i
    rw [e4] at e3
    calc _ ≤ _ := k2.trans (k3.trans e3.le)
      _ = _ := by ring
  have hU : ∀ (E : Fin K → Set (Fin n → ℝ)) (c : ℝ), (∀ i, (samples f n).real (E i) ≤ c) →
      (samples f n).real (⋃ i, E i) ≤ K * c := fun E c h => by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    simp
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  exact (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (hU _ _ hE₁) (hU _ _ hE₂))) hE₃)

/-- **The step.** Blocks with about `ν ^ a` observations. -/
theorem weak_step (hκ : 0 ≤ κ) (ha : 0 < a) (ha1 : a < 1) (haκ : a * (2 * κ - 1 / 3) < 1)
    (h : Weak κ) : Weak (1 - a / 3) := by
  obtain ⟨C₀, c₀, ν₀, hC₀, hc₀, hν₀, h₀⟩ := h
  obtain ⟨C₁, hC₁, H⟩ := blocks_bound
  set e := 1 - a * (2 * κ - 1 / 3) with he
  have he0 : 0 < e := by linarith
  set c := min (a * c₀) (min (a / 3) e) / 2
  have hm0 : 0 < min (a * c₀) (min (a / 3) e) := lt_min (by positivity) (lt_min (by positivity) he0)
  have hc : 0 < c := by positivity
  have hcm : c < min (a * c₀) (min (a / 3) e) := half_lt_self hm0
  have hc1 : c < a * c₀ := hcm.trans_le (min_le_left _ _)
  have hc2 : c < a / 3 := hcm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : c < e := hcm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set d₁ := (1 / 8 : ℝ) ^ c₀
  set d₂ := (1 / 8 : ℝ) ^ (1 / 3 : ℝ) / 9
  set d₃ := 2 * (4 : ℝ) ^ (4 / 3 - 2 * κ) / C₀ ^ 2
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 0 < d₂ := by positivity
  have hd₃ : 0 < d₃ := by positivity
  obtain ⟨ν₁, hν₁⟩ := eventually_atTop.1 ((absorb 2 hd₁ hc hc1).and ((absorb 4 hd₂ hc hc2).and
    ((absorb 1 hd₃ hc hc3).and (((tendsto_rpow_atTop ha).eventually_ge_atTop (8 * ν₀)).and
      (eventually_ge_atTop 1)))))
  refine ⟨8 * (4 * C₁ + 1), c, max ν₁ 1, by positivity, hc, le_max_right _ _,
    fun D f hf hD u w hg n hn => ?_⟩
  have := hf.prob_samples n
  set ν := size f n u w
  obtain ⟨g1, g2, g3, g4, g5⟩ := hν₁ ν ((le_max_left _ _).trans hn)
  have hν : 0 < ν := by linarith
  set K := ⌈ν ^ (1 - a)⌉₊
  have hp : 1 ≤ ν ^ (1 - a) := Real.one_le_rpow g5 (by linarith)
  have hK1 : ν ^ (1 - a) ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * ν ^ (1 - a) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ ν ^ (1 - a) by positivity)]
  have hK' : (0 : ℝ) < K := by linarith
  have hK : 0 < K := by exact_mod_cast hK'
  have hpa : 0 < ν ^ a := by positivity
  have hsplit : ν ^ (1 - a) * ν ^ a = ν := by
    rw [← Real.rpow_add hν, sub_add_cancel, Real.rpow_one]
  have hKν : (K : ℝ) ≤ 2 * ν := hK2.trans (by
    have : ν ^ (1 - a) ≤ ν ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le g5 (by linarith)
    rw [Real.rpow_one] at this; linarith)
  have hs₀ : ν ^ a / 8 ≤ ν / (4 * K) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hK2 hpa.le]
  have hs₁ : 4 * ν / K ≤ 4 * ν ^ a := by
    rw [div_le_iff₀ hK']
    nlinarith [mul_le_mul_of_nonneg_right hK1 hpa.le]
  have key := H (κ := κ) hC₀ hc₀ hν₀ hκ h₀ hf hD hg hK (by linarith) hs₀ hs₁
  have r1 : (4 * ν ^ a) ^ (2 / 3 : ℝ) ≤ 4 * ν ^ (2 * a / 3) := by
    rw [Real.mul_rpow four_pos.le hpa.le, ← Real.rpow_mul hν.le]
    have : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at this
    rw [show a * (2 / 3) = 2 * a / 3 by ring]
    gcongr
  have r2 : K * ((4 * C₁ + 1) * (4 * ν ^ a) ^ (2 / 3 : ℝ)) ≤
      8 * (4 * C₁ + 1) * ν ^ (1 - a / 3) := by
    have h1 : ν ^ (1 - a / 3) = ν ^ (1 - a) * ν ^ (2 * a / 3) := by
      rw [← Real.rpow_add hν]; congr 1; ring
    calc _ ≤ 2 * ν ^ (1 - a) * ((4 * C₁ + 1) * (4 * ν ^ (2 * a / 3))) := by gcongr
      _ = _ := by rw [h1]; ring
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (key.trans ?_)
  · exact fun X (hX : ¬_) h1 => hX (AtMost.mono h1 subset_rfl r2)
  have q1 : K * Real.exp (-((ν ^ a / 8) ^ c₀)) ≤ Real.exp (-(ν ^ c)) / 4 := by
    have h1 : (ν ^ a / 8) ^ c₀ = d₁ * ν ^ (a * c₀) := by
      rw [div_eq_mul_one_div, Real.mul_rpow hpa.le (by norm_num), ← Real.rpow_mul hν.le, mul_comm]
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hKν (Real.exp_pos _).le).trans g1
  have q2 : K * (2 * Real.exp (-((ν ^ a / 8) ^ (1 / 3 : ℝ) / 9))) ≤ Real.exp (-(ν ^ c)) / 4 := by
    have h1 : (ν ^ a / 8) ^ (1 / 3 : ℝ) / 9 = d₂ * ν ^ (a / 3) := by
      rw [div_eq_mul_one_div (ν ^ a), Real.mul_rpow hpa.le (by norm_num), ← Real.rpow_mul hν.le,
        show a * (1 / 3) = a / 3 by ring]
      ring
    rw [h1]
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right
      (show 2 * (K : ℝ) ≤ 4 * ν by linarith) (Real.exp_pos _).le).trans g2)
  have q3 : Real.exp (-(2 * K * (4 * ν ^ a) ^ (4 / 3 : ℝ) / (C₀ * (4 * ν ^ a) ^ κ) ^ 2)) ≤
      Real.exp (-(ν ^ c)) / 4 := by
    have h0 : 0 < 4 * ν ^ a := by positivity
    have h1 : (4 * ν ^ a) ^ (4 / 3 : ℝ) / ((4 * ν ^ a) ^ κ) ^ 2 =
        4 ^ (4 / 3 - 2 * κ) * ν ^ (a * (4 / 3 - 2 * κ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_sub h0,
        Real.mul_rpow four_pos.le hpa.le, ← Real.rpow_mul hν.le]
      push_cast; ring_nf
    have h2 : 2 * K * (4 * ν ^ a) ^ (4 / 3 : ℝ) / (C₀ * (4 * ν ^ a) ^ κ) ^ 2 =
        K * (d₃ * ν ^ (a * (4 / 3 - 2 * κ))) := by
      rw [mul_pow, show 2 * K * (4 * ν ^ a) ^ (4 / 3 : ℝ) / (C₀ ^ 2 * ((4 * ν ^ a) ^ κ) ^ 2) =
        2 * K / C₀ ^ 2 * ((4 * ν ^ a) ^ (4 / 3 : ℝ) / ((4 * ν ^ a) ^ κ) ^ 2) by
          rw [div_mul_div_comm], h1]
      simp only [d₃]; ring
    have h3 : d₃ * ν ^ e ≤ K * (d₃ * ν ^ (a * (4 / 3 - 2 * κ))) := by
      have h4 : ν ^ e = ν ^ (1 - a) * ν ^ (a * (4 / 3 - 2 * κ)) := by
        rw [← Real.rpow_add hν, he]; congr 1; ring
      rw [h4, mul_left_comm]
      gcongr
    rw [h2]
    refine (Real.exp_le_exp.2 (neg_le_neg h3)).trans (le_trans ?_ g3)
    rw [one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le g5
  linarith [Real.exp_pos (-(ν ^ c))]

/-- **A weak bound with exponential failure**, for each exponent above `2 / 3`. -/
theorem weak_all {κ : ℝ} (hκ : 2 / 3 < κ) : Weak κ := by
  by_contra hcon
  let T : Set ℝ := {κ | Weak κ}
  have hlow : ∀ x ∈ T, κ < x := fun x hx => by
    by_contra h1; exact hcon (Weak.mono hx (not_lt.1 h1))
  have hT1 : (1 : ℝ) ∈ T := weak_one
  have hbd : BddBelow T := ⟨κ, fun x hx => (hlow x hx).le⟩
  set σ := sInf T
  have h1 : κ ≤ σ := le_csInf ⟨1, hT1⟩ fun x hx => (hlow x hx).le
  have h2 : σ ≤ 1 := csInf_le hbd hT1
  have h3 : 0 < 2 * σ - 1 / 3 := by linarith
  have h4 : 3 * (1 - σ) < 1 / (2 * σ - 1 / 3) := by
    rw [lt_div_iff₀ h3]
    nlinarith [mul_pos (show 0 < 3 * σ - 2 by linarith) (show 0 < 2 * σ - 1 by linarith)]
  obtain ⟨a, h5, h6⟩ := exists_between h4
  have ha : 0 < a := by linarith
  rw [lt_div_iff₀ h3] at h6
  have ha1 : a < 1 := by nlinarith
  have h7 : σ < (1 / a + 1 / 3) / 2 := by
    have : 2 * σ - 1 / 3 < 1 / a := by rw [lt_div_iff₀ ha]; linarith
    linarith
  obtain ⟨x, hx, h8⟩ := exists_lt_of_csInf_lt ⟨1, hT1⟩ h7
  have h9 : a * (2 * x - 1 / 3) < 1 := by
    have : 2 * x - 1 / 3 < 1 / a := by linarith
    rw [lt_div_iff₀ ha] at this; linarith
  have h10 := csInf_le hbd (weak_step (by linarith [hlow x hx]) ha ha1 h9 hx)
  linarith

end TameBins.Sure
