import Greedy.GrownRate
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The rate for trees whose bins have the right size

`core` combines the bias, the noise envelope, the price and the rare event.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f g : ℝ → ℝ}

/-- n^(1/3) as a number t with t^3 = n. -/
theorem cube_root (n : ℕ) : ((n:ℝ)^(1/3:ℝ))^3 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num

theorem tail_arith {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    2 * Real.exp (-(κ*t)) ≤ 2 * (Nat.factorial 33 : ℝ) / κ^33 / (t^3)^11 := by
  have h := Real.pow_div_factorial_le_exp (κ*t) (by positivity) 33
  rw [Real.exp_neg]
  have h1 : (Real.exp (κ*t))⁻¹ ≤ ((κ*t)^33 / (Nat.factorial 33 : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) h
  refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans (le_of_eq ?_)
  field_simp

/-- The rare event costs at most a multiple of 1/n. -/
theorem rare_arith {n : ℕ} (hn : 1 ≤ n) {c h ε F p : ℝ} (hc : 0 < c) (hh : 0 < h) (hε : 0 < ε)
    (hF : 0 ≤ F) (hch : c ≤ h * (n:ℝ)^(1/3:ℝ))
    (hp : p ≤ 2 * Real.exp (-2 * (n:ℝ) * (ε*h/4)^2)) :
    p * (2/h + 2*(n:ℝ)^10 + 2*F) ≤
      2 * (Nat.factorial 33 : ℝ) / (ε^2*c^2/8)^33 * (2/c + 2 + 2*F) * (1/n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht3 := cube_root n
  have t1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  generalize (n:ℝ)^(1/3:ℝ) = t at *
  have ht : 0 < t := by linarith
  have p1 : p ≤ 2 * (Nat.factorial 33 : ℝ) / (ε^2*c^2/8)^33 / (n:ℝ)^11 := by
    refine hp.trans ?_
    rw [← ht3]
    refine le_trans ?_ (tail_arith (by positivity) ht)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have : c^2 * t ≤ t^3 * h^2 := by
      have := pow_le_pow_left₀ hc.le hch 2
      nlinarith [mul_le_mul_of_nonneg_right this ht.le]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ε)]
  have p2 : 2/h + 2*(n:ℝ)^10 + 2*F ≤ (2/c + 2 + 2*F) * (n:ℝ)^10 := by
    have q1 : t ≤ (n:ℝ)^10 := by
      rw [← ht3, ← pow_mul]; exact le_self_pow₀ t1 (by norm_num)
    have q2 : 2/h ≤ 2/c * (n:ℝ)^10 := by
      have : 2/h ≤ 2/c * t := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hh hc]; nlinarith
      exact this.trans (by gcongr)
    have q3 : 1 ≤ (n:ℝ)^10 := one_le_pow₀ hn1
    have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 2*F)
    linarith
  calc _ ≤ 2 * (Nat.factorial 33 : ℝ) / (ε^2*c^2/8)^33 / (n:ℝ)^11 *
        ((2/c + 2 + 2*F) * (n:ℝ)^10) := by gcongr
    _ = _ := by field_simp

theorem mean_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V Q : Ω → ℝ} {D : Set Ω} (hV : Integrable V μ) (hQ : Integrable Q μ) (hD : MeasurableSet D)
    (u b q : ℝ) : Integrable (fun Y => u + 2 * V Y + D.indicator (fun _ => b) Y + q * Q Y) μ ∧
      ∫ Y, u + 2 * V Y + D.indicator (fun _ => b) Y + q * Q Y ∂μ =
        u + 2 * ∫ Y, V Y ∂μ + μ.real D * b + q * ∫ Y, Q Y ∂μ := by
  have i1 : Integrable (fun Y => u + 2 * V Y) μ := (integrable_const _).add (hV.const_mul 2)
  have i2 : Integrable (fun Y => D.indicator (fun _ => b) Y) μ := (integrable_const _).indicator hD
  have i3 : Integrable (fun Y => u + 2 * V Y + D.indicator (fun _ => b) Y) μ := i1.add i2
  refine ⟨i3.add (hQ.const_mul _), ?_⟩
  rw [integral_add i3 (hQ.const_mul _), integral_add i1 i2,
    integral_add (integrable_const _) (hV.const_mul 2), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_indicator_const _ hD, smul_eq_mul]

theorem core (hf : Dens f g) {c a C ε lam : ℝ} (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (hlam : 0 ≤ lam) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ h : ℝ,
      c ≤ h * (n:ℝ)^(1/3:ℝ) → h ≤ 1 → ∃ B : (Fin n → ℝ) → ℝ,
        Integrable B (iidLaw (densLaw f) n) ∧ ∫ Y, B Y ∂iidLaw (densLaw f) n ≤ K * h^2 ∧
        ∀ᵐ Y ∂iidLaw (densLaw f) n, ∀ (l r : Cut (List.ofFn Y)) (P G : Tree (List.ofFn Y))
          (s : Cut (List.ofFn Y) → Cut (List.ofFn Y) → ℝ), Root l r →
          (s = lsScore ∨ s = logScore) → Near s lam l P G r →
          Leaves (fun l r => l.x < r.x) l G r →
          Leaves (fun l r => h ≤ r.x - l.x ∨ l.k + 4 ≤ r.k) l P r →
          (Good f (List.ofFn Y) (ε*h) →
            Leaves (fun l r => a*h ≤ r.x - l.x ∧ r.x - l.x ≤ C*h) l G r) →
          P.sum (fun l r => loss f l [] r) l r ≤ B Y := by
  have hprob := hf.prob
  obtain ⟨A, hA, w₀, hw₀, hw₁, noise⟩ := tree_noise hf
  obtain ⟨C4, hC4, hpairs⟩ := pairs_mean hf
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  set E := ∫ x in (0:ℝ)..1, g x ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set F2 := ∫ x in (0:ℝ)..1, f x ^ 2
  have hF2 : 0 ≤ F2 := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set M := max 1 (S + ε/a)
  have hM : 1 ≤ M := le_max_left _ _
  set K5 := 2 * (Nat.factorial 33 : ℝ) / (ε^2*c^2/8)^33 * (2/c + 2 + 2*F2)
  have hK5 : 0 ≤ K5 := by positivity
  set K := 2*C^2*E + 2*A*(1/(a*c^3) + 1/(w₀*c^3)) + 4*M*lam/(a*c^3) + K5/c^3 + 2*C4/c^3
  have hlarge : ∀ᶠ n : ℕ in atTop, max 1 (max (2/(ε*c)) (max (1/(a*c)) (1/w₀))) ≤
      (n:ℝ)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  refine ⟨K, max N 2, by positivity, fun n hn h hch h1 => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have := NeZero.of_pos (show 0 < n by omega)
  have hbig := hN n ((le_max_left _ _).trans hn)
  have ht3 := cube_root n
  set t := (n:ℝ)^(1/3:ℝ)
  simp only [max_le_iff] at hbig
  obtain ⟨t1, t2, t3, t4⟩ := hbig
  have ht : 0 < t := by linarith
  have hh : 0 < h := by
    by_contra hneg
    nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hneg)) ht.le]
  have hn0 : (0:ℝ) < n := by rw [← ht3]; positivity
  have hn1 : (1:ℝ) ≤ n := by rw [← ht3]; exact one_le_pow₀ t1
  rw [div_le_iff₀ (by positivity)] at t2 t3 t4
  have htt : t ≤ t^2 := by nlinarith
  -- 1/n against h^2
  have hc3 : c^3 ≤ h^3 * n := by
    rw [← ht3, ← mul_pow]; exact pow_le_pow_left₀ hc.le hch 3
  have hinv : 1/(n:ℝ) ≤ h^3/c^3 := by
    rw [div_le_div_iff₀ hn0 (by positivity)]; linarith
  have h32 : h^3 ≤ h^2 := pow_le_pow_of_le_one hh.le h1 (by norm_num)
  have hinv2 : 1/(n:ℝ) ≤ h^2/c^3 := hinv.trans (by gcongr)
  have hnh : c * t^2 ≤ n * h := by
    rw [← ht3]; nlinarith [mul_le_mul_of_nonneg_right hch (sq_nonneg t)]
  -- the least width for the noise
  set w := min (a*h) w₀
  have hw : 0 < w := lt_min (by positivity) hw₀
  have hnw : 1 ≤ n*w := by
    unfold w
    rw [mul_min_of_nonneg _ _ hn0.le]
    refine le_min ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left hnh ha.le, mul_le_mul_of_nonneg_left htt (by positivity : 0 ≤ a*c)]
    · have : t ≤ n := by rw [← ht3]; nlinarith [mul_le_mul_of_nonneg_left htt ht.le]
      nlinarith
  obtain ⟨V, hVi, hVm, hV⟩ := noise n hn2 w hw (min_le_right _ _) hnw
  obtain ⟨hQi, hQm⟩ := hpairs n
  set D : Set (Fin n → ℝ) := {Y | ε*h/4 < discrepancy (densLaw f) Y}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (measurable_discrepancy _)
  have hbad : 0 ≤ 2/h + 2*(n:ℝ)^10 + 2*F2 := by positivity
  obtain ⟨j1, j2⟩ := mean_split hVi hQi hD (2*C^2*E*h^2 + 4*M*lam/(n*(a*h)))
    (2/h + 2*(n:ℝ)^10 + 2*F2) (2/(n:ℝ)^5)
  refine ⟨_, j1, ?_, ?_⟩
  · rw [j2]
    clear j1 j2 hV noise hpairs
    have b1 : 4*M*lam/(n*(a*h)) ≤ 4*M*lam/(a*c^3) * h^2 := by
      have e : 4*M*lam/(n*(a*h)) = 4*M*lam/(a*h) * (1/n) := by field_simp
      rw [e]
      refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans (le_of_eq ?_)
      field_simp
    have b2 : A/(n*w) ≤ A*(1/(a*c^3) + 1/(w₀*c^3)) * h^2 := by
      have e : A/(n*w) = A * (1/w) * (1/n) := by field_simp
      have e1 : 1/w ≤ 1/(a*h) + 1/w₀ := by
        rcases min_choice (a*h) w₀ with h' | h' <;> unfold w <;> rw [h']
        · linarith [show 0 ≤ 1/w₀ by positivity]
        · linarith [show 0 ≤ 1/(a*h) by positivity]
      rw [e]
      calc _ ≤ A * (1/(a*h) + 1/w₀) * (h^3/c^3) := by gcongr
        _ = A * (1/(a*c^3) * h^2 + 1/(w₀*c^3) * h^3) := by field_simp
        _ ≤ A * (1/(a*c^3) * h^2 + 1/(w₀*c^3) * h^2) := by gcongr
        _ = _ := by ring
    have b3 : (iidLaw (densLaw f) n).real D * (2/h + 2*(n:ℝ)^10 + 2*F2) ≤ K5/c^3 * h^2 := by
      refine (rare_arith (by omega) hc hh hε hF2 hch (dkw (densLaw f) (by positivity))).trans ?_
      calc _ ≤ K5 * (h^2/c^3) := by gcongr
        _ = _ := by ring
    have b4 : 2/(n:ℝ)^5 * ∫ Y, pairs Y ∂iidLaw (densLaw f) n ≤ 2*C4/c^3 * h^2 := by
      calc _ ≤ 2/(n:ℝ)^5 * (C4 * (n:ℝ)^4) := by gcongr
        _ = 2*C4*(1/n) := by field_simp
        _ ≤ 2*C4*(h^2/c^3) := by gcongr
        _ = _ := by ring
    have b2' := hVm.trans b2
    have e : K * h^2 = 2*C^2*E*h^2 + 4*M*lam/(a*c^3)*h^2 +
        2*(A*(1/(a*c^3) + 1/(w₀*c^3)) * h^2) + K5/c^3 * h^2 + 2*C4/c^3 * h^2 := by
      unfold K; ring
    rw [e]
    linarith
  · have hns : NullSingletonClass (densLaw f) := ⟨fun x =>
      ((withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (μ := volume) x)⟩
    filter_upwards [hV, pi_ae_injective (μ := densLaw f) n] with Y hVY hinj
    intro l r P G s hR hs hN hG hsafe hgeo
    have hX : List.ofFn Y ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp at this; omega
    have hlen : ((List.ofFn Y).length : ℝ) = n := by simp
    have p0 : 0 ≤ V Y := by
      refine le_trans ?_ (hVY l r .leaf hR ?_)
      · simp only [Tree.sum, hR.left, hR.right]
        positivity
      · change w ≤ r.x - l.x
        rw [hR.left, hR.right, sub_zero]
        exact (min_le_right _ _).trans hw₁
    have p1 : 0 ≤ 2*C^2*E*h^2 + 4*M*lam/(n*(a*h)) := by positivity
    have p2 := pairs_nonneg Y
    have p3 : 0 ≤ 2/(n:ℝ)^5 * pairs Y := by positivity
    by_cases hY : Y ∈ D
    · -- the rare event
      have hP := hG.prune_lt hN.1
      have hZ : Leaves (fun l r => 1/(r.x - l.x) ≤ 1/h + (1/(n:ℝ)^5 * pairs Y + (n:ℝ)^10)) l P r := by
        refine (hP.and hsafe).mono fun l r h => ?_
        obtain ⟨h1, h2 | h2⟩ := h
        · have := one_div_le_one_div_of_le hh h2
          have : 0 ≤ 1/(n:ℝ)^5 * pairs Y + (n:ℝ)^10 := by positivity
          linarith
        · have := short_bin_inv hinj h1 h2 (δ := 1/(n:ℝ)^5) (by positivity)
          have e : 1/(1/(n:ℝ)^5)^2 = (n:ℝ)^10 := by field_simp
          rw [e] at this
          have : 0 ≤ 1/h := by positivity
          linarith
      have h3 := crude hf.cont hX hR hP hZ
      rw [indicator_of_mem hY]
      have e : 2 * (1/h + (1/(n:ℝ)^5 * pairs Y + (n:ℝ)^10)) =
        2/h + 2*(n:ℝ)^10 + 2/(n:ℝ)^5 * pairs Y := by ring
      rw [e] at h3
      linarith
    · -- the good event
      have hgood : Good f (List.ofFn Y) (ε*h) := by
        refine good_of_dkw hf hinj (not_lt.mp hY) ?_
        rw [div_le_div_iff₀ hn0 two_pos]
        nlinarith [mul_le_mul_of_nonneg_left hnh hε.le,
          mul_le_mul_of_nonneg_left htt (by positivity : 0 ≤ ε*c)]
      have hG2 := hgeo hgood
      have hG3 : Leaves (fun l r => a*h ≤ r.x - l.x) l G r := hG2.mono fun _ _ h => h.1
      have hah : 0 < a*h := by positivity
      have hS : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → prim f y - prim f x ≤ S * (y - x) :=
        fun x y => SharpRisk.dens_mass_le hf
      have hM' : Leaves (fun l r => l.x < r.x ∧ height l r ≤ M) l G r := by
        refine (heights hah hgood hS hR.left.ge hR.right.le hG3).mono
          fun l r h => ⟨h.1, h.2.trans ?_⟩
        rw [mul_div_mul_right _ _ hh.ne']
        exact le_max_right _ _
      have h2 := price_loss hf.cont hX hs hM hlam hah hR hN hM' hG3
      have h3 := fine_loss hf hR ((hG.and hG2).mono fun l r h => ⟨h.1, h.2.2⟩)
      have h4 := hVY l r G hR (hG3.mono fun l r h => (min_le_left _ _).trans h)
      rw [hlen] at h2
      rw [indicator_of_notMem hY]
      have e : (C*h)^2 * E = C^2*E*h^2 := by ring
      rw [e] at h3
      linarith

end GrownTree
