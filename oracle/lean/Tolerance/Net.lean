module

public import Tolerance.NetCount
import Mathlib.Tactic

/-! # The net lemma

Curves of energy D X² with at most θ X knots are described up to an error 3/2 by a fixed countable
family with weights. The weight of the member that belongs to the curve is at least e^{-εX}, apart
from a factor for the value at the origin. The knots are the points at which the curve may stop to
be of the affine kind, that is, u t + m t = α + β ψ t for a fixed function ψ. -/

open Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {u ψ : ℝ → ℝ} {D X R₀ E m : ℝ} {P : Finset ℝ} {N₀ : ℕ}

theorem weighted_geom (N : ℕ) :
    ∑ j ∈ Finset.range N, (2:ℝ)^j*((N:ℝ)-j) = 2*2^N - N - 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have h1 : ∑ j ∈ Finset.range N, (2:ℝ)^j*(((N+1:ℕ):ℝ)-j) =
        ∑ j ∈ Finset.range N, (2:ℝ)^j*((N:ℝ)-j) + ∑ j ∈ Finset.range N, (2:ℝ)^j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    have h2 : ∑ j ∈ Finset.range N, (2:ℝ)^j = 2^N - 1 := by
      have := geom_sum_mul (2:ℝ) N; linarith
    rw [Finset.sum_range_succ, h1, h2, ih]; push_cast; ring

theorem half_geom (N : ℕ) : ∑ i ∈ Finset.range N, 1/(2:ℝ)^i ≤ 2 := by
  have h1 : ∑ i ∈ Finset.range N, 1/(2:ℝ)^i = 2 - 2/2^N := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  rw [h1]; linarith [show (0:ℝ) < 2/2^N by positivity]

/-- The first levels, on which all cells are split. -/
theorem sum_low (hD : 0 ≤ D) (hu : HasEnergyOn u 0 1 (D*X^2)) (hR : 1 ≤ R₀)
    (h1 : R₀*2^N₀ ≤ X) (h2 : X ≤ 2*R₀*2^N₀) :
    ∑ j ∈ Finset.range N₀, levelCost u (Rule u P N₀) 0 0 j ≤
      X/R₀*(43+4*D+2*log (2*R₀)) := by
  have hR0 : 0 < R₀ := by linarith
  have hp (j : ℕ) : (0:ℝ) < 2^j := by positivity
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h1
  have hL : 0 ≤ log (2*R₀) := log_nonneg (by linarith)
  have h3 (j : ℕ) (hj : j ∈ Finset.range N₀) : levelCost u (Rule u P N₀) 0 0 j ≤
      2^j*(39+4*D+2*log (2*R₀)) + 2*(2^j*((N₀:ℝ)-j)) := by
    have hj := Finset.mem_range.mp hj
    have h4 : 1 ≤ X/2^j := by
      rw [le_div_iff₀ (hp j), one_mul]
      calc (2:ℝ)^j ≤ 2^N₀ := pow_le_pow_right₀ (by norm_num) hj.le
        _ ≤ R₀*2^N₀ := le_mul_of_one_le_left (hp _).le hR
        _ ≤ X := h1
    have h5 := level_low (P := P) (N₀ := N₀) hu (j := j) (one_le_pow₀ h4 : 1 ≤ (X/2^j)^2)
    have h6 : 4*(D*X^2)/((X/2^j)^2*2^j) = 2^j*(4*D) := by field_simp
    have h7 : log ((X/2^j)^2) ≤ 2*log (2*R₀) + 2*((N₀:ℝ)-j) := by
      rw [log_pow]
      have h8 : X/2^j ≤ 2*R₀*2^(N₀-j) := by
        rw [div_le_iff₀ (hp j), mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]; exact h2
      have h9 := log_le_log (by linarith) h8
      rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_sub hj.le] at h9
      have h10 : ((N₀:ℝ)-j)*log 2 ≤ (N₀:ℝ)-j := by
        have : (0:ℝ) ≤ (N₀:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj.le)
        have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        nlinarith
      push_cast; linarith
    rw [h6] at h5
    have := mul_le_mul_of_nonneg_left h7 (hp j).le
    linarith
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, weighted_geom]
  have h4 : ∑ j ∈ Finset.range N₀, (2:ℝ)^j = 2^N₀ - 1 := by
    have := geom_sum_mul (2:ℝ) N₀; linarith
  have h5 : (2:ℝ)^N₀ ≤ X/R₀ := by rw [le_div_iff₀ hR0]; linarith
  rw [h4]
  have h6 : 0 ≤ 43+4*D+2*log (2*R₀) := by positivity
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  have h8 : (0:ℝ) ≤ N₀ := Nat.cast_nonneg _
  nlinarith

/-- The next p levels. -/
theorem sum_mid (hD : 0 ≤ D) (hu : HasEnergyOn u 0 1 (D*X^2)) (hR : 1 ≤ R₀)
    (h1 : R₀*2^N₀ ≤ X) (h2 : X ≤ 2*R₀*2^N₀) (p : ℕ) :
    ∑ i ∈ Finset.range p, levelCost u (Rule u P N₀) 0 0 (N₀+i) ≤
      p*(P.card*(39+2*log R₀)) + 16*D*X/R₀ := by
  have hR0 : 0 < R₀ := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h1
  have h3 (i : ℕ) (_ : i ∈ Finset.range p) : levelCost u (Rule u P N₀) 0 0 (N₀+i) ≤
      P.card*(39+2*log R₀) + 8*D*X/R₀*(1/2^i) := by
    have h4 := level_mid (P := P) hu (Nat.le_add_right N₀ i) (one_le_pow₀ hR : 1 ≤ R₀^2)
    rw [log_pow] at h4
    have h5 : 4*(D*X^2)/(R₀^2*2^(N₀+i)) ≤ 8*D*X/R₀*(1/2^i) := by
      rw [pow_add]
      calc 4*(D*X^2)/(R₀^2*(2^N₀*2^i)) = 4*D*X/(R₀^2*2^N₀*2^i)*X := by ring
        _ ≤ 4*D*X/(R₀^2*2^N₀*2^i)*(2*R₀*2^N₀) := by gcongr
        _ = _ := by field_simp; ring
    push_cast at h4
    linarith
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have h6 : 0 ≤ 8*D*X/R₀ := by positivity
  have h7 := mul_le_mul_of_nonneg_left (half_geom p) h6
  have h8 : 8*D*X/R₀*2 = 16*D*X/R₀ := by ring
  linarith

/-- The last levels. -/
theorem sum_high (hD : 0 ≤ D) (hu : HasEnergyOn u 0 1 (D*X^2)) (hR : 1 ≤ R₀)
    (h1 : R₀*2^N₀ ≤ X) (h2 : X ≤ 2*R₀*2^N₀) (p J : ℕ) :
    ∑ i ∈ Finset.range J, levelCost u (Rule u P N₀) 0 0 (N₀+p+i) ≤ 172*D*X*R₀/2^p := by
  have hR0 : 0 < R₀ := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h1
  have h3 (i : ℕ) (_ : i ∈ Finset.range J) : levelCost u (Rule u P N₀) 0 0 (N₀+p+i) ≤
      86*D*X*R₀/2^p*(1/2^i) := by
    refine (level_high (P := P) hu (show N₀ ≤ N₀+p+i by omega)).trans ?_
    rw [pow_add, pow_add]
    calc 43*(D*X^2)/(2^N₀*2^p*2^i) = 43*D*X/(2^N₀*2^p*2^i)*X := by ring
      _ ≤ 43*D*X/(2^N₀*2^p*2^i)*(2*R₀*2^N₀) := by gcongr
      _ = _ := by field_simp; ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum]
  have h7 := mul_le_mul_of_nonneg_left (half_geom J) (by positivity : 0 ≤ 86*D*X*R₀/2^p)
  have h8 : 86*D*X*R₀/2^p*2 = 172*D*X*R₀/2^p := by ring
  linarith

/-- The cost of the tree is at most ε X if there are at most θ X knots. -/
theorem tree_total (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) : ∃ θ X₀ : ℝ, 0 < θ ∧ 1 ≤ X₀ ∧
    ∀ X, X₀ ≤ X → ∀ (u : ℝ → ℝ) (P : Finset ℝ), HasEnergyOn u 0 1 (D*X^2) → P.card ≤ θ*X →
    ∃ N₀ : ℕ, (2:ℝ)^N₀ ≤ X ∧ ∀ J, treeCost u (Rule u P N₀) J 0 0 ≤ log 4 + ε*X := by
  -- the choice of R₀
  obtain ⟨R₀, hR, h1⟩ : ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      (43+4*D+2*log (2*R₀))/R₀ + 16*D/R₀ ≤ ε/3 := by
    have t1 : Filter.Tendsto (fun x : ℝ => log (2*x)/x) Filter.atTop (nhds 0) := by
      have := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (Filter.tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
      have h2 := this.const_mul 2
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      simp only [Function.comp, id]; field_simp
    have t2 : Filter.Tendsto (fun x : ℝ => (43+20*D)/x + 2*(log (2*x)/x)) Filter.atTop
        (nhds 0) := by
      have := (Filter.tendsto_id.const_div_atTop (43+20*D)).add (t1.const_mul 2)
      simpa using this
    obtain ⟨R, h2, h3⟩ := ((t2.eventually_le_const (show 0 < ε/3 by positivity)).and
      (Filter.eventually_ge_atTop 1)).exists
    refine ⟨R, h3, le_of_eq_of_le ?_ h2⟩
    ring
  have hR0 : 0 < R₀ := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℕ, 172*D*R₀/2^p ≤ ε/3 := by
    obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (172*D*R₀/(ε/3)) (show (1:ℝ) < 2 by norm_num)
    refine ⟨p, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hp
    rw [div_le_iff₀ (by positivity)]; linarith
  have hL : 0 ≤ log R₀ := log_nonneg hR
  let K := p*(39+2*log R₀)
  have hK : 0 ≤ K := by positivity
  refine ⟨ε/3/(K+1), R₀, by positivity, hR, fun X hX u P hu hP => ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨N₀, h2, h3⟩ := exists_nat_pow_near (show 1 ≤ X/R₀ by rwa [one_le_div hR0])
    (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ hR0] at h2
  rw [div_lt_iff₀ hR0, pow_succ] at h3
  refine ⟨N₀, le_trans (le_mul_of_one_le_right (by positivity) hR) h2, fun J => ?_⟩
  unfold treeCost
  gcongr
  have s1 := sum_low (P := P) hD hu hR (by linarith) (by linarith)
  have s2 := sum_mid (P := P) hD hu hR (by linarith) (by linarith) p
  have s3 := sum_high (P := P) hD hu hR (by linarith) (by linarith) p J
  have s4 : ∑ e ∈ Finset.range J, levelCost u (Rule u P N₀) 0 0 e ≤
      ∑ e ∈ Finset.range (N₀+p+J), levelCost u (Rule u P N₀) 0 0 e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun e _ _ => levelCost_nonneg u _ _ _ _
  rw [Finset.sum_range_add, Finset.sum_range_add] at s4
  have a1 := mul_le_mul_of_nonneg_left h1 hX0.le
  have a2 := mul_le_mul_of_nonneg_left hp hX0.le
  have a3 : p*(P.card*(39+2*log R₀)) ≤ ε/3*X := by
    calc p*(P.card*(39+2*log R₀)) = P.card*K := by simp only [K]; ring
      _ ≤ ε/3/(K+1)*X*K := by gcongr
      _ = ε/3*X*(K/(K+1)) := by ring
      _ ≤ ε/3*X := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr (by linarith))
  have e1 : X/R₀*(43+4*D+2*log (2*R₀)) + 16*D*X/R₀ =
      X*((43+4*D+2*log (2*R₀))/R₀ + 16*D/R₀) := by ring
  have e2 : 172*D*X*R₀/2^p = X*(172*D*R₀/2^p) := by ring
  rw [e2] at s3
  linarith

/-- **The net lemma.** -/
theorem net_exists (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) : ∃ θ X₀ : ℝ, 0 < θ ∧ 1 ≤ X₀ ∧
    ∀ X, X₀ ≤ X → ∀ J : ℕ, (D+1)*X^2 < 2^J → ∀ (ψ : ℝ → ℝ) (m : ℝ), StrictMonoOn ψ (Icc 0 1) →
    ∃ (ι : Type) (_ : Countable ι) (V : ι → ℝ → ℝ) (W : ι → ℝ≥0∞), ∑' i, W i ≤ 1 ∧
    ∀ (u : ℝ → ℝ) (P : Finset ℝ), HasEnergyOn u 0 1 (D*X^2) → P.card ≤ θ*X →
      (∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ p ∈ P, p ∉ Ioo a b) →
        ∃ α β : ℝ, ∀ t ∈ Icc a b, u t + m*t = α + β*ψ t) →
      ∃ i, (∀ t ∈ Ico (0:ℝ) 1, |u t - V i t| ≤ 3/2) ∧
        ENNReal.ofReal (exp (-(ε*X + log (36+4*u 0^2)))) ≤ W i := by
  obtain ⟨θ, X₁, hθ, hX₁, h⟩ := tree_total hD (half_pos hε)
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ, ∀ X, X₂ ≤ X → log 4 + log (36+4*(D*X^2)) ≤ ε/2*X := by
    have t1 : Filter.Tendsto (fun x : ℝ => log x/x) Filter.atTop (nhds 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have t2 : Filter.Tendsto (fun x : ℝ => (log 4 + log (36+4*D))/x + 2*(log x/x)) Filter.atTop
        (nhds 0) := by
      have := (Filter.tendsto_id.const_div_atTop (log 4 + log (36+4*D))).add (t1.const_mul 2)
      simpa using this
    obtain ⟨X₂, h2⟩ := Filter.eventually_atTop.mp ((t2.eventually_le_const
      (show 0 < ε/2 by positivity)).and (Filter.eventually_ge_atTop 1))
    refine ⟨X₂, fun X hX => ?_⟩
    obtain ⟨h3, h4⟩ := h2 X hX
    have hX0 : 0 < X := by linarith
    have h5 : log (36+4*(D*X^2)) ≤ log (36+4*D) + 2*log X := by
      have : log ((36+4*D)*X^2) = log (36+4*D) + 2*log X := by
        rw [log_mul (by positivity) (by positivity), log_pow]; norm_num
      rw [← this]
      refine log_le_log (by positivity) ?_
      nlinarith [one_le_pow₀ (n := 2) h4]
    have h6 := mul_le_mul_of_nonneg_right h3 hX0.le
    have h7 : ((log 4 + log (36+4*D))/X + 2*(log X/X))*X = log 4 + log (36+4*D) + 2*log X := by
      field_simp
    linarith
  refine ⟨θ, max X₁ X₂, hθ, hX₁.trans (le_max_left _ _), fun X hX J hJ ψ m hψ => ?_⟩
  have hX1 := (le_max_left _ _).trans hX
  have hX2 := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have := Desc.countable J
  refine ⟨ℤ × ℤ × Desc J, inferInstance, fun z => Desc.val ψ m J z.2.2 0 1 z.1 (z.1+z.2.1),
    fun z => ENNReal.ofReal (jumpWt z.1) * (ENNReal.ofReal (jumpWt z.2.1) * Desc.wt J z.2.2),
    ?_, fun u P hu hP haff => ?_⟩
  · rw [tsum_prod (f := fun (a : ℤ) (y : ℤ × Desc J) => ENNReal.ofReal (jumpWt a) *
      (ENNReal.ofReal (jumpWt y.1) * Desc.wt J y.2))]
    simp only [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    refine mul_le_one jumpWt_sum ?_
    rw [tsum_prod (f := fun (a : ℤ) (y : Desc J) => ENNReal.ofReal (jumpWt a) * Desc.wt J y)]
    simp only [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_one jumpWt_sum (Desc.sum_wt J)
  · obtain ⟨N₀, hN, hcost⟩ := h X hX1 u P hu hP
    have hNJ : N₀ ≤ J := by
      have h1 : (2:ℝ)^N₀ < 2^J := by
        refine hN.trans_lt (lt_of_le_of_lt ?_ hJ)
        nlinarith [mul_nonneg hD (sq_nonneg X), hX₁]
      exact ((pow_lt_pow_iff_right₀ (by norm_num)).mp h1).le
    obtain ⟨x, h1, h2⟩ := tree_exists (Sp := Rule u P N₀) (m := m) hψ (J := J)
      (fun j i _ hi hs => by
        by_cases hk : Knot P j i
        · refine .inl fun s hs' t ht => not_lt.mp fun h3 => hs (.inr ⟨hk, s, hs', t, ht, h3⟩)
        · refine .inr (haff _ _ (dy_mem hi.le).1 (dy_lt j i) (dy_mem (j := j) hi).2 ?_)
          exact fun p hp h3 => hk ⟨p, hp, h3⟩)
      (fun i hi hs => by
        classical
        have h3 := osc_card hu J
        have h4 : i ∈ (Finset.range (2^J)).filter (Osc u J) := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hi, (hs.resolve_left (by omega)).2⟩
        have h5 : (1:ℝ) ≤ ((Finset.range (2^J)).filter (Osc u J)).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨i, h4⟩
        have h6 : (2:ℝ)^J ≤ D*X^2 := le_trans (le_mul_of_one_le_left (by positivity) h5) h3
        nlinarith [sq_nonneg X]) J 0 0 (by omega) (by positivity)
    have z0 : dy 0 0 = 0 := by simp [dy]
    have z1 : dy 0 (0+1) = 1 := by simp [dy]
    rw [z0, z1] at h1
    have r0 : rd u 0 0 = round (u 0) := by unfold rd; rw [z0]
    have r1 : rd u 0 (0+1) = round (u 1) := by unfold rd; rw [z1]
    rw [r0, r1] at h1
    refine ⟨(round (u 0), round (u 1) - round (u 0), x), fun t ht => ?_, ?_⟩
    · change |u t - Desc.val ψ m J x 0 1 (round (u 0))
        (round (u 0) + (round (u 1) - round (u 0))) t| ≤ 3/2
      rw [add_sub_cancel]; exact h1 t ht
    · change _ ≤ ENNReal.ofReal (jumpWt (round (u 0))) *
        (ENNReal.ofReal (jumpWt (round (u 1) - round (u 0))) * Desc.wt J x)
      have a0 := abs_le.mp (abs_sub_round (u 0))
      have a1 := abs_le.mp (abs_sub_round (u 1))
      have b0 : |((round (u 0) : ℤ):ℝ)| ≤ 1 + |u 0| := by
        have := le_abs_self (u 0); have := neg_abs_le (u 0)
        rw [abs_le]; constructor <;> linarith [a0.1, a0.2]
      have b1 : |((round (u 1) - round (u 0) : ℤ):ℝ)| ≤ 1 + |u 1 - u 0| := by
        have := le_abs_self (u 1 - u 0); have := neg_abs_le (u 1 - u 0)
        push_cast
        rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]
      have c0 := jump_cost (abs_nonneg _) b0
      have c1 := jump_cost (abs_nonneg _) b1
      rw [sq_abs] at c0 c1
      have d1 : (u 1 - u 0)^2 ≤ D*X^2 := by
        have := hu.increment (x := 0) (y := 1) le_rfl zero_lt_one le_rfl
        simpa using this
      have d2 : 1/(36+4*(D*X^2)) ≤ jumpWt (round (u 1) - round (u 0)) := by
        refine le_trans ?_ c1
        gcongr
      have d3 := hcost J
      have d4 := hX₂ X hX2
      have d5 : -(ε*X + log (36+4*u 0^2)) ≤ -log (36+4*u 0^2) +
          (-log (36+4*(D*X^2)) + -treeCost u (Rule u P N₀) J 0 0) := by linarith
      refine (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr d5)).trans ?_
      rw [exp_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (exp_pos _).le]
      have p1 : 0 < 36+4*(D*X^2) := by positivity
      gcongr
      · rw [exp_neg, exp_log (by positivity), ← one_div]; exact c0
      · rw [exp_neg, exp_log p1, ← one_div]; exact d2

end OracleCount.Tolerance
