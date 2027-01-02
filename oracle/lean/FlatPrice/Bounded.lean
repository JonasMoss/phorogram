import FlatPrice.Power
import FlatPrice.Class
import RoughRisk.Block.Cut

/-! # Cuts and light intervals of a bounded density, level by level

Let f ≤ M and V_p(f) ≤ v with 2/3 < p ≤ 1. `FlatPrice.BoundedTree` cuts I if the squared distance of f from its average on
I is above 1/n and the mass is at least μ = 2K log n / n. By `level_count` and `geometric_count` there are at most a
constant times n^(1/3) cuts, so they cost at most a constant times n^(-2/3). By `light_bounded` the intervals with mass
below μ hold at most v M^(2-2p) μ^p on each level. There are at most 5 log n levels and p > 2/3, so their sum is of smaller
order than n^(-2/3). This is payoff 2 of oracle/simplify/view-approximation.md. There the last sum is geometric, which
saves one logarithm in this smaller term. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Flat
open Good (rest)
open TameRisk (L2Dens)
open JumpRisk (BDens)
open RoughRisk (Family RoughLE)

variable {f : ℝ → ℝ} {n j k : ℕ} {p q s v r M K e μ : ℝ} {i : ℕ × ℕ}

/-! ### One level -/

/-- The squared distance from the average, in the notation of the roughness. -/
theorem rest_bias (h : L2Dens f) (hk : k < 2^j) : rest f (j,k) = SharpRisk.bias f ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) := by
  have hlr := Good.cell_lt j k
  have hz {y : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1) : IntervalIntegrable f volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr (h.int_one.mono_set (Set.Ioc_subset_Ioc_right h1))
  have hr1 : ((k:ℝ)+1)/2^j ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  have h1 := Good.rest_const h.int_one h.int_two hk (2^j * mass f (j,k))
  rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero, Good.mass_eq, Good.mass_eq] at h1
  rw [← h1]
  have e : SharpRisk.bias f ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) = ∫ x in (k:ℝ)/2^j..((k:ℝ)+1)/2^j,
      (f x - (∫ x in (k:ℝ)/2^j..((k:ℝ)+1)/2^j, f x) / (((k:ℝ)+1)/2^j - (k:ℝ)/2^j))^2 := by
    rw [← intervalIntegral.integral_interval_sub_left (hz (by positivity) hr1) (hz (by positivity) (hlr.le.trans hr1))]
    rfl
  rw [e, Good.cell_len, div_inv_eq_mul, mul_comm (∫ x in _.._, f x)]

/-- **The roughness on one level.** -/
theorem level_power (h : L2Dens f) (hr : RoughLE f p v) {S : Finset ℕ} (hS : S ⊆ range (2^j)) :
    ∑ k ∈ S, rest f (j,k)^(p/2) ≤ v * ((1/2:ℝ)^j)^(3*p/2-1) := by
  have h2 : (0:ℝ) < 2^j := by positivity
  set g : ℕ → ℝ × ℝ := fun k => ((k:ℝ)/2^j, ((k:ℝ)+1)/2^j) with hg
  have hinj : Function.Injective g := fun a b hab => by
    have h1 := congrArg Prod.fst hab
    simp only [hg] at h1
    exact_mod_cast (div_left_inj₀ h2.ne').mp h1
  have hF : Family (S.image g) := by
    refine ⟨fun I hI => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hI
      have : ((k:ℝ)+1) ≤ 2^j := by exact_mod_cast mem_range.mp (hS hk)
      exact ⟨by positivity, by simp only [hg]; gcongr; linarith, (div_le_one h2).mpr this⟩
    · rw [coe_image]
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
      refine Set.disjoint_left.mpr fun x h1 h3 => hab ?_
      rw [← Good.number_eq (j := j) (k := a) h1, Good.number_eq (j := j) (k := b) h3]
  have h3 := hr _ hF
  rw [sum_image hinj.injOn] at h3
  have hw : (0:ℝ) < (1/2)^j := by positivity
  rw [← div_le_iff₀ (by positivity), sum_div]
  refine le_trans (sum_le_sum fun k hk => le_of_eq ?_) h3
  have hk' := mem_range.mp (hS hk)
  have b0 := Good.rest_nonneg h hk'
  have e1 : ((k:ℝ)+1)/2^j - (k:ℝ)/2^j = (1/2)^j := by rw [Good.cell_len, one_div_pow, one_div]
  simp only [hg]
  rw [e1, ← rest_bias h hk', Real.div_rpow b0 hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
    show -(3*p/2-1) = (1-p) - p/2 by ring, Real.rpow_sub hw]
  ring

/-- **The number of cuts of one level.** -/
theorem level_count (h : L2Dens f) (hr : RoughLE f p v) (hp : 0 < p) (hr0 : 0 < r) {S : Finset ℕ} (hS : S ⊆ range (2^j))
    (hb : ∀ k ∈ S, 1/r^3 < rest f (j,k)) : (#S:ℝ) ≤ v * r * (r * (1/2)^j)^(3*p/2-1) := by
  have h1 : (#S:ℝ) * r^(-(3*p/2)) ≤ v * ((1/2:ℝ)^j)^(3*p/2-1) := by
    refine le_trans ?_ (level_power h hr hS)
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun k hk => ?_
    calc _ = (1/r^3)^(p/2) := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast r 3, ← Real.rpow_mul hr0.le, Real.rpow_neg hr0.le]
          congr 2; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hb k hk).le (by positivity)
  rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
  refine h1.trans_eq ?_
  rw [Real.mul_rpow hr0.le (by positivity), Real.rpow_sub hr0, Real.rpow_one]
  field_simp

/-- **All levels together**: two geometric sums, which meet at 2^j = r. -/
theorem geometric_count {N : ℕ → ℝ} (hs : 0 < s) (hv : 0 ≤ v) (hr : 1 ≤ r) (h0 : ∀ j, 0 ≤ N j) (h1 : ∀ j, N j ≤ 2^j)
    (h2 : ∀ j, N j ≤ v * r * (r * (1/2)^j)^s) (d : ℕ) : ∑ j ∈ range d, N j ≤ (2 + v/(1-(1/2)^s)) * r := by
  have hr0 : 0 < r := by linarith
  set ρ : ℝ := (1/2)^s with hρ
  have g0 : 0 < ρ := by positivity
  have g1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  obtain ⟨m, k1, k2⟩ := exists_nat_pow_near hr one_lt_two
  calc _ ≤ ∑ j ∈ range (m + 1 + d), N j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => h0 _
    _ = ∑ j ∈ range (m + 1), N j + ∑ t ∈ range d, N (m+1+t) := sum_range_add _ _ _
    _ ≤ 2*r + v*r*(1-ρ)⁻¹ := by
        refine add_le_add ?_ ?_
        · calc _ ≤ ∑ j ∈ range (m+1), (2:ℝ)^j := sum_le_sum fun j _ => h1 j
            _ = 2^(m+1) - 1 := by rw [geom_sum_eq (by norm_num)]; norm_num
            _ ≤ _ := by rw [pow_succ]; linarith
        · calc _ ≤ ∑ t ∈ range d, v*r*ρ^t := sum_le_sum fun t _ => by
                refine (h2 _).trans ?_
                gcongr
                rw [hρ, show ((1/2:ℝ)^s)^t = ((1/2:ℝ)^t)^s by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
                    Real.rpow_natCast]]
                gcongr
                rw [pow_add, ← mul_assoc]
                refine mul_le_of_le_one_left (by positivity) ?_
                rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
                exact k2.le
            _ = v*r*∑ t ∈ range d, ρ^t := by rw [mul_sum]
            _ ≤ _ := by
                gcongr
                rw [← tsum_geometric_of_lt_one g0.le g1]
                exact (summable_geometric_of_lt_one g0.le g1).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem rest_short (h : BDens f M) (hl : L2Dens f) (hk : k < 2^j) : rest f (j,k) ≤ M^2 / 2^j := by
  rw [rest_bias hl hk]
  refine (RoughRisk.bias_short h (Good.cell_lt j k)).trans_eq ?_
  rw [Good.cell_len, div_eq_mul_inv]

/-- The squared coefficient is part of the squared distance. -/
theorem coef_le_rest (hl : L2Dens f) (hk : k < 2^j) : coef f (j,k)^2 ≤ rest f (j,k) := by
  have h1 := Good.rest_split hl hk
  have h2 := Good.rest_nonneg hl (show 2*k < 2^(j+1) by rw [pow_succ]; omega)
  have h3 := Good.rest_nonneg hl (show 2*k+1 < 2^(j+1) by rw [pow_succ]; omega)
  linarith

/-- **The light intervals of one level**, for a bounded density. -/
theorem light_bounded (h : BDens f M) (hl : L2Dens f) (hr : RoughLE f p v) (hp : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M)
    (hμ : 0 < μ) {S : Finset ℕ} (hS : S ⊆ range (2^j)) (hb : ∀ k ∈ S, mass f (j,k) ≤ μ) :
    ∑ k ∈ S, coef f (j,k)^2 ≤ v * (M^(2-2*p) * μ^p) := by
  have hz : (0:ℝ) < 2^j := by positivity
  have hw : (0:ℝ) < (1/2)^j := by positivity
  have key (k) (hk : k ∈ S) : coef f (j,k)^2 ≤ rest f (j,k)^(p/2) * ((((1/2:ℝ)^j)^(3*p/2-1))⁻¹ * (M^(2-2*p) * μ^p)) := by
    have hk' := mem_range.mp (hS hk)
    have a1 := coef_le_rest hl hk'
    have a2 : coef f (j,k)^2 ≤ ((1/2)^j)⁻¹ * μ^2 := by
      have a3 := Good.mass_nonneg (fun x _ => h.nonneg x) hk'
      calc _ = |coef f (j,k)|^2 := (sq_abs _).symm
        _ ≤ (√(2^j) * mass f (j,k))^2 := by gcongr; exact coef_le_mass (fun x _ => h.nonneg x) hl.int_one hk'
        _ = 2^j * mass f (j,k)^2 := by rw [mul_pow, Real.sq_sqrt hz.le]
        _ ≤ 2^j * μ^2 := by gcongr; exact hb k hk
        _ = _ := by rw [one_div_pow, one_div, inv_inv]
    have a3 : coef f (j,k)^2 ≤ M^2 * (1/2)^j := (a1.trans (rest_short h hl hk')).trans_eq (by rw [one_div_pow, mul_one_div])
    have r0 := Good.rest_nonneg hl hk'
    set c := coef f (j,k)^2
    have c0 : 0 ≤ c := sq_nonneg _
    calc c = c^(p/2) * (c^(p/2) * c^(1-p)) := by
          rw [← Real.rpow_add_of_nonneg c0 (by positivity) (by linarith),
            ← Real.rpow_add_of_nonneg c0 (by positivity) (by linarith), show p/2+(p/2+(1-p)) = 1 by ring, Real.rpow_one]
      _ ≤ rest f (j,k)^(p/2) * ((((1/2)^j)⁻¹ * μ^2)^(p/2) * (M^2 * (1/2)^j)^(1-p)) := by gcongr
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hw.le, ← Real.rpow_natCast μ,
            ← Real.rpow_natCast M, ← Real.rpow_mul hμ.le, ← Real.rpow_mul hM.le, Real.inv_rpow hw.le, ← Real.rpow_neg hw.le,
            ← Real.rpow_neg hw.le, show -(3*p/2-1) = -(p/2) + (1-p) by ring, Real.rpow_add hw,
            show ((2:ℕ):ℝ)*(p/2) = p by push_cast; ring, show ((2:ℕ):ℝ)*(1-p) = 2-2*p by push_cast; ring]
          ring
  refine (sum_le_sum key).trans ?_
  rw [← sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact level_power hl hr hS

end OracleCount.PrunedTree.Flat
