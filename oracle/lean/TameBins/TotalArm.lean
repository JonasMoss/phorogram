module

public import TameBins.TotalEnds
import Mathlib.Tactic

/-!
# The formula on an arm

On a far part of an arm the integrand is at most `2 n ψ` and at most `C (n ψ)^(2/3)`
(`arm_bounds`). An end with a limit greater than `r`, `1 < r < 3/2`, contributes `O(n^(1/r))`
(`arm_power`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {e : End} {n k : ℕ} {u a p r : ℝ} {L : EReal}
  {G : Finset End}

theorem psi_dens_nonneg (hρ : IsProfile ρ) (hf : Density f) (e : End) (n k : ℕ) (u : ℝ) :
    0 ≤ e.psi (dens ρ f n k) u := mul_nonneg (Real.exp_pos _).le (dens_nonneg hρ hf n k _)

theorem measurable_psi_dens (hρ : IsProfile ρ) (hf : Density f) (e : End) (n k : ℕ) :
    Measurable (e.psi (dens ρ f n k)) := by
  have h1 : Measurable fun u => Real.exp (e.ρ * u) := by fun_prop
  exact h1.mul ((measurable_dens hρ hf n k).comp e.continuous_pt.measurable)

/-- **The two bounds.** -/
theorem arm_bounds (hρ : IsProfile ρ) (hf : Shape f) : ∃ C : ℝ, 0 < C ∧ ∀ e, Heavy f e →
    ∀ᶠ a in atTop, ∀ u ∈ Ici a, 0 < e.psi f u ∧ ∀ n k : ℕ,
      e.psi (dens ρ f n k) u ≤ 2 * (n * e.psi f u) ∧
      e.psi (dens ρ f n k) u ≤ C * (n * e.psi f u) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, hle, -⟩ := exists_dens_le hρ
  refine ⟨4 * C, by positivity, fun e he => ?_⟩
  obtain ⟨hv, p, -, -, hp⟩ := id he
  obtain ⟨-, a₀, -, hn, -⟩ := id hv
  have h1 := (bend_lim hf hv.1).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2 := (theta_lim hf hv hp).eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_gt_atTop a₀)))
  filter_upwards [eventually_ge_atTop b] with a ha u hu
  obtain ⟨h3, h4, h5⟩ := hb u (ha.trans hu)
  have hψ : 0 < e.psi f u := CritShape.psi_pos hn h5
  refine ⟨hψ, fun n k => ?_⟩
  rw [psi_dens]
  have hθ : theta f e u ^ (1 / 3 : ℝ) ≤ 2 := by
    refine (Real.rpow_le_rpow (order_nonneg hf.density _) h4.le (by norm_num)).trans ?_
    exact Real.rpow_le_self_of_one_le one_le_two (by norm_num)
  have hθ0 : 0 ≤ theta f e u ^ (1 / 3 : ℝ) := Real.rpow_nonneg (order_nonneg hf.density _) _
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  set m := n * e.psi f u with hm
  have hm0 : 0 < m := mul_pos hn1 hψ
  have hl : m / 2 ≤ n * (bend f e u * e.psi f u) := by
    have := mul_le_mul_of_nonneg_right h3.le hm0.le
    rw [hm] at this ⊢; linarith
  have hl0 : 0 < n * (bend f e u * e.psi f u) := (half_pos hm0).trans_le hl
  obtain ⟨h6, h7⟩ := hρ.mem k _ hl0
  constructor
  · calc _ ≤ m * 1 * 2 := by gcongr
      _ = _ := by ring
  · have h8 : ρ k (n * (bend f e u * e.psi f u)) ≤ C * (2 * m ^ (-(1 / 3) : ℝ)) := by
      refine (hle k _ hl0).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      refine (Real.rpow_le_rpow_of_nonpos (half_pos hm0) hl (by norm_num)).trans ?_
      rw [Real.div_rpow hm0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
      gcongr
      exact Real.rpow_le_self_of_one_le one_le_two (by norm_num)
    have h9 : m * m ^ (-(1 / 3) : ℝ) = m ^ (2 / 3 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one m]
      rw [← Real.rpow_add hm0]; norm_num
    calc _ ≤ m * (C * (2 * m ^ (-(1 / 3) : ℝ))) * 2 := by gcongr
      _ = _ := by rw [← h9]; ring

theorem arm_integrable (hρ : IsProfile ρ) (hf : Density f)
    (h : ∀ u ∈ Ici a, ∀ n k : ℕ, e.psi (dens ρ f n k) u ≤ 2 * (n * e.psi f u)) (n k : ℕ) :
    IntegrableOn (e.psi (dens ρ f n k)) (Ioi a) := by
  refine (((integrableOn_psi hf.integrable e measurableSet_Ioi).const_mul (n : ℝ)).const_mul
    2).mono' (measurable_psi_dens hρ hf e n k).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (psi_dens_nonneg hρ hf e n k u)]
  exact h u (le_of_lt hu) n k

/-- The formula as a sum over the arms, and the rest. -/
theorem mean_split (hρ : IsProfile ρ) (hf : Density f)
    (hd : ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a))
    (hQ : IntegrableOn (rate f) (⋃ e ∈ G, e.arm a)ᶜ)
    (h : ∀ e ∈ G, ∀ n k : ℕ, IntegrableOn (e.psi (dens ρ f n k)) (Ioi a)) :
    (∀ n k, Integrable (dens ρ f n k)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n k,
      ∑ e ∈ G, ∫ u in Ioi a, e.psi (dens ρ f n k) u ≤ mean ρ f n k ∧
      mean ρ f n k ≤ ∑ e ∈ G, (∫ u in Ioi a, e.psi (dens ρ f n k) u) +
        C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨h1, C, hC, h2⟩ := mild_mean hρ hf hQ
  have hm : MeasurableSet (⋃ e ∈ G, e.arm a) := Finset.measurableSet_biUnion _ fun e _ =>
    (e.isOpen_arm a).measurableSet
  have h3 : ∀ n k, ∀ e ∈ G, IntegrableOn (dens ρ f n k) (e.arm a) := fun n k e he =>
    (e.integrableOn_slice measurableSet_Ioi).2 (h e he n k)
  have h4 : ∀ n k, Integrable (dens ρ f n k) := fun n k => by
    rw [← integrableOn_univ, ← union_compl_self (⋃ e ∈ G, e.arm a)]
    exact (integrableOn_finset_iUnion.2 (h3 n k)).union (h1 n k)
  refine ⟨h4, C, hC, fun n k => ?_⟩
  have h5 := integral_add_compl hm (h4 n k)
  rw [integral_biUnion_finset G (fun e _ => (e.isOpen_arm a).measurableSet)
    (fun e he e' he' hne => hd e he e' he' hne) (h3 n k)] at h5
  have h6 : ∑ e ∈ G, ∫ x in e.arm a, dens ρ f n k x =
      ∑ e ∈ G, ∫ u in Ioi a, e.psi (dens ρ f n k) u :=
    Finset.sum_congr rfl fun e _ => e.setIntegral_slice measurableSet_Ioi _
  rw [h6] at h5
  have h7 : 0 ≤ ∫ x in (⋃ e ∈ G, e.arm a)ᶜ, dens ρ f n k x :=
    integral_nonneg (dens_nonneg hρ hf n k)
  rw [mean]
  constructor <;> linarith [h2 n k]

/-- **An end below a power.** -/
theorem arm_power (hρ : IsProfile ρ) (hf : Shape f) (he : Heavy f e) (hL : HasLim f e L)
    (hr : 1 < r) (hr' : r < 3 / 2) (hrL : (r : EReal) < L) : ∀ᶠ a in atTop, ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n : ℕ in atTop, ∀ k, ∫ u in Ioi a, e.psi (dens ρ f n k) u ≤ K * (n : ℝ) ^ (1 / r) := by
  have hd := hf.density
  obtain ⟨C, hC, hb⟩ := arm_bounds hρ hf
  obtain ⟨c, hc, hbound⟩ := exists_bound he.1 hL hrL
  filter_upwards [hb e he, hbound, eventually_gt_atTop 0] with a h1 h2 ha
  have hr0 : 0 < r := by linarith
  have hs : 0 < 1 - 2 / 3 * r := by linarith
  refine ⟨C * c ^ (2 / 3 : ℝ) / (1 - 2 / 3 * r) + 2 * (c / (r - 1)), ?_, ?_⟩
  · have : 0 < r - 1 := by linarith
    positivity
  have hV : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / r)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hV.eventually_ge_atTop a, eventually_gt_atTop 0] with n h3 h4 k
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h4
  obtain ⟨V, hVn⟩ : ∃ V, V = (n : ℝ) ^ (1 / r) := ⟨_, rfl⟩
  rw [← hVn] at h3 ⊢
  have hV0 : 0 < V := ha.trans_le h3
  have hnV : (n : ℝ) = V ^ r := by
    rw [hVn, ← Real.rpow_mul hn.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hint := arm_integrable hρ hd (fun u hu n k => ((h1 u hu).2 n k).1) n k
  rw [← Ioc_union_Ioi_eq_Ioi h3, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h3)), add_mul]
  refine add_le_add ?_ ?_
  · have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3 * r))) volume a V :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h5 : ∫ u in Ioc a V, e.psi (dens ρ f n k) u ≤
        ∫ u in Ioc a V, C * (n * c) ^ (2 / 3 : ℝ) * u ^ (-(2 / 3 * r)) := by
      refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h3).1 hi).const_mul _)
        measurableSet_Ioc fun u hu => ?_
      have hu0 : 0 < u := ha.trans hu.1
      refine (((h1 u hu.1.le).2 n k).2).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have h6 := psi_nonneg hd e u
      calc (n * e.psi f u) ^ (2 / 3 : ℝ) ≤ (n * c * u ^ (-r)) ^ (2 / 3 : ℝ) := by
            rw [mul_assoc]; gcongr; exact h2 u hu.1.le
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu0.le]
            ring_nf
    refine h5.trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le h3, integral_rpow (.inl (by linarith)),
      show -(2 / 3 * r) + 1 = 1 - 2 / 3 * r by ring]
    have h7 : V ^ (1 - 2 / 3 * r) - a ^ (1 - 2 / 3 * r) ≤ V ^ (1 - 2 / 3 * r) :=
      sub_le_self _ (by positivity)
    have h8 : (n * c) ^ (2 / 3 : ℝ) * V ^ (1 - 2 / 3 * r) = c ^ (2 / 3 : ℝ) * V := by
      rw [Real.mul_rpow hn.le hc, hnV, ← Real.rpow_mul hV0.le, mul_right_comm,
        ← Real.rpow_add hV0, mul_comm]
      ring_nf; simp
    calc _ ≤ C * (n * c) ^ (2 / 3 : ℝ) * (V ^ (1 - 2 / 3 * r) / (1 - 2 / 3 * r)) := by gcongr
      _ = C * ((n * c) ^ (2 / 3 : ℝ) * V ^ (1 - 2 / 3 * r)) / (1 - 2 / 3 * r) := by ring
      _ = _ := by rw [h8]; ring
  · have hi := integrableOn_psi hd.integrable e (measurableSet_Ioi (a := V))
    have h5 : ∫ u in Ioi V, e.psi (dens ρ f n k) u ≤ ∫ u in Ioi V, 2 * (n * e.psi f u) :=
      setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi h3)) ((hi.const_mul _).const_mul _)
        measurableSet_Ioi fun u hu => ((h1 u (h3.trans (le_of_lt hu))).2 n k).1
    rw [integral_const_mul, integral_const_mul] at h5
    have h6 := mass_le hV0 hr hi fun u hu => h2 u (h3.trans (le_of_lt hu))
    have h7 : (n : ℝ) * V ^ (1 - r) = V := by
      rw [hnV, ← Real.rpow_add hV0]; simp
    calc _ ≤ 2 * (n * (c * (V ^ (1 - r) / (r - 1)))) := h5.trans (by gcongr)
      _ = 2 * (c / (r - 1)) * (n * V ^ (1 - r)) := by ring
      _ = _ := by rw [h7]

end TameBins.Total
