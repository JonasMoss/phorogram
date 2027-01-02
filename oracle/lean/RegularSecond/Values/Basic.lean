module

public import RegularSecond.Select.Risk
public import RegularSecond.GoalsFormula

/-! # Densities with a given slope, and the bias of a sum

`dens h` is the density on [0,1] with slope h and value 7/8 at 0. If ρ is added to a density G, the
bias grows by $\|ρ\|^2-m\sum(\int_Iρ)^2$ plus a cross term. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h g ρ G : ℝ → ℝ} {m n : ℕ}

/-- The function on [0,1] with slope h and value 7/8 at 0. -/
def dens (h : ℝ → ℝ) : ℝ → ℝ := (Icc (0:ℝ) 1).indicator fun x => 7 / 8 + ∫ t in (0:ℝ)..x, h t

theorem dens_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : dens h x = 7 / 8 + ∫ t in (0:ℝ)..x, h t :=
  indicator_of_mem hx _

/-- Admissible slopes: `dens h` is a density between 1/2 and 3/2. -/
structure Adm (h : ℝ → ℝ) : Prop where
  slope : MemLp h 2 (volume.restrict (Icc 0 1))
  mass : ∫ x in (0:ℝ)..1, (7 / 8 + ∫ t in (0:ℝ)..x, h t) = 1
  low : ∀ x ∈ Icc (0:ℝ) 1, 1 / 2 ≤ 7 / 8 + ∫ t in (0:ℝ)..x, h t
  high : ∀ x ∈ Icc (0:ℝ) 1, 7 / 8 + ∫ t in (0:ℝ)..x, h t ≤ 3 / 2
  energy : 0 < slopeEnergy h

theorem Adm.unitH1 (H : Adm h) : UnitH1 (dens h) h where
  outside x hx := indicator_of_notMem hx _
  nonneg x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [dens_of_mem hx]; linarith [H.low x hx]
    · rw [dens, indicator_of_notMem hx]
  mass := by
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans H.mass
    rw [uIcc_of_le zero_le_one] at hx
    exact dens_of_mem hx
  slope := H.slope
  ftc x hx := by rw [dens_of_mem hx, dens_of_mem (left_mem_Icc.mpr zero_le_one)]; simp
  nonuniform := H.energy

theorem Adm.half_le (H : Adm h) : ∀ x ∈ Icc (0:ℝ) 1, 1 / 2 ≤ dens h x := fun x hx => by
  rw [dens_of_mem hx]; exact H.low x hx

theorem Adm.le (H : Adm h) (x : ℝ) : dens h x ≤ 3 / 2 := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [dens_of_mem hx]; exact H.high x hx
  · rw [dens, indicator_of_notMem hx]; norm_num

/-- Admissible Lipschitz slopes. They satisfy (S). -/
structure Good (h : ℝ → ℝ) : Prop extends Adm h where
  lip : ∃ L, 0 ≤ L ∧ ∀ x y, |h x - h y| ≤ L * |x - y|

theorem continuous_of_lip (H : ∃ L, 0 ≤ L ∧ ∀ x y, |h x - h y| ≤ L * |x - y|) : Continuous h := by
  obtain ⟨L, h0, hL⟩ := H
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, h0⟩) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact hL x y).continuous

theorem Good.continuous (H : Good h) : Continuous h := continuous_of_lip H.lip

theorem Good.unitDensity (H : Good h) : UnitDensity (dens h) h := by
  refine ⟨H.unitH1, ?_⟩
  obtain ⟨L, h0, hL⟩ := H.lip
  refine ⟨L ^ 2, fun t ht => ?_⟩
  have hc := H.continuous
  calc _ ≤ ∫ _ in (0:ℝ)..(1 - t), L ^ 2 * t := by
        refine intervalIntegral.integral_mono_on (by linarith [ht.2])
          (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp) fun x _ => ?_
        have h1 := hL (x + t) x
        rw [add_sub_cancel_left, abs_of_pos ht.1] at h1
        have h2 : (h (x + t) - h x) ^ 2 ≤ (L * t) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
        nlinarith [sq_nonneg L]
    _ = (1 - t) * (L ^ 2 * t) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ _ := by nlinarith [ht.1, mul_nonneg (sq_nonneg L) ht.1.le]

/-- An integral over (0,1] is the sum over the bins. -/
theorem sum_ucell (hm : 0 < m) {u : ℝ → ℝ} (hu : IntegrableOn u (Ioc 0 1)) :
    ∑ j ∈ Finset.range m, ∫ x in ucell m j, u x = ∫ x in Ioc (0:ℝ) 1, u x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [← integral_biUnion_finset _ (fun j _ => measurableSet_ucell m j)
    (fun i _ j _ hij => ucell_disjoint hm hij) fun j hj =>
      hu.mono_set (ucell_subset hm (Finset.mem_range.mp hj))]
  congr 2
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨j, hj, hx⟩ => ucell_subset hm (Finset.mem_range.mp hj) hx, fun hx => ?_⟩
  by_contra hc
  have hh : (0:ℝ) < 1 / m := by positivity
  refine cell_outside (j := bin (1 / m) 0 x) hm (fun i hi he => hc ⟨i, hi, ?_⟩)
    ((bin_eq_iff hh).mp rfl) hx
  rw [ucell, he]
  exact (bin_eq_iff hh).mp rfl

/-- $m\sum(\int_Iρ)^2$, the squared norm of the bin averages. -/
def proj (ρ : ℝ → ℝ) (m : ℕ) : ℝ := m * ∑ j ∈ Finset.range m, (∫ x in ucell m j, ρ x) ^ 2

/-- $\langle G-G_m,ρ\rangle$ -/
def cross (G ρ : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∫ x in ucell m j, (G x - m * pr G m j) * ρ x

/-- **The bias of a sum.** -/
theorem bias_add {F f' g' : ℝ → ℝ} (hF : UnitH1 F f') (hG : UnitH1 G g') (hm : 0 < m)
    (hρ : ContinuousOn ρ (Icc 0 1)) (he : ∀ x ∈ Icc (0:ℝ) 1, F x = G x + ρ x) :
    bias F (1 / m) 0 = bias G (1 / m) 0 + ((∫ x in Ioc (0:ℝ) 1, ρ x ^ 2) - proj ρ m) +
      2 * cross G ρ m := by
  have h1 := sum_pr_sq hF hm
  have h2 := sum_pr_sq hG hm
  have cG := hG.continuousOn
  have i1 : IntegrableOn (fun x => G x ^ 2) (Ioc 0 1) :=
    (cG.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun x => ρ x ^ 2) (Ioc 0 1) :=
    (hρ.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have i3 : IntegrableOn (fun x => G x * ρ x) (Ioc 0 1) :=
    (cG.mul hρ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have i4 : IntegrableOn ρ (Ioc 0 1) := hρ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have i5 : IntegrableOn G (Ioc 0 1) := cG.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have i6 : Integrable (fun x => G x ^ 2 + 2 * (G x * ρ x)) (volume.restrict (Ioc 0 1)) :=
    Integrable.add i1 (Integrable.const_mul i3 2)
  have s {j} (hj : j ∈ Finset.range m) : ucell m j ⊆ Ioc 0 1 :=
    ucell_subset hm (Finset.mem_range.mp hj)
  have e1 : ∫ x, F x ^ 2 = (∫ x, G x ^ 2) + 2 * (∫ x in Ioc (0:ℝ) 1, G x * ρ x) +
      ∫ x in Ioc (0:ℝ) 1, ρ x ^ 2 := by
    rw [hF.integral_eq fun x h => by simp [h], hG.integral_eq fun x h => by simp [h],
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul, ← integral_add i1 (i3.const_mul 2), ← integral_add i6 i2]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [he x (Ioc_subset_Icc_self hx)]; ring
  have e2 {j} (hj : j ∈ Finset.range m) : pr F m j = pr G m j + ∫ x in ucell m j, ρ x := by
    rw [pr_eq, pr_eq, ← integral_add (i5.mono_set (s hj)) (i4.mono_set (s hj))]
    exact setIntegral_congr_fun (measurableSet_ucell m j) fun x hx =>
      he x (Ioc_subset_Icc_self (s hj hx))
  have e3 : cross G ρ m = (∫ x in Ioc (0:ℝ) 1, G x * ρ x) -
      m * ∑ j ∈ Finset.range m, pr G m j * ∫ x in ucell m j, ρ x := by
    rw [cross, ← sum_ucell hm i3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, ← integral_const_mul,
      ← integral_sub (i3.mono_set (s hj)) ((i4.mono_set (s hj)).const_mul _)]
    congr 1; ext x; ring
  have e4 : m * ∑ j ∈ Finset.range m, pr F m j ^ 2 = m * (∑ j ∈ Finset.range m, pr G m j ^ 2) +
      2 * (m * ∑ j ∈ Finset.range m, pr G m j * ∫ x in ucell m j, ρ x) + proj ρ m := by
    rw [proj, ← mul_assoc, mul_comm 2 (m:ℝ), mul_assoc, ← mul_add, ← mul_add, Finset.mul_sum (a := (2:ℝ)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [e2 hj]; ring
  linarith

/-- A pointwise bound for the integral over a bin. -/
theorem abs_ucell_le (hm : 0 < m) (j : ℕ) {u : ℝ → ℝ} {b : ℝ} (hb : ∀ x ∈ ucell m j, |u x| ≤ b) :
    |∫ x in ucell m j, u x| ≤ b / m := by
  have := norm_setIntegral_le_of_norm_le_const (f := u) (C := b) (volume_ucell_ne m j).lt_top
    fun x hx => (Real.norm_eq_abs _).trans_le (hb x hx)
  rwa [volume_ucell hm, mul_one_div, Real.norm_eq_abs] at this

theorem proj_nonneg (ρ : ℝ → ℝ) (m : ℕ) : 0 ≤ proj ρ m := by unfold proj; positivity

/-- **Robustness.** -/
theorem bias_robust {F f' g' : ℝ → ℝ} (hF : UnitH1 F f') (hG : UnitH1 G g') (hm : 0 < m)
    (h2 : ∀ x, G x ≤ 3 / 2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |F x - G x| ≤ δ) :
    |bias F (1 / m) 0 - bias G (1 / m) 0| ≤ 6 * δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set ρ := fun x => F x - G x
  have hρ : ContinuousOn ρ (Icc 0 1) := hF.continuousOn.sub hG.continuousOn
  rw [bias_add hF hG hm hρ fun x _ => by simp only [ρ]; ring]
  have s {j} (hj : j ∈ Finset.range m) : ucell m j ⊆ Icc 0 1 :=
    (ucell_subset hm (Finset.mem_range.mp hj)).trans Ioc_subset_Icc_self
  have a1 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, ρ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have a2 : ∫ x in Ioc (0:ℝ) 1, ρ x ^ 2 ≤ δ ^ 2 := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
      (f := fun x => ρ x ^ 2) (C := δ ^ 2) (by simp) fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]
        gcongr
        exact he x (Ioc_subset_Icc_self hx)
    simpa using (le_abs_self _).trans this
  have a3 := proj_nonneg ρ m
  have a4 : proj ρ m ≤ δ ^ 2 := by
    calc _ ≤ m * ∑ j ∈ Finset.range m, (δ / m) ^ 2 := by
          unfold proj
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hm'.le
          exact sq_le_sq' (abs_le.mp (abs_ucell_le hm j fun x hx => he x (s hj hx))).1
            (abs_le.mp (abs_ucell_le hm j fun x hx => he x (s hj hx))).2
      _ = _ := by simp; field_simp
  have a5 : |cross G ρ m| ≤ 3 / 2 * δ := by
    calc _ ≤ ∑ j ∈ Finset.range m, (3 / 2 * δ) / m := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          refine abs_ucell_le hm j fun x hx => ?_
          rw [abs_mul]
          have k1 := hG.nonneg x
          have k2 := h2 x
          have k3 : 0 ≤ m * pr G m j := mul_nonneg hm'.le (hG.pr_nonneg m j)
          have k4 : m * pr G m j ≤ 3 / 2 := by
            have := hG.pr_le hm h2 j
            rw [le_div_iff₀ hm'] at this; linarith
          exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (he x (s hj hx))
            (abs_nonneg _) (by norm_num)
      _ = _ := by simp; field_simp
  obtain ⟨b1, b2⟩ := abs_le.mp a5
  have : δ ^ 2 ≤ δ := by nlinarith
  rw [abs_le]
  constructor <;> linarith

end OracleCount.RegularSecond.Values
