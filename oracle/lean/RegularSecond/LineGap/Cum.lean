module

public import RegularSecond.LineGap.Split
public import RegularSecond.LineGap.Atoms
public import RegularSecond.Noise.Couple

/-! # Counts through the centred partial sums, on the sample side and on the Gaussian side -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {g g' : ℝ → ℝ} {N M : ℕ} {h a F : ℝ} {y : Fin N → ℝ}

/-- The centred number of observations up to x. -/
def cum (g : ℝ → ℝ) (y : Fin N → ℝ) (x : ℝ) : ℝ :=
  (∑ i, if y i ≤ x then (1:ℝ) else 0) - N * ∫ t in Iic x, g t

theorem dev_cum (hg : UnitH1 g g') (hh : 0 < h) (y : Fin N → ℝ) (k : ℤ) :
    dev g h a y k = cum g y (a + (k + 1) * h) - cum g y (a + k * h) := by
  have hle : a + k * h ≤ a + (k + 1) * h := by linarith
  have h1 : mass g h a k = (∫ t in Iic (a + (k + 1) * h), g t) - ∫ t in Iic (a + k * h), g t := by
    rw [intervalIntegral.integral_Iic_sub_Iic hg.integrable.integrableOn hg.integrable.integrableOn,
      intervalIntegral.integral_of_le hle]; rfl
  have h2 : (count h a y k : ℝ) = (∑ i, if y i ≤ a + (k + 1) * h then (1:ℝ) else 0) -
      ∑ i, if y i ≤ a + k * h then (1:ℝ) else 0 := by
    rw [count_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : bin h a (y i) = k ↔ a + k * h < y i ∧ y i ≤ a + (k + 1) * h := bin_eq_iff hh
    by_cases h4 : y i ≤ a + k * h
    · rw [ite_eq_right fun h5 => not_lt.2 h4 (h3.1 h5).1, ite_eq_left (h4.trans hle),
        ite_eq_left h4, sub_self]
    · by_cases h5 : y i ≤ a + (k + 1) * h
      · rw [ite_eq_left (h3.2 ⟨not_le.1 h4, h5⟩), ite_eq_left h5, ite_eq_right h4, sub_zero]
      · rw [ite_eq_right fun h6 => h5 (h3.1 h6).2, ite_eq_right h5, ite_eq_right h4, sub_zero]
  rw [dev, h1, h2, cum, cum]; ring

theorem unit_mass (hg : UnitH1 g g') {x : ℝ} (hx : 1 ≤ x) : ∫ t in Iic x, g t = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hg.integral_eq fun _ h => h, hg.mass]
  exact fun t ht => hg.outside t fun h => ht (h.2.trans hx)

theorem cum_low (hg : UnitH1 g g') (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) {x : ℝ} (hx : x ≤ 0) :
    cum g y x = 0 := by
  have h1 : ∫ t in Iic x, g t = 0 := by
    rw [setIntegral_congr_ae (g := fun _ => 0) measurableSet_Iic, integral_zero]
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with t ht htx
    exact hg.outside t fun h => ht (le_antisymm ((show t ≤ x from htx).trans hx) h.1)
  rw [cum, h1, Finset.sum_eq_zero fun i _ => ite_eq_right fun h => by linarith [(hy i).1]]
  simp

theorem cum_high (hg : UnitH1 g g') (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) {x : ℝ} (hx : 1 ≤ x) :
    cum g y x = 0 := by
  rw [cum, unit_mass hg hx, Finset.sum_congr rfl fun i _ => ite_eq_left ((hy i).2.trans hx)]
  simp

/-- No two observations are within η of each other. -/
def Apart (η : ℝ) (y : Fin N → ℝ) : Prop := ∀ i i', i ≠ i' → η < |y i - y i'|

theorem cum_near (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) {η : ℝ} (hy : Apart η y) {x x' : ℝ}
    (hx : |x - x'| ≤ η) : |cum g y x - cum g y x'| ≤ 1 + N * (F * η) := by
  have hF0 : 0 ≤ F := (hg.nonneg 0).trans (hF 0)
  have key {x x' : ℝ} (hxx : x ≤ x') (hx : x' - x ≤ η) :
      |cum g y x' - cum g y x| ≤ 1 + N * (F * η) := by
    have h1 : (∫ t in Iic x', g t) - ∫ t in Iic x, g t = ∫ t in Ioc x x', g t := by
      rw [intervalIntegral.integral_Iic_sub_Iic hg.integrable.integrableOn
        hg.integrable.integrableOn, intervalIntegral.integral_of_le hxx]
    have h2 : 0 ≤ ∫ t in Ioc x x', g t := integral_nonneg fun t => hg.nonneg t
    have h3 : ∫ t in Ioc x x', g t ≤ F * η := by
      have h4 := norm_setIntegral_le_of_norm_le_const (f := g) (μ := volume) (C := F)
        (s := Ioc x x') measure_Ioc_lt_top
        fun t _ => by rw [Real.norm_of_nonneg (hg.nonneg t)]; exact hF t
      refine ((le_abs_self _).trans h4).trans ?_
      gcongr
      rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      exact hx
    have h5 : (∑ i, if y i ≤ x' then (1:ℝ) else 0) - ∑ i, (if y i ≤ x then (1:ℝ) else 0) =
        ((Finset.univ.filter fun i => y i ∈ Ioc x x').card : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases a1 : y i ≤ x
      · rw [ite_eq_left (a1.trans hxx), ite_eq_left a1, ite_eq_right fun h => not_lt.2 a1 h.1,
          sub_self]
      · by_cases a2 : y i ≤ x'
        · rw [ite_eq_left a2, ite_eq_right a1, ite_eq_left ⟨not_le.1 a1, a2⟩, sub_zero]
        · rw [ite_eq_right a2, ite_eq_right a1, ite_eq_right fun h => a2 h.2, sub_zero]
    have h6 : ((Finset.univ.filter fun i => y i ∈ Ioc x x').card : ℝ) ≤ 1 := by
      norm_cast
      refine Finset.card_le_one.2 fun i hi i' hi' => ?_
      by_contra hne
      have h7 := hy i i' hne
      have b1 := (Finset.mem_filter.1 hi).2
      have b2 := (Finset.mem_filter.1 hi').2
      exact not_le.2 h7 (by rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2])
    have h8 : (0:ℝ) ≤ ((Finset.univ.filter fun i => y i ∈ Ioc x x').card : ℝ) := Nat.cast_nonneg _
    have h9 : cum g y x' - cum g y x = ((Finset.univ.filter fun i => y i ∈ Ioc x x').card : ℝ) -
        N * ∫ t in Ioc x x', g t := by rw [← h5, ← h1, cum, cum]; ring
    have h10 : (N:ℝ) * ∫ t in Ioc x x', g t ≤ N * (F * η) := by gcongr
    have h11 : 0 ≤ (N:ℝ) * ∫ t in Ioc x x', g t := by positivity
    rw [h9, abs_le]; constructor <;> linarith
  rw [abs_le] at hx
  rcases le_total x x' with h1 | h1
  · rw [abs_sub_comm]; exact key h1 (by linarith)
  · exact key h1 (by linarith)

/-! ## Points of the form z/M -/

/-- The index of the atom boundary at x, for x in [0,1]. -/
def tk (M : ℕ) (x : ℝ) : ℕ := min M ⌈x * M⌉.toNat

/-- All edges are multiples of 1/M. -/
def OnMesh (M : ℕ) (h a : ℝ) : Prop := ∀ k : ℤ, ∃ z : ℤ, a + k * h = z / M

theorem tk_eq (hM : 0 < M) (z : ℤ) : tk M (z / M) = min M z.toNat := by
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [tk, div_mul_cancel₀ _ hM', Int.ceil_intCast]

theorem ecum_tk (hg : UnitH1 g g') (hM : 0 < M) (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) (z : ℤ) :
    ecum g M y (tk M (z / M)) = cum g y (z / M) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h1 (t : ℕ) (ht : t ≤ M) : ecum g M y t = cum g y (t / M) := by
    have h2 := cdfAt_eq hg hM ht
    have h3 := cdfAt_eq hg hM (Nat.zero_le M)
    have h4 : cdfAt g M t = ∫ x in Iic ((t:ℝ) / M), g x := by
      rw [cdfAt]
      have e : ∫ x in Iic ((t:ℝ) / M), g x = (∫ x in Iic (0:ℝ), g x) + ∫ x in (0:ℝ)..(t / M), g x := by
        rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrable.integrableOn
          hg.integrable.integrableOn]; ring
      have h5 : ∫ x in Iic (0:ℝ), g x = 0 := by
        have := cum_low (N := 1) (y := fun _ => (1:ℝ)) hg (by simp) le_rfl
        simp only [cum, Finset.univ_unique, Finset.sum_singleton,
          ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 0), Nat.cast_one, one_mul, zero_sub, neg_eq_zero] at this
        exact this
      rw [e, h5, zero_add]
      have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
        (a := fun i : ℕ => (i:ℝ) / M) (n := t) fun i _ => hg.integrable.intervalIntegrable
      simp only [Nat.cast_zero, zero_div] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pr_eq, ucell_eq, intervalIntegral.integral_of_le (by gcongr; simp)]
      push_cast; rfl
    rw [ecum, min_eq_left ht, h4, cum]
  rw [tk_eq hM]
  rcases le_total z 0 with hz | hz
  · rw [Int.toNat_eq_zero.2 hz, Nat.min_zero, h1 0 (Nat.zero_le _), Nat.cast_zero, zero_div,
      cum_low hg hy le_rfl, cum_low hg hy]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz) hM'.le
  · rcases le_total z M with hz' | hz'
    · rw [min_eq_right (by omega), h1 _ (by omega)]
      congr 2; exact_mod_cast Int.toNat_of_nonneg hz
    · rw [min_eq_left (by omega), h1 M le_rfl, div_self hM'.ne', cum_high hg hy le_rfl,
        cum_high hg hy]
      rw [le_div_iff₀ hM', one_mul]; exact_mod_cast hz'

/-- The increment of a sequence of partial sums over bin k. -/
def jump (M : ℕ) (h a : ℝ) (H : ℕ → ℝ) (k : ℤ) : ℝ :=
  H (tk M (a + (k + 1) * h)) - H (tk M (a + k * h))

theorem onMesh_succ (hm : OnMesh M h a) (k : ℤ) : ∃ z : ℤ, a + (k + 1) * h = z / M := by
  have := hm (k + 1); push_cast at this; exact this

theorem lt_tk (hM : 0 < M) (z : ℤ) (c : Fin M) :
    ((c:ℝ) + 1) / M ≤ z / M ↔ (c:ℕ) < tk M (z / M) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [div_le_div_iff_of_pos_right hM', tk_eq hM]
  have h1 : ((c:ℝ) + 1 ≤ z) ↔ ((c:ℕ):ℤ) + 1 ≤ z := by exact_mod_cast Iff.rfl
  rw [h1]
  have := c.2
  omega

theorem atomB_iff (hM : 0 < M) (hh : 0 < h) (hm : OnMesh M h a) (c : Fin M) (k : ℤ) :
    atomB M h a c = k ↔ tk M (a + k * h) ≤ c ∧ (c:ℕ) < tk M (a + (k + 1) * h) := by
  obtain ⟨z, hz⟩ := hm k
  obtain ⟨z', hz'⟩ := onMesh_succ hm k
  rw [atomB, bin_eq_iff hh, cell, mem_Ioc, hz, hz', lt_tk hM, ← not_le, lt_tk hM, not_lt]

theorem onMesh_fits (hM : 0 < M) (hh : 0 < h) (hm : OnMesh M h a) : Fits M h a := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  intro c x hx
  obtain ⟨z, hz⟩ := hm (atomB M h a c)
  have h0 := (bin_eq_iff hh).1 (rfl : atomB M h a c = atomB M h a c)
  rw [mem_ucell] at hx
  refine (bin_eq_iff hh).2 ⟨lt_of_le_of_lt ?_ hx.1, hx.2.trans h0.2⟩
  have h1 := h0.1
  rw [hz, div_lt_div_iff_of_pos_right hM'] at h1
  rw [hz, div_le_div_iff_of_pos_right hM']
  have : z < (c:ℕ) + 1 := by exact_mod_cast h1
  exact_mod_cast Int.lt_add_one_iff.1 this

theorem tk_mono (M : ℕ) : Monotone (tk M) := fun x x' h => by
  unfold tk
  have : ⌈x * M⌉ ≤ ⌈x' * M⌉ := Int.ceil_le_ceil (by gcongr)
  omega

/-- On the Gaussian side the increments are those of `Form`. -/
theorem jump_gcum (hM : 0 < M) (hh : 0 < h) (hm : OnMesh M h a) (w : Fin M → ℝ) (k : ℤ) :
    jump M h a (gcum g N M w) k = √N * incr (atomP g M) (atomB M h a) k w := by
  set t := tk M (a + k * h) with ht
  set t' := tk M (a + (k + 1) * h) with ht'
  have htt : t ≤ t' := tk_mono M (by linarith)
  have h1 (c : Fin M) : (if atomB M h a c = k then (1:ℝ) else 0) =
      (if (c:ℕ) < t' then 1 else 0) - if (c:ℕ) < t then 1 else 0 := by
    rw [if_congr (atomB_iff hM hh hm c k) rfl rfl, ← ht, ← ht']
    by_cases a1 : (c:ℕ) < t
    · rw [ite_eq_right fun h => not_lt.2 h.1 a1, ite_eq_left (a1.trans_le htt), ite_eq_left a1, sub_self]
    · by_cases a2 : (c:ℕ) < t'
      · rw [ite_eq_left ⟨not_lt.1 a1, a2⟩, ite_eq_left a2, ite_eq_right a1, sub_zero]
      · rw [ite_eq_right fun h => a2 h.2, ite_eq_right a2, ite_eq_right a1, sub_zero]
  have h2 (s : ℕ) : cdfAt g M (min s M) = ∑ c : Fin M, atomP g M c * if (c:ℕ) < s then 1 else 0 := by
    have := Fin.sum_univ_eq_sum_range (fun c => pr g M c * if c < s then (1:ℝ) else 0) M
    rw [show (∑ c : Fin M, atomP g M c * if (c:ℕ) < s then 1 else 0) =
      ∑ c : Fin M, pr g M c * if (c:ℕ) < s then 1 else 0 from rfl, this, cdfAt]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; tauto
  have h3 : binP (atomP g M) (atomB M h a) k = cdfAt g M (min t' M) - cdfAt g M (min t M) := by
    rw [h2, h2, binP, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, ← h1]; split_ifs <;> simp
  rw [jump, ← ht, ← ht', gcum, gcum, incr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h1, h3]
  simp only [atomP]; ring

end OracleCount.RegularSecond.LineGap
