import LogNeeded.Spikes
import RoughRisk.Interface

/-! # The roughness of spikes

A spike of height a on a cell of length 1/m adds at most 3 (9a²/m)^(1/3) to the sums of order 2/3, for every family of
disjoint intervals. It has 3 jumps, and an interval on which the function is not constant contains a jump of every spike
that it meets. -/

open Set MeasureTheory Function
noncomputable section
namespace OracleCount.LogNeeded
open SharpRisk RoughRisk

variable {m : ℕ} {a : ℝ} {S : Finset ℕ} {g : ℝ → ℝ}

theorem bias_le_of_bdd (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {l r : ℝ} (h : l < r) (c : ℝ) :
    bias g l r ≤ ∫ x in l..r, (g x - c)^2 := by
  have hi {u : ℝ → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, |u x| ≤ D) (p q : ℝ) : IntervalIntegrable u volume p q :=
    (intervalIntegrable_const (c := D)).mono_fun' hu.aestronglyMeasurable (ae_of_all _ hD)
  have h1 := hi hg hC
  have h2 := hi (hg.pow_const 2) (D := C^2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have h0 := sub_pos.mpr h
  have e : prim g r - prim g l = ∫ x in l..r, g x :=
    intervalIntegral.integral_interval_sub_left (h1 _ _) (h1 _ _)
  rw [bias, e, (int_sub_sq (h1 l r) (h2 l r) _).2, (int_sub_sq (h1 l r) (h2 l r) _).2]
  have h3 : 0 ≤ (r-l)*((∫ x in l..r, g x)/(r-l) - c)^2 := by positivity
  have h4 : (r-l)*((∫ x in l..r, g x)/(r-l) - c)^2 = (r-l)*c^2 - 2*c*(∫ x in l..r, g x)
      + 2*((∫ x in l..r, g x)/(r-l))*(∫ x in l..r, g x) - (r-l)*((∫ x in l..r, g x)/(r-l))^2 := by
    field_simp; ring
  linarith

/-- The three jumps of the spike k. -/
def jump (m k : ℕ) (j : Fin 3) : ℝ := (k + (j:ℕ)/2)/m

/-- The number of jumps in the open interval. -/
def jumps (m : ℕ) (S : Finset ℕ) (I : ℝ × ℝ) : ℕ :=
  ∑ k ∈ S, ∑ j : Fin 3, if jump m k j ∈ Ioo I.1 I.2 then 1 else 0

/-- g is a function of the spikes that moves by at most 3a. -/
structure Through (m : ℕ) (a : ℝ) (S : Finset ℕ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  near : ∀ x, |g x - 1| ≤ 3*a
  eq : ∀ x y, spikes m a S x = spikes m a S y → g x = g y
  one : ∀ x, spikes m a S x = 1 → g x = 1

/-- An interval without a jump of the spike k that meets its cell is in one half of it. -/
theorem in_half {k : ℕ} {l r x : ℝ} (hx : x ∈ Ioc l r) (hk : x ∈ box m k)
    (h : ∀ j, jump m k j ∉ Ioo l r) :
    Ioc l r ⊆ Ioc ((k:ℝ)/m) ((k+1/2)/m) ∨ Ioc l r ⊆ Ioc ((k+1/2:ℝ)/m) ((k+1)/m) := by
  have h0 : (k:ℝ)/m ∉ Ioo l r := by simpa [jump] using h 0
  have h1 : (k+1/2:ℝ)/m ∉ Ioo l r := by simpa [jump] using h 1
  have h2 : (k+1:ℝ)/m ∉ Ioo l r := by simpa [jump] using h 2
  have n (p : ℝ) (hp : p ∉ Ioo l r) : p ≤ l ∨ r ≤ p := by
    by_contra! hc; exact hp hc
  rcases box_cases hk with hk | hk
  · left
    refine Ioc_subset_Ioc ((n _ h0).resolve_right ?_) ((n _ h1).resolve_left ?_) <;> rw [not_le]
    exacts [hk.1.trans_le hx.2, hx.1.trans_le hk.2]
  · right
    refine Ioc_subset_Ioc ((n _ h1).resolve_right ?_) ((n _ h2).resolve_left ?_) <;> rw [not_le]
    exacts [hk.1.trans_le hx.2, hx.1.trans_le hk.2]

/-- The squared distance to the mean is at most 9a²/m for each jump in the interval. -/
theorem bias_jumps (hm : 0 < m) (hg : Through m a S g) {I : ℝ × ℝ} (hI : I.1 < I.2) :
    bias g I.1 I.2 ≤ 9*a^2/m * jumps m S I := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hC (x) : |g x| ≤ 3*a + 1 := by
    have := abs_le.mp (hg.near x)
    rw [abs_le]; constructor <;> linarith
  by_cases h : ∃ k ∈ S, ∃ x ∈ Ioc I.1 I.2, x ∈ box m k ∧ ∀ j, jump m k j ∉ Ioo I.1 I.2
  · obtain ⟨k, hk, x, hx, hxk, hj⟩ := h
    have hc : ∀ y ∈ Ioc I.1 I.2, g y = g x := by
      intro y hy
      obtain ⟨b1, b2⟩ := half_lt hm k
      rcases in_half hx hxk hj with h | h
      · have e (z) (hz : z ∈ Ioc I.1 I.2) : spikes m a S z = 1 + a * 1 := by
          rw [spikes_mem hm hk ⟨(h hz).1, (h hz).2.trans b2.le⟩, bump_left (h hz)]
        exact hg.eq _ _ ((e y hy).trans (e x hx).symm)
      · have e (z) (hz : z ∈ Ioc I.1 I.2) : spikes m a S z = 1 + a * (-1) := by
          rw [spikes_mem hm hk ⟨b1.trans (h hz).1, (h hz).2⟩, bump_right (h hz)]
        exact hg.eq _ _ ((e y hy).trans (e x hx).symm)
    refine (bias_le_of_bdd hg.meas hC hI (g x)).trans ?_
    rw [intervalIntegral.integral_of_le hI.le, setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) fun y hy => by
      simp [hc y hy]]
    simp only [integral_zero]; positivity
  · push Not at h
    have hb (k) : MeasurableSet (box m k) := measurableSet_Ioc
    let T := S.filter fun k => ∃ j, jump m k j ∈ Ioo I.1 I.2
    have hT : (T.card : ℝ) ≤ jumps m S I := by
      rw [Finset.card_eq_sum_ones, jumps]
      norm_cast
      refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      rw [ite_eq_left hj]
    have hi (k) : Integrable ((box m k).indicator (1 : ℝ → ℝ)) volume :=
      (integrable_indicator_iff (hb k)).mpr (integrableOn_const (by simp [box]) (by simp))
    have hp (x) (hx : x ∈ Ioc I.1 I.2) : (g x - 1)^2 ≤ 9*a^2 * ∑ k ∈ T, (box m k).indicator 1 x := by
      have n0 (k) : 0 ≤ (box m k).indicator (1 : ℝ → ℝ) x := indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases h1 : ∃ k ∈ S, x ∈ box m k
      · obtain ⟨k, hk, hxk⟩ := h1
        have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hk, h k hk x hx hxk⟩
        have h2 := Finset.single_le_sum (fun k _ => n0 k) hkT
        rw [indicator_of_mem hxk, Pi.one_apply] at h2
        have h3 := abs_le.mp (hg.near x)
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 9*a^2)]
      · push Not at h1
        rw [hg.one x (spikes_out hm h1)]
        have := Finset.sum_nonneg fun k (_ : k ∈ T) => n0 k
        norm_num; positivity
    have hs := (integrable_finsetSum T fun k _ => hi k).const_mul (9*a^2)
    refine (bias_le_of_bdd hg.meas hC hI 1).trans ?_
    rw [intervalIntegral.integral_of_le hI.le]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hs.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioc hp)).trans ?_
    refine (setIntegral_le_integral hs (ae_of_all _ fun x => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => zero_le_one) _))).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
    have e (k) : ∫ x, (box m k).indicator (1 : ℝ → ℝ) x = 1/m := by
      rw [integral_indicator_one (hb k), box_vol hm]
    simp only [e, Finset.sum_const, nsmul_eq_mul]
    calc _ = 9*a^2/m * T.card := by ring
      _ ≤ _ := by gcongr

/-- **The roughness of spikes** of order 2/3. -/
theorem rough_spikes (hm : 0 < m) (hg : Through m a S g) {F : Finset (ℝ × ℝ)} (hF : Family F) :
    rough g F ≤ 3 * S.card * (9*a^2/m)^(1/3:ℝ) := by
  have h1 (I) (hI : I ∈ F) : bias g I.1 I.2 ^ (1/3:ℝ) ≤ (9*a^2/m)^(1/3:ℝ) * jumps m S I := by
    have hl := (hF.sub I hI).2.1
    refine (Real.rpow_le_rpow (bias_nonneg hl.le) (bias_jumps hm hg hl) (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    rcases Nat.eq_zero_or_pos (jumps m S I) with h | h
    · rw [h]; norm_num
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast h) (by norm_num)
  have h2 : ∑ I ∈ F, jumps m S I ≤ 3 * S.card := by
    simp only [jumps]
    rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _j : Fin 3, 1 := Finset.sum_le_sum fun j _ => ?_
      _ = 3 := by simp
    rw [← Finset.card_filter, Finset.card_le_one]
    intro I hI J hJ
    rw [Finset.mem_filter] at hI hJ
    exact hF.disj.elim_set hI.1 hJ.1 _ (Ioo_subset_Ioc_self hI.2) (Ioo_subset_Ioc_self hJ.2)
  calc _ ≤ ∑ I ∈ F, (9*a^2/m)^(1/3:ℝ) * jumps m S I := Finset.sum_le_sum h1
    _ = (9*a^2/m)^(1/3:ℝ) * (∑ I ∈ F, jumps m S I : ℕ) := by rw [← Finset.mul_sum]; push_cast; rfl
    _ ≤ (9*a^2/m)^(1/3:ℝ) * (3 * S.card : ℕ) := by gcongr
    _ = _ := by push_cast; ring

end OracleCount.LogNeeded
