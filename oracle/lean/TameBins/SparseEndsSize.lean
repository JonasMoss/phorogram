module

public import TameBins.SparseEndsChart
import Mathlib.Tactic

/-!
# The size of a far region at an end of index one

`Slow ψ a`: all powers `u ^ β * ψ u` with `β > 1` increase far out, `u ^ (1/2) * ψ u` decreases, and
`ψ` is integrable. If `n ψ (v n) = δ`, then `n ∫_{v n}^∞ ψ` is larger than every power `n ^ β`,
`β < 1`, and larger than `v n`, in order.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Ends

variable {ψ : ℝ → ℝ} {a b δ β : ℝ} {v : ℕ → ℝ}

structure Slow (ψ : ℝ → ℝ) (a : ℝ) : Prop where
  one_le : 1 ≤ a
  pos : ∀ u ∈ Ici a, 0 < ψ u
  cont : ContinuousOn ψ (Ici a)
  int : IntegrableOn ψ (Ioi a)
  anti : AntitoneOn (fun u => u ^ (1 / 2 : ℝ) * ψ u) (Ici a)
  mono : MonotoneOn (fun u => u ^ (5 / 4 : ℝ) * ψ u) (Ici a)
  late : ∀ β : ℝ, 1 < β → ∃ b, MonotoneOn (fun u => u ^ β * ψ u) (Ici b)

/-- If `u ^ α * ψ u` decreases with an `α ≥ 0`, then `ψ` decreases. -/
theorem antitone_of_rpow {α : ℝ} (hα : 0 ≤ α) (ha : 0 < a) (h0 : ∀ u ∈ Ici a, 0 ≤ ψ u)
    (h : AntitoneOn (fun u => u ^ α * ψ u) (Ici a)) : AntitoneOn ψ (Ici a) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := ha.trans_le hx
  have h1 : y ^ α * ψ y ≤ x ^ α * ψ x := h hx hy hxy
  have h2 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0.le hxy hα) (h0 y hy)
  exact le_of_mul_le_mul_left (h2.trans h1) (Real.rpow_pos_of_pos hx0 _)

theorem Slow.antitone (h : Slow ψ a) : AntitoneOn ψ (Ici a) :=
  antitone_of_rpow (by norm_num) (one_pos.trans_le h.one_le) (fun u hu => (h.pos u hu).le) h.anti

theorem Slow.tendsto_zero (h : Slow ψ a) : Tendsto ψ atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => a ^ (1 / 2 : ℝ) * ψ a * u ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
      (a ^ (1 / 2 : ℝ) * ψ a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with u hu using (h.pos u hu).le
  · filter_upwards [eventually_ge_atTop a] with u hu
    have hu0 : 0 < u := one_pos.trans_le (h.one_le.trans hu)
    have h2 : u ^ (1 / 2 : ℝ) * ψ u ≤ a ^ (1 / 2 : ℝ) * ψ a := h.anti self_mem_Ici hu hu
    rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    linarith

theorem choose_eventually {P : ℕ → ℝ → Prop} (h : ∀ᶠ n in atTop, ∃ u, P n u) :
    ∃ v : ℕ → ℝ, ∀ᶠ n in atTop, P n (v n) := by
  classical
  refine ⟨fun n => if h : ∃ u, P n u then h.choose else 0, h.mono fun n hn => ?_⟩
  simp only [dite_eq_left hn]
  exact hn.choose_spec

/-- The place where `n ψ = δ`. -/
theorem Slow.exists_level (h : Slow ψ a) (hδ : 0 < δ) :
    ∃ v : ℕ → ℝ, ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * ψ (v n) = δ := by
  refine choose_eventually (P := fun n u => a ≤ u ∧ n * ψ u = δ) ?_
  have h1 : Tendsto (fun n : ℕ => δ / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat δ
  filter_upwards [h1.eventually_lt_const (h.pos a self_mem_Ici), eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := Nat.cast_pos.2 h0
  obtain ⟨b, hb, hab⟩ := ((h.tendsto_zero.eventually_lt_const (div_pos hδ h0')).and
    (eventually_ge_atTop a)).exists
  obtain ⟨u, hu, h2⟩ := intermediate_value_Icc' hab (h.cont.mono Icc_subset_Ici_self)
    ⟨hb.le, hn.le⟩
  exact ⟨u, hu.1, by rw [h2]; field_simp⟩

theorem Slow.level_top (h : Slow ψ a) (hv : ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * ψ (v n) = δ) :
    Tendsto v atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hB := h.pos (max a b) (le_max_left a b)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ψ (max a b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hB
  filter_upwards [hv, h1.eventually_gt_atTop δ] with n hn h2
  by_contra! h3
  have h4 := h.antitone hn.1 (le_max_left a b) (h3.le.trans (le_max_right a b))
  have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith [hn.2]

/-- `n` times the mass beyond `v n`. -/
def beyond (ψ : ℝ → ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ := n * ∫ u in Ioi (v n), ψ u

theorem Slow.beyond_div (h : Slow ψ a) (hv : ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * ψ (v n) = δ) :
    Tendsto (fun n => beyond ψ v n / n) atTop (𝓝 0) := by
  have h1 := Exhaust.tail_top ((integrable_indicator_iff measurableSet_Ioi).2 h.int)
  refine (h1.comp (h.level_top hv)).congr' ?_
  filter_upwards [hv, eventually_gt_atTop 0] with n hn h0
  have h0' : (n : ℝ) ≠ 0 := by positivity
  rw [beyond, mul_div_cancel_left₀ _ h0']
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  exact indicator_of_mem (hn.1.trans_lt hu) _

/-- Karamata's bound: the mass beyond `v` is at least `v ψ(v) / η` for each `η`. -/
theorem Slow.mass_ge (h : Slow ψ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ v in atTop, v * ψ v / η ≤ ∫ u in Ioi v, ψ u := by
  obtain ⟨b, hb⟩ := h.late (1 + η) (by linarith)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b] with v h1 h2
  have h0 : 0 < v := one_pos.trans_le (h.one_le.trans h1)
  have hi : IntegrableOn (fun u : ℝ => v ^ (1 + η) * ψ v * u ^ (-(1 + η))) (Ioi v) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) h0).const_mul _
  have h3 : ∫ u in Ioi v, v ^ (1 + η) * ψ v * u ^ (-(1 + η)) = v * ψ v / η := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) h0,
      show -(1 + η) + 1 = -η by ring, neg_div_neg_eq, Real.rpow_add h0, Real.rpow_one,
      Real.rpow_neg h0.le]
    have := (Real.rpow_pos_of_pos h0 η).ne'
    field_simp
  rw [← h3]
  refine setIntegral_mono_on hi (h.int.mono_set (Ioi_subset_Ioi h1)) measurableSet_Ioi
    fun u hu => ?_
  have hu0 : 0 < u := h0.trans hu
  have h4 : v ^ (1 + η) * ψ v ≤ u ^ (1 + η) * ψ u := hb h2 (h2.trans (le_of_lt hu)) (le_of_lt hu)
  rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hu0 _)]
  linarith

theorem Slow.beyond_ge (h : Slow ψ a) (hv : ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * ψ (v n) = δ)
    (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, v n ≤ ε * beyond ψ v n := by
  filter_upwards [hv, (h.level_top hv).eventually (h.mass_ge (mul_pos hδ hε))] with n h1 h2
  rw [div_le_iff₀ (mul_pos hδ hε)] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  have e : (n : ℝ) * (v n * ψ (v n)) = δ * v n := by rw [← h1.2]; ring
  rw [e] at h3
  rw [beyond]
  refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hδ
  ring

theorem Slow.level_div (h : Slow ψ a) (hv : ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * ψ (v n) = δ)
    (hδ : 0 < δ) : Tendsto (fun n => v n / beyond ψ v n) atTop (𝓝 0) := by
  have h1 := h.beyond_ge hv hδ one_pos
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [h1, hv] with n h2 h3
    have h4 : 0 < v n := one_pos.trans_le (h.one_le.trans h3.1)
    rw [one_mul] at h2
    exact hc.trans_le (div_nonneg h4.le (h4.le.trans h2))
  · filter_upwards [h1, hv, h.beyond_ge hv hδ (half_pos hc)] with n h2 h3 h5
    have h4 : 0 < v n := one_pos.trans_le (h.one_le.trans h3.1)
    rw [one_mul] at h2
    rw [div_lt_iff₀ (h4.trans_le h2)]
    nlinarith

/-- The mass is larger than each power with exponent less than one. -/
theorem Slow.beyond_pow (h : Slow ψ a) (hv : ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * ψ (v n) = δ)
    (hδ : 0 < δ) (hβ : β < 1) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ β ≤ beyond ψ v n := by
  wlog h0 : 0 < β generalizing β
  · filter_upwards [this (β := 1 / 2) (by norm_num) (by norm_num), eventually_ge_atTop 1]
      with n hn h1
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by linarith)).trans hn
  set B := (1 + β⁻¹) / 2 with hB
  have hβ' : 1 < β⁻¹ := (one_lt_inv₀ h0).2 hβ
  have hB1 : 1 < B := by linarith
  have hBβ : β * B = 1 - (1 - β) / 2 := by rw [hB]; field_simp; ring
  obtain ⟨b, hb⟩ := h.late B hB1
  set b' := max a b
  have hb' : 0 < b' := one_pos.trans_le (h.one_le.trans (le_max_left a b))
  have hc : 0 < b' ^ B * ψ b' :=
    mul_pos (Real.rpow_pos_of_pos hb' _) (h.pos _ (le_max_left a b))
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 - β) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hv, (h.level_top hv).eventually_ge_atTop b', h.beyond_ge hv hδ one_pos,
    hT.eventually_gt_atTop (δ / (b' ^ B * ψ b')), eventually_gt_atTop 0] with n h1 h2 h3 h4 h5
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h5
  rw [one_mul] at h3
  refine le_trans ?_ h3
  by_contra! h6
  have hv0 : 0 < v n := hb'.trans_le h2
  have h7 : b' ^ B * ψ b' ≤ v n ^ B * ψ (v n) :=
    hb (le_max_right a b) ((le_max_right a b).trans h2) h2
  have h8 : v n ^ B ≤ (n : ℝ) ^ (1 - (1 - β) / 2) := by
    rw [← hBβ, Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow hv0.le h6.le (by linarith)
  have h9 : (n : ℝ) * (b' ^ B * ψ b') ≤ δ * (n : ℝ) ^ (1 - (1 - β) / 2) := by
    calc (n : ℝ) * (b' ^ B * ψ b') ≤ n * (v n ^ B * ψ (v n)) := by gcongr
      _ = δ * v n ^ B := by rw [← h1.2]; ring
      _ ≤ _ := by gcongr
  rw [div_lt_iff₀ hc] at h4
  have h10 : (n : ℝ) ^ ((1 - β) / 2) * (n : ℝ) ^ (1 - (1 - β) / 2) = n := by
    rw [← Real.rpow_add hn]; simp
  have h11 := mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos hn (1 - (1 - β) / 2))
  nlinarith

/-! ## The sum over the shells -/

theorem sum_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (-(5 / 6) : ℝ) ≤ 6 * (K : ℝ) ^ (1 / 6 : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    set x := ((K : ℝ) + 1) ^ (1 / 6 : ℝ) with hx
    set y := (K : ℝ) ^ (1 / 6 : ℝ) with hy
    have hx0 : 0 < x := Real.rpow_pos_of_pos hK _
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h1 : x ^ 6 = K + 1 := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
    have h2 : y ^ 6 = K := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : ((K : ℝ) + 1) ^ (-(5 / 6) : ℝ) = (x ^ 5)⁻¹ := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hK.le, ← Real.rpow_neg hK.le]; norm_num
    have h4 : (x ^ 5)⁻¹ ≤ 6 * (x - y) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have e : (1 : ℝ) = (x - y) * (x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 +
          y ^ 5) := by linear_combination h2 - h1
      have h5 : x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5 ≤
          6 * x ^ 5 := by
        have g1 : x ^ 4 * y ≤ x ^ 4 * x := by gcongr
        have g2 : x ^ 3 * y ^ 2 ≤ x ^ 3 * x ^ 2 := by gcongr
        have g3 : x ^ 2 * y ^ 3 ≤ x ^ 2 * x ^ 3 := by gcongr
        have g4 : x * y ^ 4 ≤ x * x ^ 4 := by gcongr
        have g5 : y ^ 5 ≤ x ^ 5 := by gcongr
        nlinarith
      calc (1 : ℝ) = _ := e
        _ ≤ (x - y) * (6 * x ^ 5) := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hyx)
        _ = _ := by ring
    rw [h3]
    linarith

theorem log_two_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- The number of dyadic shells between `a` and `v`. -/
def shells (a v : ℝ) : ℕ := ⌊(v - a) / Real.log 2⌋₊ + 1

theorem shells_le {v : ℝ} (h1 : 1 ≤ a) (h : a ≤ v) : (shells a v : ℝ) ≤ 2 * v := by
  have h0 : 0 < Real.log 2 := by linarith [log_two_ge]
  have h2 : (⌊(v - a) / Real.log 2⌋₊ : ℝ) ≤ (v - a) / Real.log 2 :=
    Nat.floor_le (div_nonneg (sub_nonneg.2 h) h0.le)
  have h3 : (v - a) / Real.log 2 ≤ 2 * (v - a) := by
    rw [div_le_iff₀ h0]; nlinarith [log_two_ge]
  rw [shells]; push_cast; linarith

theorem lt_shells (a v : ℝ) : v < a + shells a v * Real.log 2 := by
  have h0 : 0 < Real.log 2 := by linarith [log_two_ge]
  have h1 := Nat.lt_floor_add_one ((v - a) / Real.log 2)
  rw [div_lt_iff₀ h0] at h1
  rw [shells]; push_cast; linarith

theorem shell_start {v : ℝ} {k : ℕ} (h : a ≤ v) (hk : k < shells a v) : a + k * Real.log 2 ≤ v := by
  have h0 : 0 < Real.log 2 := by linarith [log_two_ge]
  have h1 : (k : ℝ) ≤ (v - a) / Real.log 2 :=
    (Nat.le_floor_iff (div_nonneg (sub_nonneg.2 h) h0.le)).1 (Nat.lt_succ_iff.1 hk)
  rw [le_div_iff₀ h0] at h1
  linarith

theorem Slow.sum_le (h : Slow ψ a) {n : ℕ} {v : ℝ} (hv : a ≤ v) (h1 : n * ψ v = δ) (hδ : 0 < δ) :
    ∑ k ∈ Finset.range (shells a v), (n * ψ (a + k * Real.log 2)) ^ (2 / 3 : ℝ) ≤
      12 * δ ^ (2 / 3 : ℝ) * v := by
  have h0 : 0 < Real.log 2 := by linarith [log_two_ge]
  have hv0 : 0 < v := one_pos.trans_le (h.one_le.trans hv)
  have key : ∀ k ∈ Finset.range (shells a v), (n * ψ (a + k * Real.log 2)) ^ (2 / 3 : ℝ) ≤
      δ ^ (2 / 3 : ℝ) * (2 * v) ^ (5 / 6 : ℝ) * ((k : ℝ) + 1) ^ (-(5 / 6) : ℝ) := by
    intro k hk
    have h2 := shell_start hv (Finset.mem_range.1 hk)
    have h3 : a ≤ a + k * Real.log 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h0.le)
    obtain ⟨w, hw⟩ : ∃ w, w = a + k * Real.log 2 := ⟨_, rfl⟩
    rw [← hw] at h2 h3 ⊢
    have hw0 : 0 < w := one_pos.trans_le (h.one_le.trans h3)
    have h4 : ((k : ℝ) + 1) / 2 ≤ w := by
      have := mul_le_mul_of_nonneg_left log_two_ge (Nat.cast_nonneg (α := ℝ) k)
      linarith [h.one_le]
    have h5 : w ^ (5 / 4 : ℝ) * ψ w ≤ v ^ (5 / 4 : ℝ) * ψ v := h.mono h3 hv h2
    have h6 : n * ψ w ≤ δ * (v / w) ^ (5 / 4 : ℝ) := by
      rw [Real.div_rpow hv0.le hw0.le, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hw0 _)]
      have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)
      calc _ = (n : ℝ) * (w ^ (5 / 4 : ℝ) * ψ w) := by ring
        _ ≤ _ := this
        _ = _ := by rw [← h1]; ring
    have h7 : 0 ≤ n * ψ w := mul_nonneg (Nat.cast_nonneg _) (h.pos w h3).le
    calc (n * ψ w) ^ (2 / 3 : ℝ) ≤ (δ * (v / w) ^ (5 / 4 : ℝ)) ^ (2 / 3 : ℝ) := by gcongr
      _ = δ ^ (2 / 3 : ℝ) * (v / w) ^ (5 / 6 : ℝ) := by
        rw [Real.mul_rpow hδ.le (by positivity), ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ δ ^ (2 / 3 : ℝ) * (2 * v / (k + 1)) ^ (5 / 6 : ℝ) := by
        gcongr δ ^ (2 / 3 : ℝ) * ?_ ^ (5 / 6 : ℝ)
        rw [div_le_div_iff₀ hw0 (by positivity)]
        nlinarith
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
        ring
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.range (shells a v), ((k : ℝ) + 1) ^ (-(5 / 6) : ℝ) ≤
      6 * (2 * v) ^ (1 / 6 : ℝ) := (sum_pow_le _).trans <| by
    gcongr
    exact shells_le h.one_le hv
  calc _ ≤ δ ^ (2 / 3 : ℝ) * (2 * v) ^ (5 / 6 : ℝ) * (6 * (2 * v) ^ (1 / 6 : ℝ)) := by gcongr
    _ = 6 * δ ^ (2 / 3 : ℝ) * ((2 * v) ^ (5 / 6 : ℝ) * (2 * v) ^ (1 / 6 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num; ring

end TameBins.Sparse.Ends
