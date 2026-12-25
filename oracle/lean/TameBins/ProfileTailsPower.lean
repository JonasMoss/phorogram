module

public import TameBins.SparseEndsSize
import Mathlib.Tactic

/-!
# The size of an end with an index between 1 and 3/2

`Power ψ p a`: far out `u ^ q * ψ u` increases for each `q > p` and `u ^ r * ψ u` decreases for each
`r < p`. For the level `n ψ (A n) = 1` this gives `n ψ (A n w) → w ^ (-p)` and `A n ≥ n ^ s` for
`s < 1 / p`. The sums over the shells and the tails are bounded with explicit constants.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends

variable {ψ φ : ℝ → ℝ} {p a b q r s w x y v V B C : ℝ} {A : ℕ → ℝ} {n : ℕ}

structure Power (ψ : ℝ → ℝ) (p a : ℝ) : Prop where
  one_lt : 1 < p
  lt : p < 3 / 2
  one_le : 1 ≤ a
  pos : ∀ u ∈ Ici a, 0 < ψ u
  cont : ContinuousOn ψ (Ici a)
  int : IntegrableOn ψ (Ioi a)
  anti : AntitoneOn (fun u => u ^ ((p + 1) / 2) * ψ u) (Ici a)
  mono : MonotoneOn (fun u => u ^ (p / 2 + 3 / 4) * ψ u) (Ici a)
  early : ∀ r < p, ∃ b, AntitoneOn (fun u => u ^ r * ψ u) (Ici b)
  late : ∀ q, p < q → ∃ b, MonotoneOn (fun u => u ^ q * ψ u) (Ici b)

/-- `A n` is far out and `n ψ (A n) = 1`. -/
def IsLevel (ψ : ℝ → ℝ) (a : ℝ) (A : ℕ → ℝ) : Prop := ∀ᶠ n : ℕ in atTop, a ≤ A n ∧ n * ψ (A n) = 1

namespace Power

theorem a_pos (h : Power ψ p a) : 0 < a := one_pos.trans_le h.one_le

theorem antitone (h : Power ψ p a) : AntitoneOn ψ (Ici a) :=
  antitone_of_rpow (by linarith [h.one_lt]) h.a_pos (fun u hu => (h.pos u hu).le) h.anti

theorem tendsto_zero (h : Power ψ p a) : Tendsto ψ atTop (𝓝 0) := by
  have hr : 0 < (p + 1) / 2 := by linarith [h.one_lt]
  have h1 : Tendsto (fun u : ℝ => a ^ ((p + 1) / 2) * ψ a * u ^ (-((p + 1) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hr).const_mul (a ^ ((p + 1) / 2) * ψ a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with u hu using (h.pos u hu).le
  · filter_upwards [eventually_ge_atTop a] with u hu
    have hu0 : 0 < u := h.a_pos.trans_le hu
    have h2 : u ^ ((p + 1) / 2) * ψ u ≤ a ^ ((p + 1) / 2) * ψ a := h.anti self_mem_Ici hu hu
    rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    linarith

theorem exists_level (h : Power ψ p a) : ∃ A, IsLevel ψ a A := by
  refine choose_eventually (P := fun n u => a ≤ u ∧ n * ψ u = 1) ?_
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  filter_upwards [h1.eventually_lt_const (h.pos a self_mem_Ici), eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := Nat.cast_pos.2 h0
  obtain ⟨b, hb, hab⟩ := ((h.tendsto_zero.eventually_lt_const (div_pos one_pos h0')).and
    (eventually_ge_atTop a)).exists
  obtain ⟨u, hu, h2⟩ := intermediate_value_Icc' hab (h.cont.mono Icc_subset_Ici_self)
    ⟨hb.le, hn.le⟩
  exact ⟨u, hu.1, by rw [h2]; field_simp⟩

theorem level_top (h : Power ψ p a) (hA : IsLevel ψ a A) : Tendsto A atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hB := h.pos (max a b) (le_max_left a b)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ψ (max a b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hB
  filter_upwards [hA, h1.eventually_gt_atTop 1] with n hn h2
  by_contra! h3
  have h4 := h.antitone hn.1 (le_max_left a b) (h3.le.trans (le_max_right a b))
  have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith [hn.2]

theorem level_ge (h : Power ψ p a) (hA : IsLevel ψ a A) (hw : 0 < w) (b : ℝ) :
    ∀ᶠ n in atTop, b ≤ A n * w :=
  ((h.level_top hA).atTop_mul_const hw).eventually_ge_atTop b

/-- `n ψ (A n w)` lies between two powers of `w`. -/
theorem between_powers (h : Power ψ p a) (hA : IsLevel ψ a A) (hw : 0 < w) (hr : r < p)
    (hq : p < q) : ∀ᶠ n : ℕ in atTop, min (w ^ (-r)) (w ^ (-q)) ≤ n * ψ (A n * w) ∧
      n * ψ (A n * w) ≤ max (w ^ (-r)) (w ^ (-q)) := by
  obtain ⟨b, hb⟩ := h.early r hr
  obtain ⟨c, hc⟩ := h.late q hq
  filter_upwards [hA, h.level_ge hA hw b, h.level_ge hA hw c,
    (h.level_top hA).eventually_ge_atTop b, (h.level_top hA).eventually_ge_atTop c]
    with n h1 h2 h3 h4 h5
  have h0 : 0 < A n := h.a_pos.trans_le h1.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : ∀ t : ℝ, (n : ℝ) * ((A n * w) ^ t * ψ (A n * w)) =
      A n ^ t * (w ^ t * (n * ψ (A n * w))) := fun t => by
    rw [Real.mul_rpow h0.le hw.le]; ring
  have e' : ∀ t : ℝ, (n : ℝ) * (A n ^ t * ψ (A n)) = A n ^ t * 1 := fun t => by rw [← h1.2]; ring
  have g : ∀ t : ℝ, 0 < A n ^ t := fun t => Real.rpow_pos_of_pos h0 _
  have k : ∀ t : ℝ, 0 < w ^ t := fun t => Real.rpow_pos_of_pos hw _
  rcases le_total 1 w with h6 | h6
  · have h7 : A n ≤ A n * w := le_mul_of_one_le_right h0.le h6
    have h8 := mul_le_mul_of_nonneg_left (hb h4 h2 h7) hn
    have h9 := mul_le_mul_of_nonneg_left (hc h5 h3 h7) hn
    simp only [e, e'] at h8 h9
    replace h8 := le_of_mul_le_mul_left h8 (g r)
    replace h9 := le_of_mul_le_mul_left h9 (g q)
    refine ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_left _ _)⟩
    · rw [Real.rpow_neg hw.le, inv_le_iff_one_le_mul₀ (k q)]; linarith
    · rw [Real.rpow_neg hw.le, ← one_div, le_div_iff₀ (k r)]; linarith
  · have h7 : A n * w ≤ A n := mul_le_of_le_one_right h0.le h6
    have h8 := mul_le_mul_of_nonneg_left (hb h2 h4 h7) hn
    have h9 := mul_le_mul_of_nonneg_left (hc h3 h5 h7) hn
    simp only [e, e'] at h8 h9
    replace h8 := le_of_mul_le_mul_left h8 (g r)
    replace h9 := le_of_mul_le_mul_left h9 (g q)
    refine ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
    · rw [Real.rpow_neg hw.le, inv_le_iff_one_le_mul₀ (k r)]; linarith
    · rw [Real.rpow_neg hw.le, ← one_div, le_div_iff₀ (k q)]; linarith

/-- **(6.2)** `n ψ (A n w) → w ^ (-p)`. -/
theorem scaled (h : Power ψ p a) (hA : IsLevel ψ a A) (hw : 0 < w) :
    Tendsto (fun n : ℕ => n * ψ (A n * w)) atTop (𝓝 (w ^ (-p))) := by
  have hc : Tendsto (fun t : ℝ => w ^ (-t)) (𝓝 p) (𝓝 (w ^ (-p))) :=
    (Continuous.rpow continuous_const continuous_neg fun _ => .inl hw.ne').tendsto p
  have pick : ∀ P : ℝ → Prop, (∀ᶠ t in 𝓝 p, P t) → ∃ r q, r < p ∧ p < q ∧ P r ∧ P q := by
    intro P hP
    obtain ⟨r, h1, h2⟩ := ((hP.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio p))).exists
    obtain ⟨q, h3, h4⟩ := ((hP.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi p))).exists
    exact ⟨r, q, h2, h4, h1, h3⟩
  refine tendsto_order.2 ⟨fun c h1 => ?_, fun c h1 => ?_⟩
  · obtain ⟨r, q, hr, hq, h2, h3⟩ := pick _ (hc.eventually_const_lt h1)
    exact (h.between_powers hA hw hr hq).mono fun n hn => (lt_min h2 h3).trans_le hn.1
  · obtain ⟨r, q, hr, hq, h2, h3⟩ := pick _ (hc.eventually_lt_const h1)
    exact (h.between_powers hA hw hr hq).mono fun n hn => hn.2.trans_lt (max_lt h2 h3)

/-- `A n` is larger than each power with exponent less than `1 / p`. -/
theorem level_pow (h : Power ψ p a) (hA : IsLevel ψ a A) (hs : s * p < 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ A n := by
  have hp : 0 < p := one_pos.trans h.one_lt
  wlog h0 : 0 < s generalizing s
  · have hs' : 1 / (2 * p) * p < 1 := by field_simp; norm_num
    filter_upwards [this hs' (by positivity), eventually_ge_atTop 1] with n hn h1
    refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) ?_).trans hn
    exact (not_lt.1 h0).trans (by positivity)
  obtain ⟨q, h1, h2⟩ := exists_between ((lt_div_iff₀' h0).2 hs)
  have h3 : s * q < 1 := (lt_div_iff₀' h0).1 h2
  have hq : 0 < q := hp.trans h1
  obtain ⟨b, hb⟩ := h.late q h1
  set b' := max a b
  have hb' : 0 < b' := h.a_pos.trans_le (le_max_left a b)
  have hc : 0 < b' ^ q * ψ b' := mul_pos (Real.rpow_pos_of_pos hb' _) (h.pos _ (le_max_left a b))
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - s * q)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hA, (h.level_top hA).eventually_ge_atTop b',
    hT.eventually_gt_atTop (b' ^ q * ψ b')⁻¹, eventually_gt_atTop 0] with n h4 h5 h6 h7
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h7
  have hA0 : 0 < A n := hb'.trans_le h5
  have h8 : b' ^ q * ψ b' ≤ A n ^ q * ψ (A n) :=
    hb (le_max_right a b) ((le_max_right a b).trans h5) h5
  have h9 := mul_le_mul_of_nonneg_left h8 hn.le
  have h10 : (n : ℝ) * (A n ^ q * ψ (A n)) = A n ^ q := by linear_combination A n ^ q * h4.2
  rw [h10] at h9
  rw [← Real.rpow_le_rpow_iff (by positivity) hA0.le hq, ← Real.rpow_mul hn.le]
  refine le_trans ?_ h9
  have h11 : (n : ℝ) ^ (s * q) * (n : ℝ) ^ (1 - s * q) = n := by rw [← Real.rpow_add hn]; simp
  rw [inv_lt_iff_one_lt_mul₀ hc] at h6
  have h12 := Real.rpow_pos_of_pos hn (s * q)
  calc (n : ℝ) ^ (s * q) ≤ (n : ℝ) ^ (s * q) * ((n : ℝ) ^ (1 - s * q) * (b' ^ q * ψ b')) :=
        le_mul_of_one_le_right h12.le h6.le
    _ = n * (b' ^ q * ψ b') := by linear_combination (b' ^ q * ψ b') * h11

end Power

/-! ## Tails -/

/-- `n` times the mass beyond `x`. -/
def tail (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := n * ∫ u in Ioi x, ψ u

theorem tail_sub (hi : IntegrableOn ψ (Ioi a)) (hx : a ≤ x) (hxy : x ≤ y) :
    tail ψ n x - tail ψ n y = n * ∫ u in Ioc x y, ψ u := by
  have h1 := setIntegral_union (μ := volume) (f := ψ) (Ioc_disjoint_Ioi_same (a := x) (b := y))
    measurableSet_Ioi (hi.mono_set fun u hu => hx.trans_lt hu.1)
    (hi.mono_set (Ioi_subset_Ioi (hx.trans hxy)))
  rw [Ioc_union_Ioi_eq_Ioi hxy] at h1
  rw [tail, tail, h1]; ring

namespace Power

theorem tail_nonneg (h : Power ψ p a) (hx : a ≤ x) : 0 ≤ tail ψ n x :=
  mul_nonneg (Nat.cast_nonneg n) (setIntegral_nonneg measurableSet_Ioi fun u hu =>
    (h.pos u (hx.trans (le_of_lt hu))).le)

theorem tail_drop (h : Power ψ p a) (hx : a ≤ x) (hxy : x ≤ y) :
    (y - x) * (n * ψ y) ≤ tail ψ n x - tail ψ n y := by
  rw [tail_sub h.int hx hxy]
  have h1 : ∫ _ in Ioc x y, ψ y ≤ ∫ u in Ioc x y, ψ u :=
    setIntegral_mono_on (by simp) (h.int.mono_set fun u hu => hx.trans_lt hu.1) measurableSet_Ioc
      fun u hu => h.antitone (hx.trans hu.1.le) (hx.trans hxy) hu.2
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy, smul_eq_mul] at h1
  have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem tail_scaled (h : Power ψ p a) (hA : IsLevel ψ a A) (hx : 0 < x) (hxy : x < y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * A n ≤ tail ψ n (A n * x) - tail ψ n (A n * y) := by
  have hy := hx.trans hxy
  have h1 : 0 < y ^ (-p) := Real.rpow_pos_of_pos hy _
  refine ⟨(y - x) * (y ^ (-p) / 2), mul_pos (sub_pos.2 hxy) (half_pos h1), ?_⟩
  filter_upwards [hA, h.level_ge hA hx a,
    (h.scaled hA hy).eventually_const_lt (half_lt_self h1)] with n h2 h3 h4
  have h0 : 0 < A n := h.a_pos.trans_le h2.1
  refine le_trans ?_ (h.tail_drop h3 (mul_le_mul_of_nonneg_left hxy.le h0.le))
  have h5 := mul_le_mul_of_nonneg_left h4.le (mul_pos h0 (sub_pos.2 hxy)).le
  calc _ = A n * (y - x) * (y ^ (-p) / 2) := by ring
    _ ≤ _ := h5
    _ = _ := by ring

theorem tail_div (h : Power ψ p a) (hA : IsLevel ψ a A) (hx : 0 < x) :
    Tendsto (fun n => tail ψ n (A n * x) / n) atTop (𝓝 0) := by
  have h1 := Exhaust.tail_top ((integrable_indicator_iff measurableSet_Ioi).2 h.int)
  refine (h1.comp ((h.level_top hA).atTop_mul_const hx)).congr' ?_
  filter_upwards [h.level_ge hA hx a, eventually_gt_atTop 0] with n hn h0
  have h0' : (n : ℝ) ≠ 0 := by positivity
  rw [tail, mul_div_cancel_left₀ _ h0']
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  exact indicator_of_mem (hn.trans_lt hu) _

end Power

/-- The mass beyond `x` below a power. -/
theorem mass_le (hx : 0 < x) (hr : 1 < r) (hi : IntegrableOn ψ (Ioi x))
    (h : ∀ u ∈ Ioi x, ψ u ≤ B * u ^ (-r)) :
    ∫ u in Ioi x, ψ u ≤ B * (x ^ (1 - r) / (r - 1)) := by
  have h3 : ∫ u in Ioi x, ψ u ≤ ∫ u in Ioi x, B * u ^ (-r) :=
    setIntegral_mono_on hi ((integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul B)
      measurableSet_Ioi h
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx,
    show -r + 1 = -(r - 1) by ring, neg_div_neg_eq, neg_sub] at h3
  exact h3

/-- **Outside.** -/
theorem Power.outside (h : Power ψ p a) (hA : IsLevel ψ a A) : ∀ᶠ n in atTop, ∀ v ∈ Ioo (0 : ℝ) 1,
    tail ψ n (A n * (1 / v)) ≤ 2 / (p - 1) * v ^ ((p - 1) / 2) * A n := by
  filter_upwards [hA] with n h1 v hv
  have h0 : 0 < A n := h.a_pos.trans_le h1.1
  have h2 : A n ≤ A n * (1 / v) := le_mul_of_one_le_right h0.le ((one_le_div hv.1).2 hv.2.le)
  have hx : 0 < A n * (1 / v) := h0.trans_le h2
  have hp := h.one_lt
  have h3 := mass_le (r := (p + 1) / 2) (B := A n ^ ((p + 1) / 2) * ψ (A n)) hx (by linarith)
    (h.int.mono_set (Ioi_subset_Ioi (h1.1.trans h2))) fun u hu => by
      have hu0 : 0 < u := hx.trans hu
      have h4 : u ^ ((p + 1) / 2) * ψ u ≤ A n ^ ((p + 1) / 2) * ψ (A n) :=
        h.anti h1.1 (h1.1.trans (h2.trans (le_of_lt hu))) (h2.trans (le_of_lt hu))
      rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
      linarith
  rw [tail]
  refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)).trans (le_of_eq ?_)
  have h5 : (A n * (1 / v)) ^ (1 - (p + 1) / 2) = A n ^ (1 - (p + 1) / 2) * v ^ ((p - 1) / 2) := by
    rw [Real.mul_rpow h0.le (by have := hv.1; positivity), one_div, Real.inv_rpow hv.1.le,
      ← Real.rpow_neg hv.1.le]
    ring_nf
  have h6 : A n ^ ((p + 1) / 2) * A n ^ (1 - (p + 1) / 2) = A n := by
    rw [← Real.rpow_add h0]; simp
  have h7 : (p + 1) / 2 - 1 = (p - 1) / 2 := by ring
  have h8 : p - 1 ≠ 0 := by linarith
  rw [h5, h7]
  calc _ = (n * ψ (A n)) * (A n ^ ((p + 1) / 2) * A n ^ (1 - (p + 1) / 2)) *
        (v ^ ((p - 1) / 2) / ((p - 1) / 2)) := by ring
    _ = _ := by rw [h1.2, h6]; field_simp

/-! ## Sums over the shells -/

theorem sum_pow_le' (h0 : 0 < s) (h1 : s ≤ 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (s - 1) ≤ (K : ℝ) ^ s / s := by
  induction K with
  | zero => simp [Real.zero_rpow h0.ne']
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h2 : (1 + -(1 / ((K : ℝ) + 1))) ^ s ≤ 1 + s * -(1 / ((K : ℝ) + 1)) :=
      rpow_one_add_le_one_add_mul_self
        (neg_le_neg ((div_le_one hK).2 (by linarith [Nat.cast_nonneg (α := ℝ) K]))) h0.le h1
    have h3 : 1 + -(1 / ((K : ℝ) + 1)) = K / (K + 1) := by field_simp; ring
    rw [h3, Real.div_rpow (Nat.cast_nonneg K) hK.le, div_le_iff₀ (Real.rpow_pos_of_pos hK _)] at h2
    have h4 : ((K : ℝ) + 1) ^ (s - 1) = (K + 1) ^ s / (K + 1) := Real.rpow_sub_one hK.ne' s
    rw [h4]
    refine (add_le_add_left (ih.trans (div_le_div_of_nonneg_right h2 h0.le)) _).trans (le_of_eq ?_)
    field_simp
    ring

/-- **The shells.** If `φ ≤ B u ^ (-q)` up to `V`, with `q < 3 / 2`. -/
theorem sum_shells (ha : 1 ≤ a) (hV : a ≤ V) (h0 : 0 ≤ q) (hq : q < 3 / 2) (hB : 0 ≤ B)
    (hφ : ∀ u ∈ Icc a V, 0 ≤ φ u ∧ φ u ≤ B * u ^ (-q)) :
    ∑ k ∈ Finset.range (shells a V), φ (a + k * Real.log 2) ^ (2 / 3 : ℝ) ≤
      2 / (1 - 2 / 3 * q) * B ^ (2 / 3 : ℝ) * V ^ (1 - 2 / 3 * q) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - 2 / 3 * q := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hV0 : 0 < V := by linarith
  have hl : 0 < Real.log 2 := by linarith [log_two_ge]
  rw [← hs]
  have key : ∀ k ∈ Finset.range (shells a V), φ (a + k * Real.log 2) ^ (2 / 3 : ℝ) ≤
      B ^ (2 / 3 : ℝ) * 2 ^ (1 - s) * ((k : ℝ) + 1) ^ (s - 1) := by
    intro k hk
    have h2 := shell_start hV (Finset.mem_range.1 hk)
    have h3 : a ≤ a + k * Real.log 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hl.le)
    obtain ⟨w, hw⟩ : ∃ w, w = a + k * Real.log 2 := ⟨_, rfl⟩
    rw [← hw] at h2 h3 ⊢
    have hw0 : 0 < w := by linarith
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h4 : ((k : ℝ) + 1) / 2 ≤ w := by
      have := mul_le_mul_of_nonneg_left log_two_ge (Nat.cast_nonneg (α := ℝ) k)
      linarith
    obtain ⟨h5, h6⟩ := hφ w ⟨h3, h2⟩
    calc φ w ^ (2 / 3 : ℝ) ≤ (B * w ^ (-q)) ^ (2 / 3 : ℝ) := by gcongr
      _ = B ^ (2 / 3 : ℝ) * w ^ (s - 1) := by
        rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hw0.le, hs]; ring_nf
      _ ≤ B ^ (2 / 3 : ℝ) * (((k : ℝ) + 1) / 2) ^ (s - 1) := by
        gcongr ?_ * ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)
      _ = _ := by
        rw [Real.div_rpow hk0.le two_pos.le, show 1 - s = -(s - 1) by ring,
          Real.rpow_neg two_pos.le]
        ring
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.range (shells a V), ((k : ℝ) + 1) ^ (s - 1) ≤ (2 * V) ^ s / s :=
    (sum_pow_le' hs0 hs1 _).trans (by gcongr; exact shells_le ha hV)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  have h3 : (2 : ℝ) ^ (1 - s) * 2 ^ s = 2 := by rw [← Real.rpow_add two_pos]; simp
  rw [Real.mul_rpow two_pos.le hV0.le]
  calc _ = B ^ (2 / 3 : ℝ) * (2 ^ (1 - s) * 2 ^ s) * V ^ s / s := by ring
    _ = _ := by rw [h3]; ring

/-- **Inside.** -/
theorem Power.inside (h : Power ψ p a) (hA : IsLevel ψ a A) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (shells a (A n * x)),
      (n * ψ (a + k * Real.log 2)) ^ (2 / 3 : ℝ) ≤
        2 / (1 / 2 - p / 3) * x ^ (1 / 2 - p / 3) * A n := by
  filter_upwards [hA, h.level_ge hA hx a] with n h1 h2
  have h0 : 0 < A n := h.a_pos.trans_le h1.1
  have h3 : A n * x ≤ A n := mul_le_of_le_one_right h0.le hx1
  have hp := h.lt
  have hp1 := h.one_lt
  have h4 := sum_shells (φ := fun u => n * ψ u) (q := p / 2 + 3 / 4) (B := A n ^ (p / 2 + 3 / 4))
    h.one_le h2 (by linarith) (by linarith) (by positivity) fun u hu => by
      have hu0 : 0 < u := h.a_pos.trans_le hu.1
      refine ⟨mul_nonneg (Nat.cast_nonneg n) (h.pos u hu.1).le, ?_⟩
      have h5 : u ^ (p / 2 + 3 / 4) * ψ u ≤ A n ^ (p / 2 + 3 / 4) * ψ (A n) :=
        h.mono hu.1 h1.1 (hu.2.trans h3)
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)
      rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
      calc _ = (n : ℝ) * (u ^ (p / 2 + 3 / 4) * ψ u) := by ring
        _ ≤ _ := h6
        _ = _ := by linear_combination A n ^ (p / 2 + 3 / 4) * h1.2
  have h7 : 1 - 2 / 3 * (p / 2 + 3 / 4) = 1 / 2 - p / 3 := by ring
  rw [h7] at h4
  refine h4.trans ?_
  have h8 : (A n ^ (p / 2 + 3 / 4)) ^ (2 / 3 : ℝ) * A n ^ (1 / 2 - p / 3) = A n := by
    rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]; ring_nf; simp
  rw [Real.mul_rpow h0.le hx.le]
  calc _ = 2 / (1 / 2 - p / 3) * ((A n ^ (p / 2 + 3 / 4)) ^ (2 / 3 : ℝ) * A n ^ (1 / 2 - p / 3)) *
        x ^ (1 / 2 - p / 3) := by ring
    _ = 2 / (1 / 2 - p / 3) * x ^ (1 / 2 - p / 3) * A n := by rw [h8]; ring
    _ ≤ _ := le_rfl

end TameBins.Profile.Tails
