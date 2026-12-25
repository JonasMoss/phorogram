module

public import FreeCuts.SymmetricAux

/-!
# Ties for every sample size

Let `|f - 1| ≤ 1/(20 n²)` and let `f` have mass exactly `j/n` on `[0, j/n]`. If `j` observations are
near 0 and the others near 1, then the single bin and the two bins with the edge `j/n` are both
optimal, and no optimal histogram has three bins.
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot} {κ : ℝ}

/-- Difference of the distribution functions of `f` and the uniform law. -/
def drift (f : ℝ → ℝ) (t : ℝ) : ℝ := (∫ x in (0 : ℝ)..t, f x) - t

theorem drift_sub (hf : IsDensity f) (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ κ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : |drift f b - drift f a| ≤ κ * (b - a) := by
  have := mass_close hf h ha hab hb
  rwa [← intervalIntegral.integral_interval_sub_left (a := 0)
    hf.integrable.intervalIntegrable hf.integrable.intervalIntegrable, sub_sub_sub_comm] at this

theorem drift_lip (hf : IsDensity f) (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ κ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |drift f b - drift f a| ≤ κ * |b - a| := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.2 hab)]; exact drift_sub hf h ha.1 hab hb.2
  · rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.2 hab)]
    exact drift_sub hf h hb.1 hab ha.2

/-- If the drift at each knot is at most `κ` times its deviation, the excess is nearly
`∫ (H-1)²`. -/
theorem excess_ge_knots {M : ℝ} (hn : 0 < n) (hf : IsDensity f)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ κ) (k0 : 0 ≤ κ) (k1 : 8 * n * κ ≤ 1) (hM : M ≤ 2 * κ)
    (s : List Knot) (p : Knot) (hs : Ordered (p :: s))
    (hk : ∀ z ∈ p :: s, z.1 ∈ Icc (0 : ℝ) 1 ∧ |dev n z| ≤ M ∧ |drift f z.1| ≤ κ * |dev n z|) :
    (1 - 2 * κ) * energy n (p :: s) - 16 * n * κ * M ^ 2 * bins (p :: s) ≤
      excess f n (p :: s) := by
  induction s generalizing p with
  | nil => simp [energy, excess, bins]
  | cons q s ih =>
    rw [Ordered, List.isChain_cons_cons] at hs
    have i := ih q hs.2 fun z hz => hk z (by simp [List.mem_cons.1 hz])
    obtain ⟨p1, p2, p3⟩ := hk p (by simp)
    obtain ⟨q1, q2, q3⟩ := hk q (by simp)
    have n0 : (0 : ℝ) < n := by positivity
    have hh : 0 < q.1 - p.1 := sub_pos.2 hs.1.1
    have M0 : 0 ≤ M := (abs_nonneg _).trans p2
    have hG := drift_sub hf h p1.1 hs.1.1.le q1.2
    have eG : (∫ x in p.1..q.1, f x) - (q.1 - p.1) = drift f q.1 - drift f p.1 := by
      rw [← intervalIntegral.integral_interval_sub_left (a := 0)
        hf.integrable.intervalIntegrable hf.integrable.intervalIntegrable, drift, drift]; ring
    have eD : dev n q - dev n p = ((q.2 : ℝ) - p.2) / n - (q.1 - p.1) := by
      unfold dev; ring
    have key : (1 - 2 * κ) * ((dev n q - dev n p) ^ 2 / (q.1 - p.1)) -
        16 * n * κ * M ^ 2 * (if p.2 < q.2 then 1 else 0 : ℕ) ≤ binExcess f n p q := by
      unfold binExcess
      rw [eG]
      have hG' : |drift f q.1 - drift f p.1| ≤ 2 * κ * M := by
        have a1 := mul_le_mul_of_nonneg_left p2 k0
        have a2 := mul_le_mul_of_nonneg_left q2 k0
        have := abs_sub (drift f q.1) (drift f p.1)
        linarith
      have hD : |dev n q - dev n p| ≤ 2 * M := by
        have := abs_sub (dev n q) (dev n p); linarith
      split_ifs with hc
      · have c1 : (1 : ℝ) ≤ (q.2 : ℝ) - p.2 := by
          have : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast hc
          linarith
        have hl : 1 ≤ 2 * n * (q.1 - p.1) := by
          have e1 : (n : ℝ) * (q.1 - p.1) = ((q.2 : ℝ) - p.2) - n * (dev n q - dev n p) := by
            rw [eD]; field_simp; ring
          have e2 : (n : ℝ) * (dev n q - dev n p) ≤ n * (4 * κ) :=
            mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hD).2]) n0.le
          nlinarith
        generalize drift f q.1 - drift f p.1 = G at *
        generalize dev n q - dev n p = d at *
        generalize q.1 - p.1 = k at *
        have b1 : d * G ≤ 4 * κ * M ^ 2 := by
          calc d * G ≤ |d * G| := le_abs_self _
            _ = |d| * |G| := abs_mul _ _
            _ ≤ (2 * M) * (2 * κ * M) := by gcongr
            _ = _ := by ring
        rw [le_div_iff₀ hh]
        have e : ((1 - 2 * κ) * (d ^ 2 / k) - 16 * n * κ * M ^ 2 * ((1 : ℕ) : ℝ)) * k =
            (1 - 2 * κ) * d ^ 2 - 8 * κ * M ^ 2 * (2 * n * k) := by
          push_cast; field_simp; ring
        rw [e]
        have b2 : 8 * κ * M ^ 2 * 1 ≤ 8 * κ * M ^ 2 * (2 * n * k) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
        nlinarith [mul_nonneg k0 (sq_nonneg d)]
      · have hc' : q.2 = p.2 := le_antisymm (not_lt.1 hc) hs.1.2
        rw [hc', sub_self, zero_div, zero_sub] at eD
        rw [eD]
        generalize drift f q.1 - drift f p.1 = G at *
        generalize q.1 - p.1 = k at *
        rw [le_div_iff₀ hh]
        have e : ((1 - 2 * κ) * ((-k) ^ 2 / k) - 16 * n * κ * M ^ 2 * ((0 : ℕ) : ℝ)) * k =
            (1 - 2 * κ) * k ^ 2 := by
          push_cast; field_simp; ring
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 hG).1 hh.le]
    rw [energy, excess, bins, Nat.cast_add]
    linarith

section tie
variable {j : ℕ} (hj : 0 < j) (hjn : j < n) (hf : IsDensity f)
  (hκ : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ 1 / (20 * n ^ 2))
  (hF : ∫ x in (0 : ℝ)..(j : ℝ) / n, f x = (j : ℝ) / n)
  (hc : ∀ t, 1 / (2 * n : ℝ) ≤ t → t ≤ 1 - 1 / (2 * n) → below X t = j ∧ upto X t = j)
include hj hjn hf hκ hF hc

/-- The excess is never negative, and it is zero only if all knots are on the diagonal. -/
theorem excess_tie (h : IsPartition X s) :
    0 ≤ excess f n s ∧
      (excess f n s ≤ 0 → ∀ z ∈ s, dev n z = 0 ∧ z.2 ∈ ({0, j, n} : Finset ℕ)) := by
  have hn : 0 < n := by omega
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  set κ : ℝ := 1 / (20 * n ^ 2) with eκ
  have k0 : 0 < κ := by positivity
  have k1 : 20 * n ^ 2 * κ = 1 := by rw [eκ]; field_simp
  have k2 : 40 * (n * κ) ≤ 1 := by nlinarith [mul_pos n0 k0]
  have k3 : 80 * κ ≤ 1 := by nlinarith
  obtain ⟨t, rfl, ho, hl⟩ := h.shape
  have d0 : dev n (0, 0) = 0 := by simp [dev]
  have eq1 := excess_ge (n := n) hf hκ t _ ho le_rfl (by rw [hl])
  have eq2 := dev_sq_le (n := n) t _ ho
  have eq3 := energy_nonneg (n := n) t _ ho
  rw [hl] at eq1 eq2
  simp only [d0, sub_zero, mul_one] at eq1 eq2
  have eq4 : ∀ E, energy n ((0, 0) :: t) = E → E ≤ 0 →
      ∀ z ∈ ((0, 0) :: t : List Knot), dev n z = 0 := fun E hE h0 z hz =>
    pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm ((eq2 z hz).trans (hE ▸ h0)) (sq_nonneg _))
  set E := energy n ((0, 0) :: t) with eE
  -- a knot near the diagonal has the count `0`, `j` or `n`
  have cnt3 : ∀ z ∈ ((0, 0) :: t : List Knot), |dev n z| ≤ 2 * κ →
      z.2 ∈ ({0, j, n} : Finset ℕ) := by
    intro z hz hd
    have hc1 := h.count z hz
    have hz1 := h.knot_bounds hz
    have hzn : z.2 ≤ n := hc1.2.trans (upto_le X _)
    have a1 : n * dev n z = z.2 - n * z.1 := by unfold dev; field_simp
    have a2 := abs_le.1 hd
    have a3 : n * dev n z ≤ n * (2 * κ) := mul_le_mul_of_nonneg_left a2.2 n0.le
    have a4 : n * -(2 * κ) ≤ n * dev n z := mul_le_mul_of_nonneg_left a2.1 n0.le
    have a5 : n * (1 / (2 * n : ℝ)) = 1 / 2 := by field_simp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases lt_or_ge z.1 (1 / (2 * n : ℝ)) with h1 | h1
    · left
      have := mul_lt_mul_of_pos_left h1 n0
      have : (z.2 : ℝ) < 1 := by linarith
      exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
    rcases le_or_gt z.1 (1 - 1 / (2 * n : ℝ)) with h2 | h2
    · have := hc z.1 h1 h2; omega
    · right; right
      have := mul_lt_mul_of_pos_left h2 n0
      have : (n : ℝ) < z.2 + 1 := by linarith
      have : n < z.2 + 1 := by exact_mod_cast this
      omega
  rcases lt_or_ge (4 * κ ^ 2) E with hE | hE
  · exact ⟨by linarith, fun h0 => by linarith⟩
  have eq5 : ∀ z ∈ ((0, 0) :: t : List Knot), |dev n z| ≤ √E := fun z hz =>
    Real.abs_le_sqrt (eq2 z hz)
  have hM : √E ≤ 2 * κ := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have eq6 := excess_ge_knots hn hf hκ k0.le (by linarith) hM t _ ho (by
    intro z hz
    refine ⟨h.knot_bounds hz, eq5 z hz, ?_⟩
    have h3 := cnt3 z hz ((eq5 z hz).trans hM)
    have h4 : drift f ((z.2 : ℝ) / n) = 0 ∧ (z.2 : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h3 | h3 | h3 <;> rw [h3]
      · simp [drift]
      · refine ⟨by rw [drift, hF, sub_self], by positivity, ?_⟩
        rw [div_le_one n0]; exact_mod_cast hjn.le
      · rw [div_self n0.ne']; simp [drift, hf.total]
    have := drift_lip hf hκ h4.2 (h.knot_bounds hz)
    rwa [h4.1, sub_zero, abs_sub_comm] at this)
  rw [← eE, Real.sq_sqrt eq3] at eq6
  have hb : (bins ((0, 0) :: t) : ℝ) ≤ n := by exact_mod_cast h.bins_le
  have eq7 : 16 * n * κ * E * bins ((0, 0) :: t) ≤ 16 * n * κ * E * n :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have eq8 : 16 * n * κ * E * n = 16 / 20 * E := by
    linear_combination (16 / 20 * E) * k1
  have eq9 : E / 10 ≤ excess f n ((0, 0) :: t) := by nlinarith
  refine ⟨by linarith, fun h0 z hz => ?_⟩
  have := eq4 E eE.symm (by linarith) z hz
  exact ⟨this, cnt3 z hz (by rw [this]; simp; positivity)⟩

theorem tie_counts (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) : mMin f X = 1 ∧ mMax f X = 2 := by
  have hn : 0 < n := by omega
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have T := fun s (h : IsPartition X s) => excess_tie hj hjn hf hκ hF hc h
  have p1 := isPartition_single hX
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have j2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have b1 : (0 : ℝ) < (j : ℝ) / n := by positivity
  have b2 : (j : ℝ) / n < 1 := by rw [div_lt_one n0]; linarith
  have hcj := hc ((j : ℝ) / n)
    (by rw [div_le_div_iff₀ (by positivity) n0]; nlinarith)
    (by rw [le_sub_iff_add_le, div_add_div _ _ n0.ne' (by positivity), div_le_one (by positivity)]
        nlinarith)
  have p2 : IsPartition X ([] ++ (0, 0) :: ((j : ℝ) / n, j) :: (1, n) :: []) :=
    IsPartition.insert (u := []) (v := []) p1 b1 b2 ⟨hcj.1.le, hcj.2.ge⟩
  have o1 : IsOptimal f X [(0, 0), (1, n)] := by
    refine ⟨p1, fun s hs => ?_⟩
    rw [p1.loss_eq hn hf, hs.loss_eq hn hf, excess_single hn]
    linarith [(T s hs).1]
  have o2 : IsOptimal f X ([] ++ (0, 0) :: ((j : ℝ) / n, j) :: (1, n) :: []) := by
    refine o1.of_le p2 ?_
    rw [p1.loss_eq hn hf, p2.loss_eq hn hf, excess_single hn]
    have : (n : ℝ) ≠ 0 := n0.ne'
    simp [excess, binExcess, dev, this]
  have up : ∀ s, IsOptimal f X s → 1 ≤ bins s ∧ bins s ≤ 2 := by
    intro s hs
    have e := hs.2 _ p1
    rw [p1.loss_eq hn hf, hs.1.loss_eq hn hf, excess_single hn] at e
    have h3 := (T s hs.1).2 (by linarith)
    obtain ⟨t, rfl, ho, hl⟩ := hs.1.shape
    have h4 := bins_succ _ _ ho
    have h5 : counts ((0, 0) :: t) ⊆ {0, j, n} := fun i hi => by
      obtain ⟨z, hz, rfl⟩ := mem_counts.1 hi
      exact (h3 z hz).2
    have h6 := (Finset.card_le_card h5).trans Finset.card_le_three
    have h7 : ({0, n} : Finset ℕ) ⊆ counts ((0, 0) :: t) := by
      refine Finset.insert_subset (mem_counts.2 ⟨(0, 0), by simp, rfl⟩)
        (Finset.singleton_subset_iff.2 (mem_counts.2 ⟨(1, n), ?_, rfl⟩))
      rw [← hl]; exact List.getLast_mem _
    have h8 := Finset.card_le_card h7
    rw [Finset.card_pair hn.ne] at h8
    omega
  constructor
  · obtain ⟨s, hs, hb⟩ := o1.exists_mMin
    have := o1.mMin_le
    have h1 : bins [((0 : ℝ), 0), (1, n)] = 1 := by simp [bins, hn]
    have := (up s hs).1; omega
  · obtain ⟨s, hs, hb⟩ := o1.exists_mMax
    have := o2.le_mMax
    have h1 : bins ([] ++ ((0 : ℝ), 0) :: ((j : ℝ) / n, j) :: (1, n) :: []) = 2 := by
      simp [bins, hj, hjn]
    have := (up s hs).2; omega

end tie

/-- The sample: `j` observations near 0, the others near 1. -/
def twoClumps (n j : ℕ) (i : Fin n) : Set ℝ :=
  if i.1 < j then Ioo 0 (1 / (2 * n)) else Ioo (1 - 1 / (2 * n)) 1

theorem clumps_count {j : ℕ} (hjn : j < n) (hX : ∀ i, X i ∈ twoClumps n j i) (t : ℝ)
    (h1 : 1 / (2 * n : ℝ) ≤ t) (h2 : t ≤ 1 - 1 / (2 * n)) : below X t = j ∧ upto X t = j := by
  have h3 : ∀ i, (X i < t ↔ i.1 < j) ∧ (X i ≤ t ↔ i.1 < j) := by
    intro i
    have := hX i
    unfold twoClumps at this
    split_ifs at this with h
    · have h4 := this.2.trans_le h1
      exact ⟨iff_of_true h4 h, iff_of_true h4.le h⟩
    · have h4 := h2.trans_lt this.1
      exact ⟨iff_of_false h4.not_gt h, iff_of_false h4.not_ge h⟩
  have h5 : (Finset.univ.filter fun i : Fin n => i.1 < j).card = j := by
    rw [Fin.card_filter_val_lt]; omega
  constructor
  · unfold below; simp only [h3]; exact h5
  · unfold upto; simp only [h3]; exact h5

theorem clumps_pos (hf : IsDensity f) (hn : 0 < n)
    (hκ : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ 1 / (20 * n ^ 2)) (j : ℕ) :
    0 < sampleLaw f n {X | ∀ i, X i ∈ twoClumps n j i} := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have k1 : 1 / (20 * n ^ 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  have w0 : 0 < 1 / (2 * n : ℝ) := by positivity
  have w1 : 1 / (2 * n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have pos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ∫ x in a..b, f x := by
    intro a b h1 h2 h3
    have := (abs_le.1 (mass_close hf hκ h1 h2.le h3)).1
    nlinarith [mul_pos (sub_pos.2 k1) (sub_pos.2 h2)]
  rw [law_box hf]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  unfold twoClumps
  split_ifs
  · rw [law_Ioo hf w0.le]; exact (ENNReal.ofReal_pos.2 (pos _ _ le_rfl w0 w1)).ne'
  · rw [law_Ioo hf (by linarith)]
    exact (ENNReal.ofReal_pos.2 (pos _ _ (by linarith) (by linarith) le_rfl)).ne'

/-- **Ties for every sample size.** Let `f` be a density with `|f - 1| ≤ 1/(20 n²)` and with mass
exactly `j/n` on `[0, j/n]`. With positive probability the best histogram of `n` observations may
have one bin or two. -/
theorem tie_pos {j : ℕ} (hj : 0 < j) (hjn : j < n) (hf : IsDensity f)
    (hκ : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ 1 / (20 * n ^ 2))
    (hF : ∫ x in (0 : ℝ)..(j : ℝ) / n, f x = (j : ℝ) / n) :
    0 < sampleLaw f n {X | mMin f X = 1 ∧ mMax f X = 2} := by
  have hn : 0 < n := by omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w1 : 1 / (2 * n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have w0 : 0 < 1 / (2 * n : ℝ) := by positivity
  refine (clumps_pos hf hn hκ j).trans_le (measure_mono fun X hX => ?_)
  refine tie_counts hj hjn hf hκ hF (clumps_count hjn hX) fun i => ?_
  have := hX i
  unfold twoClumps at this
  split_ifs at this
  · exact ⟨this.1.le, by linarith [this.2]⟩
  · exact ⟨by linarith [this.1], this.2.le⟩

end FreeCuts
