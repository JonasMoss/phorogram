module

public import StringLine.Basic

/-! # Two strings in the same tube

Two taut paths between the same walls agree between any two points where they meet (`agree`). They
meet in every interval in which both have a lower vertex (`meet`), and a path has one in every
interval in which it is not convex (`exists_down`). Where they agree they have the same bins
(`same_bin`). So the string on a long interval is locally determined by the tube. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {m m' : ℕ} {ε l u l' u' x y z p q r : ℝ} {L U S L' U' S' : ℝ → ℝ} {t w t' w' : ℕ → ℝ}

namespace LTaut

theorem lipschitz (h : LTaut L U S ε l u m t w) : ∃ K : ℝ, ∀ y ∈ Icc l u, ∀ z ∈ Icc l u, y ≤ z →
    |S z - S y| ≤ K * (z-y) := by
  refine ⟨∑ i ∈ Finset.range m, |w i|, fun y hy z hz hyz => ?_⟩
  have hb (i) (hi : i < m) : |w i| ≤ ∑ i ∈ Finset.range m, |w i| :=
    Finset.single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)
  have h1 := h.chord (c := -∑ i ∈ Finset.range m, |w i|) (j := 0) (k := m) le_rfl
    (fun i _ hi => by linarith [hb i hi, neg_abs_le (w i)]) (h.zero ▸ hy.1) hyz (h.one ▸ hz.2)
  have h2 := h.neg.chord (c := -∑ i ∈ Finset.range m, |w i|) (j := 0) (k := m) le_rfl
    (fun i _ hi => by linarith [hb i hi, le_abs_self (w i)]) (h.zero ▸ hy.1) hyz (h.one ▸ hz.2)
  rw [abs_le]
  constructor <;> linarith

theorem cont (h : LTaut L U S ε l u m t w) : ContinuousOn S (Icc l u) := by
  obtain ⟨K, hK⟩ := h.lipschitz
  have h1 : LipschitzOnWith (Real.toNNReal K) S (Icc l u) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have h2 : K ≤ (Real.toNNReal K : ℝ) := Real.le_coe_toNNReal K
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total a b with hab | hab
    · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (hK a ha b hb hab).trans (by gcongr)
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (hK b hb a ha hab).trans (by gcongr)
  exact h1.continuousOn

/-- The two slopes of S at an inner point. -/
theorem sides (h : LTaut L U S ε l u m t w) (hx : x ∈ Ioo l u) : ∃ δ > 0, ∃ a b : ℝ,
    (∀ s ∈ Icc 0 δ, S (x+s) = S x + b*s) ∧ (∀ s ∈ Icc 0 δ, S (x-s) = S x - a*s) ∧
    (a = b ∨ (a < b ∧ S x = U x + ε) ∨ (b < a ∧ S x = L x - ε)) := by
  obtain ⟨i, hi, hxi⟩ := h.exists_bin (Ioo_subset_Icc_self hx)
  have key (i : ℕ) (hi : i+1 < m) (hxi : x = t (i+1)) : ∃ δ > 0, ∃ a b : ℝ,
      (∀ s ∈ Icc 0 δ, S (x+s) = S x + b*s) ∧ (∀ s ∈ Icc 0 δ, S (x-s) = S x - a*s) ∧
      (a = b ∨ (a < b ∧ S x = U x + ε) ∨ (b < a ∧ S x = L x - ε)) := by
    have h1 := h.lt i (by omega)
    have h2 := h.lt (i+1) hi
    refine ⟨min (t (i+1) - t i) (t (i+1+1) - t (i+1)), lt_min (by linarith) (by linarith),
      w i, w (i+1), fun s hs => ?_, fun s hs => ?_, .inr (by rw [hxi]; exact h.turn i hi)⟩
    · have h3 := hs.2.trans (min_le_right _ _)
      have := h.lin_sub hi (x := x) (y := x+s) (by rw [hxi]; exact ⟨le_rfl, h2.le⟩)
        (by rw [hxi]; constructor <;> linarith [hs.1])
      linarith
    · have h3 := hs.2.trans (min_le_left _ _)
      have := h.lin_sub (i := i) (by omega) (x := x-s) (y := x)
        (by rw [hxi]; constructor <;> linarith [hs.1]) (by rw [hxi]; exact ⟨h1.le, le_rfl⟩)
      linarith
  rcases hxi.1.eq_or_lt with h1 | h1
  · rcases i with _ | i
    · rw [h.zero] at h1; exact (hx.1.ne h1).elim
    · exact key i hi h1.symm
  rcases hxi.2.eq_or_lt with h2 | h2
  · rcases (show i+1 ≤ m from hi).eq_or_lt with h3 | h3
    · rw [h3, h.one] at h2; exact (hx.2.ne h2).elim
    · exact key i h3 h2
  refine ⟨min (x - t i) (t (i+1) - x), lt_min (by linarith) (by linarith), w i, w i,
    fun s hs => ?_, fun s hs => ?_, .inl rfl⟩
  · have h3 := hs.2.trans (min_le_right _ _)
    have := h.lin_sub hi (x := x) (y := x+s) hxi (by constructor <;> linarith [hs.1])
    linarith
  · have h3 := hs.2.trans (min_le_left _ _)
    have := h.lin_sub hi (x := x-s) (y := x) (by constructor <;> linarith [hs.1]) hxi
    linarith

/-- One half of `agree`. -/
theorem agree_le (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hp : l ≤ p) (hp' : l' ≤ p) (hq : q ≤ u) (hq' : q ≤ u') (hL : ∀ x ∈ Ioo p q, L x = L' x)
    (hU : ∀ x ∈ Ioo p q, U x = U' x) (h1 : S p = S' p) (h2 : S q = S' q) :
    ∀ x ∈ Icc p q, S x ≤ S' x := by
  intro x0 hx0
  by_contra! hlt
  have hc : ContinuousOn (fun x => S x - S' x) (Icc p q) :=
    (h.cont.mono (Icc_subset_Icc hp hq)).sub (h'.cont.mono (Icc_subset_Icc hp' hq'))
  obtain ⟨x1, hx1, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x0, hx0⟩ hc
  -- the last maximum
  have hK : IsCompact (Icc p q ∩ (fun x => S x - S' x) ⁻¹' {S x1 - S' x1}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, ⟨hx, hxM⟩, hlast⟩ := hK.exists_isGreatest ⟨x1, hx1, rfl⟩
  simp only [mem_preimage, mem_singleton_iff] at hxM
  have hM (y) (hy : y ∈ Icc p q) : S y - S' y ≤ S x - S' x := by rw [hxM]; exact hmax hy
  have hpos : 0 < S x - S' x := by linarith [hM x0 hx0]
  have hxp : p < x := hx.1.lt_of_ne fun h3 => by rw [← h3, h1, sub_self] at hpos; exact lt_irrefl _ hpos
  have hxq : x < q := hx.2.lt_of_ne fun h3 => by rw [h3, h2, sub_self] at hpos; exact lt_irrefl _ hpos
  obtain ⟨δ, hδ, a, b, e1, e2, e3⟩ := h.sides ⟨hp.trans_lt hxp, hxq.trans_le hq⟩
  obtain ⟨δ', hδ', a', b', e1', e2', e3'⟩ := h'.sides ⟨hp'.trans_lt hxp, hxq.trans_le hq'⟩
  let s := min (min δ δ') (min (x-p) (q-x))
  have hs : 0 < s := lt_min (lt_min hδ hδ') (lt_min (by linarith) (by linarith))
  have s1 : s ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : s ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : s ≤ x-p := (min_le_right _ _).trans (min_le_left _ _)
  have s4 : s ≤ q-x := (min_le_right _ _).trans (min_le_right _ _)
  have hb : b < b' := by
    have h3 : S (x+s) - S' (x+s) < S x - S' x := by
      refine (hM _ ⟨by linarith, by linarith⟩).lt_of_ne fun h4 => ?_
      have := hlast (a := x+s) ⟨⟨by linarith, by linarith⟩, h4.trans hxM⟩
      linarith
    rw [e1 s ⟨hs.le, s1⟩, e1' s ⟨hs.le, s2⟩] at h3
    by_contra! h4
    nlinarith
  have ha : a' ≤ a := by
    have h3 := hM (x-s) ⟨by linarith, by linarith⟩
    rw [e2 s ⟨hs.le, s1⟩, e2' s ⟨hs.le, s2⟩] at h3
    by_contra! h4
    nlinarith
  have hxl : x ∈ Icc l u := ⟨hp.trans hx.1, hx.2.trans hq⟩
  have hxl' : x ∈ Icc l' u' := ⟨hp'.trans hx.1, hx.2.trans hq'⟩
  have w1 := h.high x hxl
  have w2 := h'.low x hxl'
  rw [hU x ⟨hxp, hxq⟩] at w1
  have hL := hL x ⟨hxp, hxq⟩
  rcases lt_or_ge b a with h4 | h4
  · rcases e3 with h5 | h5 | h5
    · linarith
    · linarith [h5.1]
    · linarith [h5.2]
  · rcases e3' with h5 | h5 | h5
    · linarith
    · linarith [h5.2]
    · linarith [h5.1]

/-- **Two strings in the same tube agree between two points where they meet.** -/
theorem agree (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hp : l ≤ p) (hp' : l' ≤ p) (hq : q ≤ u) (hq' : q ≤ u') (hL : ∀ x ∈ Ioo p q, L x = L' x)
    (hU : ∀ x ∈ Ioo p q, U x = U' x) (h1 : S p = S' p) (h2 : S q = S' q) :
    ∀ x ∈ Icc p q, S x = S' x := fun x hx =>
  le_antisymm (h.agree_le h' hp hp' hq hq' hL hU h1 h2 x hx)
    (h'.agree_le h hp' hp hq' hq (fun x hx => (hL x hx).symm) (fun x hx => (hU x hx).symm)
      h1.symm h2.symm x hx)

/-- A path that is not convex on [p,q] turns down in (p,q). -/
theorem exists_down (h : LTaut L U S ε l u m t w) (hp : l ≤ p) (hpr : p < r) (hrq : r < q)
    (hq : q ≤ u) (hS : (S q - S r) * (r-p) < (S r - S p) * (q-r)) :
    ∃ i, 0 < i ∧ i < m ∧ t i ∈ Ioo p q ∧ w i < w (i-1) ∧ S (t i) = L (t i) - ε := by
  obtain ⟨j, hj, hr⟩ := h.exists_bin ⟨hp.trans hpr.le, hrq.le.trans hq⟩
  obtain ⟨a, b, h1, h2, h3, h4, -, h6⟩ := h.component hj
  obtain ⟨a', b', h1', h2', h3', h4', h5', -⟩ := h.neg.component hj
  have hb : r ≤ t b := hr.2.trans (h.mono h2)
  have ha' : t a' ≤ r := (h.mono h1').trans hr.1
  by_cases h7 : q ≤ t b
  · by_cases h8 : t a' ≤ p
    · have c1 := h.chord h3 h4 ((h.mono h1).trans hr.1) hrq.le h7
      have c2 := h.neg.chord h3' h4' h8 hpr.le (hr.2.trans (h.mono h2'))
      exfalso
      have e1 : 0 < r-p := by linarith
      have e2 : 0 < q-r := by linarith
      nlinarith [mul_le_mul_of_nonneg_right c1 e1.le, mul_le_mul_of_nonneg_right c2 e2.le]
    · rcases h5' with h5' | ⟨h5', h9, h10⟩
      · rw [h5', h.zero] at h8; exact (h8 hp).elim
      · exact ⟨a', h5', by omega, ⟨not_le.mp h8, by linarith⟩, by linarith, by linarith⟩
  · rcases h6 with h6 | ⟨h6, h9, h10⟩
    · rw [h6, h.one] at h7; exact (h7 hq).elim
    · exact ⟨b, by omega, h6, ⟨by linarith, not_le.mp h7⟩, h9, h10⟩

/-- A path that is not concave on [p,q] turns up in (p,q). -/
theorem exists_up (h : LTaut L U S ε l u m t w) (hp : l ≤ p) (hpr : p < r) (hrq : r < q)
    (hq : q ≤ u) (hS : (S r - S p) * (q-r) < (S q - S r) * (r-p)) :
    ∃ i, 0 < i ∧ i < m ∧ t i ∈ Ioo p q ∧ w (i-1) < w i ∧ S (t i) = U (t i) + ε := by
  obtain ⟨i, h1, h2, h3, h4, h5⟩ := h.neg.exists_down hp hpr hrq hq (by nlinarith)
  exact ⟨i, h1, h2, h3, by linarith, by linarith⟩

/-- Two paths with S ≤ S' at one point and S' ≤ S at another point meet between them. -/
theorem cross (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hp : l ≤ p) (hp' : l' ≤ p) (hq : q ≤ u) (hq' : q ≤ u') (hy : y ∈ Icc p q) (hz : z ∈ Icc p q)
    (h1 : S y ≤ S' y) (h2 : S' z ≤ S z) : ∃ x ∈ Icc p q, S x = S' x := by
  have hc : ContinuousOn (fun x => S x - S' x) (Icc p q) :=
    (h.cont.mono (Icc_subset_Icc hp hq)).sub (h'.cont.mono (Icc_subset_Icc hp' hq'))
  obtain ⟨x, hx, h3⟩ := isPreconnected_Icc.intermediate_value hy hz hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨x, hx, sub_eq_zero.mp h3⟩

/-- **Two strings in the same tube meet where both turn down.** -/
theorem meet_down (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hp : l ≤ p) (hp' : l' ≤ p) (hq : q ≤ u) (hq' : q ≤ u') (hL : ∀ x ∈ Icc p q, L x = L' x)
    (hy : y ∈ Icc p q) (hz : z ∈ Icc p q) (h1 : S y = L y - ε) (h2 : S' z = L' z - ε) :
    ∃ x ∈ Icc p q, S x = S' x := by
  refine h.cross h' hp hp' hq hq' hy hz ?_ ?_
  · linarith [h'.low y ⟨hp'.trans hy.1, hy.2.trans hq'⟩, hL y hy]
  · linarith [h.low z ⟨hp.trans hz.1, hz.2.trans hq⟩, hL z hz]

theorem meet_up (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hp : l ≤ p) (hp' : l' ≤ p) (hq : q ≤ u) (hq' : q ≤ u') (hU : ∀ x ∈ Icc p q, U x = U' x)
    (hy : y ∈ Icc p q) (hz : z ∈ Icc p q) (h1 : S y = U y + ε) (h2 : S' z = U' z + ε) :
    ∃ x ∈ Icc p q, S x = S' x := by
  obtain ⟨x, hx, h3⟩ := h.neg.meet_down h'.neg hp hp' hq hq' (fun x hx => by rw [hU x hx]) hy hz
    (by linarith) (by linarith)
  exact ⟨x, hx, neg_injective h3⟩

/-! ### Where the paths agree they have the same bins -/

/-- Bins that overlap have the same slope. -/
theorem slope_eq (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hS : ∀ x ∈ Icc p q, S x = S' x) {i j : ℕ} (hi : i < m) (hj : j < m') {a b : ℝ} (hab : a < b)
    (hp : p ≤ a) (hq : b ≤ q) (h1 : t i ≤ a) (h2 : b ≤ t (i+1)) (h3 : t' j ≤ a)
    (h4 : b ≤ t' (j+1)) : w i = w' j := by
  have e1 := h.lin_sub hi (x := a) (y := b) ⟨h1, hab.le.trans h2⟩ ⟨h1.trans hab.le, h2⟩
  have e2 := h'.lin_sub hj (x := a) (y := b) ⟨h3, hab.le.trans h4⟩ ⟨h3.trans hab.le, h4⟩
  rw [hS a ⟨hp, hab.le.trans hq⟩, hS b ⟨hp.trans hab.le, hq⟩, e2] at e1
  exact (mul_right_cancel₀ (sub_pos.mpr hab).ne' e1).symm

theorem turn_ne (h : LTaut L U S ε l u m t w) {i : ℕ} (hi : i+1 < m) : w i ≠ w (i+1) := by
  rcases h.turn i hi with h1 | h1
  · exact h1.1.ne
  · exact h1.1.ne'

/-- An inner knot of S is an inner knot of S', with the same slopes on both sides. -/
theorem same_knot (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hp' : l' ≤ p) (hq' : q ≤ u') (hS : ∀ x ∈ Icc p q, S x = S' x) {i : ℕ} (hi : i+1 < m)
    (hz : t (i+1) ∈ Ioo p q) : ∃ j, j+1 < m' ∧ t' (j+1) = t (i+1) ∧ w' j = w i ∧
      w' (j+1) = w (i+1) := by
  set z := t (i+1) with hzdef
  have h1 := h.lt i (by omega)
  have h2 := h.lt (i+1) hi
  rw [← hzdef] at h1 h2
  have key (j) (hj : j+1 < m') (hjz : t' (j+1) = z) : w' j = w i ∧ w' (j+1) = w (i+1) := by
    have h3 := h'.lt j (by omega)
    have h4 := h'.lt (j+1) hj
    rw [hjz] at h3 h4
    constructor
    · have a1 : max p (max (t i) (t' j)) < z := max_lt hz.1 (max_lt h1 h3)
      exact (h.slope_eq h' hS (i := i) (j := j) (by omega) (by omega) a1 (le_max_left _ _) hz.2.le
        ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
        ((le_max_right _ _).trans (le_max_right _ _)) hjz.ge).symm
    · have a1 : z < min q (min (t (i+1+1)) (t' (j+1+1))) := lt_min hz.2 (lt_min h2 h4)
      exact (h.slope_eq h' hS (i := i+1) (j := j+1) hi hj a1 hz.1.le (min_le_left _ _) le_rfl
        ((min_le_right _ _).trans (min_le_left _ _)) hjz.le
        ((min_le_right _ _).trans (min_le_right _ _))).symm
  obtain ⟨k, hk, hzk⟩ := h'.exists_bin (x := z) ⟨hp'.trans hz.1.le, hz.2.le.trans hq'⟩
  rcases hzk.1.eq_or_lt with h5 | h5
  · rcases k with _ | k
    · rw [h'.zero] at h5; linarith [hz.1]
    · exact ⟨k, hk, h5, key k hk h5⟩
  rcases hzk.2.eq_or_lt with h6 | h6
  · rcases (show k+1 ≤ m' from hk).eq_or_lt with h7 | h7
    · rw [h7, h'.one] at h6; linarith [hz.2]
    · exact ⟨k, h7, h6.symm, key k h7 h6.symm⟩
  -- z is inside a bin of S'
  exfalso
  have a1 : max p (max (t i) (t' k)) < z := max_lt hz.1 (max_lt h1 h5)
  have a2 : z < min q (min (t (i+1+1)) (t' (k+1))) := lt_min hz.2 (lt_min h2 h6)
  have e1 := h.slope_eq h' hS (i := i) (j := k) (by omega) hk a1 (le_max_left _ _) hz.2.le
        ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
        ((le_max_right _ _).trans (le_max_right _ _)) h6.le
  have e2 := h.slope_eq h' hS (i := i+1) (j := k) hi hk a2 hz.1.le (min_le_left _ _) le_rfl
        ((min_le_right _ _).trans (min_le_left _ _)) h5.le
        ((min_le_right _ _).trans (min_le_right _ _))
  exact h.turn_ne hi (e1.trans e2.symm)

/-- **Where the paths agree they have the same bins.** The bin i has its right end in (p,q). Its left
end is in (p,q), or it is the common start p of both paths. -/
theorem same_bin (h : LTaut L U S ε l u m t w) (h' : LTaut L' U' S' ε l' u' m' t' w')
    (hp : l ≤ p) (hp' : l' ≤ p) (hq : q ≤ u) (hq' : q ≤ u') (hS : ∀ x ∈ Icc p q, S x = S' x)
    {i : ℕ} (hi : i+1 < m) (hl : p < t i ∨ i = 0 ∧ l = p ∧ l' = p) (hr : t (i+1) < q) :
    ∃ j, j+1 < m' ∧ t' j = t i ∧ t' (j+1) = t (i+1) ∧ w' j = w i ∧
      topL w' j = topL w i ∧ topR w' m' j = topR w m i := by
  have h0 := h.lt i (by omega)
  have hpi : p < t (i+1) := by
    rcases hl with h1 | ⟨h1, h2, -⟩
    · exact h1.trans h0
    · rwa [h1, h.zero, h2, ← h1] at h0
  obtain ⟨k, hk, e1, e2, e3⟩ := h.same_knot h' hp' hq' hS hi ⟨hpi, hr⟩
  have hkl := h'.lt k (by omega)
  -- the left end
  have hleft : t' k = t i ∧ topL w' k = topL w i := by
    rcases hl with h1 | ⟨h1, h2, h3⟩
    · obtain ⟨i, rfl⟩ : ∃ a, i = a+1 := ⟨i-1, by
        have : i ≠ 0 := fun h2 => by rw [h2, h.zero] at h1; linarith
        omega⟩
      obtain ⟨j, hj, f1, f2, f3⟩ := h.same_knot h' hp' hq' hS (i := i) (by omega) ⟨h1, h0.trans hr⟩
      have hjk : j+1 = k := by
        have a1 : j+1 < k+1 := by
          by_contra! h5
          have := h'.mono h5
          rw [e1, f1] at this; linarith
        by_contra! h5
        have a2 : j+1+1 < k+1 := by omega
        have a3 := h'.strict (i := j+1) (j := j+1+1) (by omega) (by omega)
        have a4 := h'.strict a2 (by omega)
        rw [f1] at a3; rw [e1] at a4
        obtain ⟨a, ha, g1, -, -⟩ := h'.same_knot h hp hq (fun x hx => (hS x hx).symm) (i := j+1)
          (by omega) ⟨h1.trans a3, a4.trans hr⟩
        rw [← g1] at a3 a4
        have a5 : i+1 < a+1 := by by_contra! h6; linarith [h.mono h6]
        have a6 : a+1 < i+1+1 := by by_contra! h6; linarith [h.mono h6]
        omega
      subst hjk
      exact ⟨f1, by simp [topL, f2, f3]⟩
    · subst h1
      have hk0 : k = 0 := by
        by_contra! h5
        obtain ⟨b, rfl⟩ : ∃ b, k = b+1 := ⟨k-1, by omega⟩
        have a3 := h'.strict (i := 0) (j := b+1) (by omega) (by omega)
        rw [h'.zero, h3] at a3
        rw [e1] at hkl
        obtain ⟨a, ha, g1, -, -⟩ := h'.same_knot h hp hq (fun x hx => (hS x hx).symm) (i := b)
          (by omega) ⟨a3, hkl.trans hr⟩
        rw [← g1] at hkl
        have a6 : a+1 < 0+1 := by by_contra! h6; linarith [h.mono h6]
        omega
      subst hk0
      exact ⟨by rw [h'.zero, h.zero, h2, h3], by simp [topL]⟩
  exact ⟨k, hk, hleft.1, e1, e2, hleft.2, by simp [topR, hk.ne, hi.ne, e2, e3]⟩

end LTaut
end OracleCount.StringLine
