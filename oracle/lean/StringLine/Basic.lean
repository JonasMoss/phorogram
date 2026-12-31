module

public import TautString.Hist

/-! # The taut string on an interval [l,u]: definitions

`IsStringOn X ε l u B v`: the path with bins B and slopes v is the taut string that starts at l with
value 0 and ends at u with value 1. On the line l and u are the least and the greatest observation,
on the half-line l = 0. The slope is `stepFn B v` and the histogram is `tautHist X B v`, as on [0,1].
Both are zero outside [l,u].

`LTaut` is the same with the bins in order and any two walls. It is closed under reflections. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {n m : ℕ} {X : Fin n → ℝ} {ε l u x y z c : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}
  {L U S : ℝ → ℝ} {t w : ℕ → ℝ}

/-- B is a partition of [l,u) into finitely many bins. -/
structure BinsOf (l u : ℝ) (B : Bins) : Prop where
  proper : ∀ e ∈ B, l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ u
  sep : ∀ e ∈ B, ∀ f ∈ B, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1
  covers : ∀ x ∈ Ico l u, ∃ e ∈ B, x ∈ Ico e.1 e.2

/-- The path that starts at l with value 0 and has slope `stepFn B v`. -/
def pathOn (l : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in l..x, stepFn B v t

/-- The path with bins B and slopes v is the taut string of radius ε on [l,u]: it runs from (l,0) to
(u,1) inside the tube around the empirical distribution function, turns up only at the upper wall
and turns down only at the lower wall. -/
structure IsStringOn (X : Fin n → ℝ) (ε l u : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) : Prop where
  part : BinsOf l u B
  last : pathOn l B v u = 1
  low : ∀ x ∈ Ioo l u, upCdf X x - ε ≤ pathOn l B v x
  high : ∀ x ∈ Ioo l u, pathOn l B v x ≤ loCdf X x + ε
  turn : ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 →
    (v e < v e' ∧ pathOn l B v e.2 = loCdf X e.2 + ε) ∨
    (v e' < v e ∧ pathOn l B v e.2 = upCdf X e.2 - ε)

/-- S is linear between the knots t 0 = l < … < t m = u, with slopes w. It is between L - ε and
U + ε and turns up only at the upper wall and down only at the lower wall. -/
structure LTaut (L U S : ℝ → ℝ) (ε l u : ℝ) (m : ℕ) (t w : ℕ → ℝ) : Prop where
  pos : 0 < m
  mono : Monotone t
  lt : ∀ i < m, t i < t (i+1)
  zero : t 0 = l
  one : t m = u
  lin : ∀ i < m, ∀ x ∈ Icc (t i) (t (i+1)), S x = S (t i) + w i * (x - t i)
  low : ∀ x ∈ Icc l u, L x - ε ≤ S x
  high : ∀ x ∈ Icc l u, S x ≤ U x + ε
  turn : ∀ i, i+1 < m → (w i < w (i+1) ∧ S (t (i+1)) = U (t (i+1)) + ε) ∨
    (w (i+1) < w i ∧ S (t (i+1)) = L (t (i+1)) - ε)

namespace LTaut
variable (h : LTaut L U S ε l u m t w)
include h

/-- Reflection of the values. -/
theorem neg : LTaut (fun x => -U x) (fun x => -L x) (fun x => -S x) ε l u m t (fun i => -w i) where
  pos := h.pos
  mono := h.mono
  lt := h.lt
  zero := h.zero
  one := h.one
  lin i hi x hx := by rw [h.lin i hi x hx]; ring
  low x hx := by linarith [h.high x hx]
  high x hx := by linarith [h.low x hx]
  turn i hi := by
    rcases h.turn i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨by linarith, by rw [h2]; ring⟩
    · exact .inl ⟨by linarith, by rw [h2]; ring⟩

theorem mem (i : ℕ) (hi : i ≤ m) : t i ∈ Icc l u :=
  ⟨h.zero ▸ h.mono (Nat.zero_le i), h.one ▸ h.mono hi⟩

theorem strict {i j : ℕ} (hij : i < j) (hi : i < m) : t i < t j :=
  (h.lt i hi).trans_le (h.mono hij)

theorem lin_sub {i : ℕ} (hi : i < m) (hx : x ∈ Icc (t i) (t (i+1))) (hy : y ∈ Icc (t i) (t (i+1))) :
    S y - S x = w i * (y - x) := by rw [h.lin i hi x hx, h.lin i hi y hy]; ring

/-- Reflection of the line. The values are reflected at c/2. -/
theorem flip (c : ℝ) : LTaut (fun x => c - U (-x)) (fun x => c - L (-x)) (fun x => c - S (-x)) ε
    (-u) (-l) m (fun i => -t (m-i)) (fun i => w (m-1-i)) where
  pos := h.pos
  mono i j hij := neg_le_neg (h.mono (Nat.sub_le_sub_left hij m))
  lt i hi := by
    have := h.lt (m-(i+1)) (by omega)
    rw [show m-(i+1)+1 = m-i by omega] at this
    linarith
  zero := by simp [h.one]
  one := by simp [h.zero]
  lin i hi x hx := by
    have e : m-1-i+1 = m-i := by omega
    have e' : m-(i+1) = m-1-i := by omega
    rw [e'] at hx
    have h0 := h.lt (m-1-i) (by omega)
    rw [e] at h0
    have := h.lin_sub (i := m-1-i) (x := -x) (y := t (m-i)) (by omega)
      (by rw [e]; constructor <;> linarith [hx.1, hx.2]) (by rw [e]; exact ⟨h0.le, le_rfl⟩)
    rw [neg_neg]
    linarith
  low x hx := by linarith [h.high (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  high x hx := by linarith [h.low (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  turn i hi := by
    rw [neg_neg, show m-(i+1) = m-1-(i+1)+1 by omega, show m-1-i = m-1-(i+1)+1 by omega]
    rcases h.turn (m-1-(i+1)) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨h1, by rw [h2]; ring⟩
    · exact .inl ⟨h1, by rw [h2]; ring⟩

/-- Every point is in some closed bin. -/
theorem exists_bin (hx : x ∈ Icc l u) : ∃ i < m, x ∈ Icc (t i) (t (i+1)) := by
  classical
  have hex : ∃ i, x ≤ t (i+1) := ⟨m-1, by rw [Nat.sub_add_cancel h.pos, h.one]; exact hx.2⟩
  have h1 : x ≤ t (Nat.find hex + 1) := Nat.find_spec hex
  have h2 : Nat.find hex ≤ m-1 := Nat.find_min' hex (by
    rw [Nat.sub_add_cancel h.pos, h.one]; exact hx.2)
  refine ⟨Nat.find hex, by have := h.pos; omega, ?_, h1⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, h.zero]; exact hx.1
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel h0] at this; exact (not_le.mp this).le

/-- If the slopes of the bins j, …, k-1 are at least c, then so are the slopes of all chords. -/
theorem chord {j k : ℕ} (hk : k ≤ m) (hw : ∀ i, j ≤ i → i < k → c ≤ w i) (hy : t j ≤ y)
    (hyz : y ≤ z) (hz : z ≤ t k) : c * (z - y) ≤ S z - S y := by
  induction k generalizing z with
  | zero =>
    have : y = z := le_antisymm hyz (hz.trans ((h.mono (Nat.zero_le j)).trans hy))
    simp [this]
  | succ k ih =>
    rcases le_total z (t k) with h1 | h1
    · exact ih (by omega) (fun i h2 h3 => hw i h2 (by omega)) hyz h1
    · rcases lt_or_ge k j with hkj | hkj
      · have : y = z := le_antisymm hyz (hz.trans ((h.mono (by omega)).trans hy))
        simp [this]
      have hc := hw k hkj (by omega)
      rcases le_total y (t k) with h2 | h2
      · have h3 := ih (by omega) (fun i h2 h3 => hw i h2 (by omega)) h2 le_rfl
        have h4 := h.lin_sub (i := k) (by omega) ⟨le_rfl, h.mono (Nat.le_succ k)⟩ ⟨h1, hz⟩
        nlinarith
      · have h4 := h.lin_sub (i := k) (by omega) ⟨h2, hyz.trans hz⟩ ⟨h1, hz⟩
        nlinarith

/-- **The component of {s ≥ s(x)} around a bin.** It begins at l or at an upper vertex and ends at u
or at a lower vertex. -/
theorem component {j : ℕ} (hj : j < m) : ∃ a b : ℕ, a ≤ j ∧ j < b ∧ b ≤ m ∧
    (∀ i, a ≤ i → i < b → w j ≤ w i) ∧ (a = 0 ∨ 0 < a ∧ w (a-1) < w a ∧ S (t a) = U (t a) + ε) ∧
    (b = m ∨ b < m ∧ w b < w (b-1) ∧ S (t b) = L (t b) - ε) := by
  classical
  have hb : ∃ b, j < b ∧ (b = m ∨ w b < w j) := ⟨m, hj, .inl rfl⟩
  have ha : ∃ k, k ≤ j ∧ (k = j ∨ w (j-k-1) < w j) := ⟨j, le_rfl, .inl rfl⟩
  obtain ⟨hb1, hb2⟩ := Nat.find_spec hb
  obtain ⟨ha1, ha2⟩ := Nat.find_spec ha
  have hbm : Nat.find hb ≤ m := Nat.find_min' hb ⟨hj, .inl rfl⟩
  have hbig (i) (h1 : j - Nat.find ha ≤ i) (h2 : i < Nat.find hb) : w j ≤ w i := by
    by_contra! hlt
    rcases lt_trichotomy i j with h3 | rfl | h3
    · have := Nat.find_min' ha (m := j-i-1) ⟨by omega, .inr (by
        rwa [show j-(j-i-1)-1 = i by omega])⟩
      omega
    · exact lt_irrefl _ hlt
    · have := Nat.find_min' hb (m := i) ⟨h3, .inr hlt⟩; omega
  refine ⟨j - Nat.find ha, Nat.find hb, by omega, hb1, hbm, hbig, ?_, ?_⟩
  · rcases ha2 with h1 | h1
    · left; omega
    · rcases Nat.eq_zero_or_pos (j - Nat.find ha) with h0 | h0
      · exact .inl h0
      right
      have h2 := hbig (j - Nat.find ha) le_rfl (by omega)
      refine ⟨h0, h1.trans_le h2, ?_⟩
      have h3 := h.turn (j - Nat.find ha - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h3
      exact (h3.resolve_right fun h4 => by linarith [h4.1]).2
  · rcases hb2 with h1 | h1
    · exact .inl h1
    · rcases hbm.eq_or_lt with h0 | h0
      · exact .inl h0
      right
      have h2 := hbig (Nat.find hb - 1) (by omega) (by omega)
      refine ⟨h0, h1.trans_le h2, ?_⟩
      have h3 := h.turn (Nat.find hb - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h3
      exact (h3.resolve_left fun h4 => by linarith [h4.1]).2

end LTaut

/-! ### Scaling to [0,1] -/

/-- The bin on [0,1] that corresponds to a bin on [l,u]. -/
def shrink (l u : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := ((e.1-l)/(u-l), (e.2-l)/(u-l))

theorem shrink_le (hlu : l < u) {a b : ℝ} : (a-l)/(u-l) ≤ (b-l)/(u-l) ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right (sub_pos.mpr hlu)]; constructor <;> intro <;> linarith

theorem shrink_lt (hlu : l < u) {a b : ℝ} : (a-l)/(u-l) < (b-l)/(u-l) ↔ a < b := by
  rw [div_lt_div_iff_of_pos_right (sub_pos.mpr hlu)]; constructor <;> intro <;> linarith

theorem shrink_inj (hlu : l < u) : Function.Injective (shrink l u) := fun a b h => by
  have h0 := (sub_pos.mpr hlu).ne'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  simp only [shrink, div_left_inj₀ h0] at h1 h2
  exact Prod.ext (by linarith) (by linarith)

theorem BinsOf.scaled (h : BinsOf l u B) (hlu : l < u) : FreePartition (B.image (shrink l u)) := by
  classical
  have h0 := sub_pos.mpr hlu
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2, h3⟩ := h.proper e he'
    exact ⟨div_nonneg (by linarith) h0.le, (shrink_lt hlu).mpr h2, (div_le_one h0).mpr (by linarith)⟩
  · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hd
    rcases h.sep e he' d hd' with h1 | h1 | h1
    · exact .inl (by rw [h1])
    · exact .inr (.inl ((shrink_le hlu).mpr h1))
    · exact .inr (.inr ((shrink_le hlu).mpr h1))
  · obtain ⟨e, he, h1⟩ := h.covers (l + (u-l)*x) ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have e1 : (l + (u-l)*x - l)/(u-l) = x := by field_simp; ring
    refine ⟨_, Finset.mem_image_of_mem _ he, ?_, ?_⟩
    · exact ((shrink_le hlu).mpr h1.1).trans_eq e1
    · exact e1.symm.trans_lt ((shrink_lt hlu).mpr h1.2)

/-- The bins in their order. -/
theorem BinsOf.knots (h : BinsOf l u B) (hlu : l < u) : ∃ (m : ℕ) (t : ℕ → ℝ), 0 < m ∧ Monotone t ∧
    (∀ i < m, t i < t (i+1)) ∧ t 0 = l ∧ t m = u ∧ (∀ i < m, (t i, t (i+1)) ∈ B) ∧
    ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1)) := by
  classical
  have h0 := sub_pos.mpr hlu
  obtain ⟨m, t, h1, h2, h3, h4, h5, h6, h7⟩ := exists_knots (h.scaled hlu)
  have e1 (s : ℝ) : (l + (u-l)*s - l)/(u-l) = s := by field_simp; ring
  have e2 (i) : shrink l u (l + (u-l)*t i, l + (u-l)*t (i+1)) = (t i, t (i+1)) := by
    simp only [shrink, e1]
  refine ⟨m, fun i => l + (u-l)*t i, h1, fun i j hij => ?_, fun i hi => ?_, by simp [h4],
    by simp [h5], fun i hi => ?_, fun e he => ?_⟩
  · have := h2 hij; simp only; nlinarith
  · have := h3 i hi; nlinarith
  · obtain ⟨e, he, h8⟩ := Finset.mem_image.mp (h6 i hi)
    rw [← shrink_inj hlu (h8.trans (e2 i).symm)]; exact he
  · obtain ⟨i, hi, h8⟩ := h7 _ (Finset.mem_image_of_mem _ he)
    exact ⟨i, hi, shrink_inj hlu (h8.trans (e2 i).symm)⟩

/-! ### The path of a step function -/

theorem BinsOf.stepFn_eq (h : BinsOf l u B) (v : ℝ × ℝ → ℝ) {e : ℝ × ℝ} (he : e ∈ B)
    (hx : x ∈ Ico e.1 e.2) : stepFn B v x = v e := by
  rw [stepFn, Finset.sum_eq_single_of_mem e he, indicator_of_mem hx]
  refine fun d hd hde => indicator_of_notMem (fun (hy : x ∈ Ico d.1 d.2) => ?_) _
  rcases h.sep d hd e he with h1 | h1 | h1
  · exact hde h1
  · linarith [hx.1, hy.2]
  · linarith [hx.2, hy.1]

/-- Outside [l,u) the slope is zero. -/
theorem BinsOf.stepFn_out (h : BinsOf l u B) (v : ℝ × ℝ → ℝ) (hx : x ∉ Ico l u) :
    stepFn B v x = 0 :=
  Finset.sum_eq_zero fun e he => indicator_of_notMem (fun (hy : x ∈ Ico e.1 e.2) => hx
    ⟨(h.proper e he).1.trans hy.1, hy.2.trans_le (h.proper e he).2.2⟩) _

theorem pathOn_sub (l : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) (x y : ℝ) :
    pathOn l B v y - pathOn l B v x = ∫ t in x..y, stepFn B v t :=
  intervalIntegral.integral_interval_sub_left (stepFn_integrable B v).intervalIntegrable
    (stepFn_integrable B v).intervalIntegrable

/-- The path is linear on every bin. -/
theorem BinsOf.path_bin (h : BinsOf l u B) (v : ℝ × ℝ → ℝ) {e : ℝ × ℝ} (he : e ∈ B)
    (hx : x ∈ Icc e.1 e.2) : pathOn l B v x = pathOn l B v e.1 + v e * (x - e.1) := by
  have h1 : (∫ t in e.1..x, stepFn B v t) = ∫ _ in e.1..x, v e := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun t ht => h.stepFn_eq v he
      ⟨ht.1, ht.2.trans_le hx.2⟩
  have h2 := pathOn_sub l B v e.1 x
  rw [h1, intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

@[simp] theorem pathOn_left (l : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) : pathOn l B v l = 0 := by
  simp [pathOn]

theorem loCdf_low (h : ∀ i, l ≤ X i) : loCdf X l = 0 := by
  simp [loCdf, fun i => (h i).not_gt]

theorem upCdf_high (hn : 0 < n) (h : ∀ i, X i ≤ u) : upCdf X u = 1 := by
  simp [upCdf, h, hn.ne']

/-- All observations are in [l,u]. -/
def Within (X : Fin n → ℝ) (l u : ℝ) : Prop := ∀ i, X i ∈ Icc l u

/-- At most one observation is at each end. -/
theorem upCdf_first (hX : Function.Injective X) (hl : ∀ i, l ≤ X i) : upCdf X l ≤ 1/n := by
  classical
  unfold upCdf
  gcongr
  rw [Finset.sum_boole]
  norm_cast
  exact Finset.card_le_one.mpr fun a ha b hb => hX (le_antisymm
    ((Finset.mem_filter.mp ha).2.trans (hl b)) ((Finset.mem_filter.mp hb).2.trans (hl a)))

theorem loCdf_last (hX : Function.Injective X) (hn : 0 < n) (hu : ∀ i, X i ≤ u) :
    1 - 1/n ≤ loCdf X u := by
  classical
  have h1 : (∑ i, if X i < u then (1:ℝ) else 0) + ∑ i, (if X i < u then (0:ℝ) else 1) = n := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (1:ℝ))
      fun i _ => by split_ifs <;> simp]
    simp
  have h2 : ∑ i, (if X i < u then (0:ℝ) else 1) ≤ 1 := by
    rw [Finset.sum_congr rfl (g := fun i => if ¬ X i < u then (1:ℝ) else 0)
      fun i _ => by split_ifs <;> simp_all, Finset.sum_boole]
    norm_cast
    refine Finset.card_le_one.mpr fun a ha b hb => hX ?_
    have h3 := not_lt.mp (Finset.mem_filter.mp ha).2
    have h4 := not_lt.mp (Finset.mem_filter.mp hb).2
    exact le_antisymm ((hu a).trans h4) ((hu b).trans h3)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold loCdf
  rw [show 1 - 1/(n:ℝ) = (n-1)/n by field_simp]
  gcongr
  linarith

/-- **The string is taut.** The left end is on the lower count and the right end on the upper one. -/
theorem IsStringOn.taut (h : IsStringOn X ε l u B v) (hlu : l < u) (hX : Within X l u)
    (hi : Function.Injective X) (hn : 0 < n) (hε : 1/n ≤ ε) :
    ∃ m t, LTaut (upCdf X) (loCdf X) (pathOn l B v) ε l u m t (fun i => v (t i, t (i+1))) ∧
      (∀ i < m, (t i, t (i+1)) ∈ B) ∧ ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1)) := by
  obtain ⟨m, t, h1, h2, h3, h4, h5, h6, h7⟩ := h.part.knots hlu
  refine ⟨m, t, ⟨h1, h2, h3, h4, h5, fun i hi x hx => h.part.path_bin v (h6 i hi) hx,
    fun x hx => ?_, fun x hx => ?_, fun i hi => h.turn _ (h6 i (by omega)) _ (h6 (i+1) hi) rfl⟩,
    h6, h7⟩
  · rcases hx.1.eq_or_lt with rfl | h0
    · rw [pathOn_left]; linarith [upCdf_first hi fun i => (hX i).1]
    rcases hx.2.eq_or_lt with rfl | h1
    · rw [h.last]
      have : (0:ℝ) ≤ 1/n := by positivity
      linarith [upCdf_le_one X x]
    exact h.low x ⟨h0, h1⟩
  · rcases hx.1.eq_or_lt with rfl | h0
    · rw [pathOn_left]
      have : (0:ℝ) ≤ 1/n := by positivity
      linarith [loCdf_nonneg X l]
    rcases hx.2.eq_or_lt with rfl | h1
    · rw [h.last]; linarith [loCdf_last hi hn fun i => (hX i).2]
    exact h.high x ⟨h0, h1⟩

end OracleCount.StringLine
