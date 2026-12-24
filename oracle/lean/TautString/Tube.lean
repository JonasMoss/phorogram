module

public import TautString.Basic

/-! # The string in the tube

`Taut L U S ε m t w` says that S is piecewise linear with knots t 0 < … < t m and slopes w, that it
stays between L - ε and U + ε, and that it turns up only at the upper wall and down only at the
lower one. For the string L is `upCdf X` and U is `loCdf X`. The structure is closed under the
reflections S ↦ -S and x ↦ 1-x. So each later bound is proved for one of four cases only. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {n m : ℕ} {X : Fin n → ℝ} {ε x y z c : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}
  {L U S : ℝ → ℝ} {t w : ℕ → ℝ}

/-! ### The path of a step function -/

theorem stepFn_eq (h : FreePartition B) (v : ℝ × ℝ → ℝ) {e : ℝ × ℝ} (he : e ∈ B)
    (hx : x ∈ Ico e.1 e.2) : stepFn B v x = v e := by
  rw [stepFn, Finset.sum_eq_single_of_mem e he, indicator_of_mem hx]
  exact fun d hd hde => indicator_of_notMem (fun hy => disjoint_left.mp (h.disjoint hd he hde) hy hx) _

theorem stepFn_integrable (B : Bins) (v : ℝ × ℝ → ℝ) : Integrable (stepFn B v) :=
  integrable_finsetSum _ fun e _ => (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by simp))

theorem path_sub (B : Bins) (v : ℝ × ℝ → ℝ) (x y : ℝ) :
    path B v y - path B v x = ∫ t in x..y, stepFn B v t :=
  intervalIntegral.integral_interval_sub_left (stepFn_integrable B v).intervalIntegrable
    (stepFn_integrable B v).intervalIntegrable

/-- The path is linear on every bin. -/
theorem path_bin (h : FreePartition B) (v : ℝ × ℝ → ℝ) {e : ℝ × ℝ} (he : e ∈ B)
    (hx : x ∈ Icc e.1 e.2) : path B v x = path B v e.1 + v e * (x - e.1) := by
  have h1 : (∫ t in e.1..x, stepFn B v t) = ∫ _ in e.1..x, v e := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun t ht => stepFn_eq h v he
      ⟨ht.1, ht.2.trans_le hx.2⟩
  have h2 := path_sub B v e.1 x
  rw [h1, intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

@[simp] theorem path_zero (B : Bins) (v : ℝ × ℝ → ℝ) : path B v 0 = 0 := by simp [path]

/-! ### The empirical distribution function -/

theorem loCdf_le_upCdf (X : Fin n → ℝ) (x : ℝ) : loCdf X x ≤ upCdf X x := by
  unfold loCdf upCdf
  gcongr with i
  split_ifs <;> grind

theorem upCdf_mono (X : Fin n → ℝ) : Monotone (upCdf X) := fun x y h => by
  unfold upCdf; gcongr with i; split_ifs <;> grind

theorem loCdf_mono (X : Fin n → ℝ) : Monotone (loCdf X) := fun x y h => by
  unfold loCdf; gcongr with i; split_ifs <;> grind

theorem upCdf_le_loCdf (X : Fin n → ℝ) (h : x < y) : upCdf X x ≤ loCdf X y := by
  unfold loCdf upCdf; gcongr with i; split_ifs <;> grind

theorem loCdf_nonneg (X : Fin n → ℝ) (x : ℝ) : 0 ≤ loCdf X x := by
  unfold loCdf; exact div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> simp) (by simp)

theorem upCdf_le_one (X : Fin n → ℝ) (x : ℝ) : upCdf X x ≤ 1 := by
  unfold upCdf
  refine div_le_one_of_le₀ ?_ (by simp)
  calc _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = n := by simp

theorem upCdf_zero (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) : upCdf X 0 = 0 := by
  simp [upCdf, fun i => (hX i).1.not_ge]

theorem loCdf_zero (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) : loCdf X 0 = 0 := by
  simp [loCdf, fun i => (hX i).1.not_gt]

theorem upCdf_one (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n) : upCdf X 1 = 1 := by
  simp [upCdf, fun i => (hX i).2.le, hn.ne']

theorem loCdf_one (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n) : loCdf X 1 = 1 := by
  simp [loCdf, fun i => (hX i).2, hn.ne']

/-! ### Knots in order -/

/-- The bins of a partition in their order. -/
theorem exists_knots (h : FreePartition B) : ∃ (m : ℕ) (t : ℕ → ℝ), 0 < m ∧ Monotone t ∧
    (∀ i < m, t i < t (i+1)) ∧ t 0 = 0 ∧ t m = 1 ∧ (∀ i < m, (t i, t (i+1)) ∈ B) ∧
    ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1)) := by
  classical
  let P : ℝ → Prop := fun x => x = 1 ∨ ∃ e ∈ B, e.1 = x
  have hP0 : P 0 := by
    obtain ⟨e, he, h0⟩ := h.covers 0 ⟨le_rfl, one_pos⟩
    exact .inr ⟨e, he, le_antisymm h0.1 (h.proper e he).1⟩
  have hnx (x : ℝ) : ∃ y, P x → x ≠ 1 → (x, y) ∈ B ∧ P y := by
    by_cases hx : P x ∧ x ≠ 1
    · obtain ⟨h1 | ⟨e, he, rfl⟩, h2⟩ := hx
      · exact (h2 h1).elim
      · refine ⟨e.2, fun _ _ => ⟨he, ?_⟩⟩
        rcases (h.proper e he).2.2.eq_or_lt with h3 | h3
        · exact .inl h3
        · obtain ⟨g, hg, h4⟩ := h.next he h3; exact .inr ⟨g, hg, h4⟩
    · exact ⟨0, fun h1 h2 => (hx ⟨h1, h2⟩).elim⟩
  choose nx hnx using hnx
  let s : ℕ → ℝ := fun i => nx^[i] 0
  have hs (i) : s (i+1) = nx (s i) := Function.iterate_succ_apply' nx i 0
  have hPs (i) (hi : ∀ j < i, s j ≠ 1) : P (s i) := by
    induction i with
    | zero => exact hP0
    | succ i ih => rw [hs]; exact (hnx _ (ih fun j hj => hi j (by omega)) (hi i (by omega))).2
  have hB (i) (hi : ∀ j ≤ i, s j ≠ 1) : (s i, s (i+1)) ∈ B := by
    rw [hs]; exact (hnx _ (hPs i fun j hj => hi j hj.le) (hi i le_rfl)).1
  have hex : ∃ i, s i = 1 := by
    by_contra! hne
    have hm : StrictMono s := strictMono_nat_of_lt_succ fun i =>
      (h.proper _ (hB i fun j _ => hne j)).2.1
    have := Finset.card_le_card_of_injOn (s := Finset.range (B.card + 1)) (t := B)
      (fun i => (s i, s (i+1))) (fun i _ => hB i fun j _ => hne j)
      (fun i _ j _ hij => hm.injective (Prod.ext_iff.mp hij).1)
    simp at this
  obtain ⟨m, hm1, hmin⟩ : ∃ m, s m = 1 ∧ ∀ i < m, s i ≠ 1 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i => Nat.find_min hex⟩
  have hmem (i) (hi : i < m) : (s i, s (i+1)) ∈ B := hB i fun j hj => hmin j (by omega)
  have hlt (i) (hi : i < m) : s i < s (i+1) := (h.proper _ (hmem i hi)).2.1
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm1; exact (zero_ne_one hm1).elim
    · exact h0
  let t : ℕ → ℝ := fun i => s (min i m)
  have ht (i) (hi : i ≤ m) : t i = s i := by simp [t, hi]
  have hmem' (i) (hi : i < m) : (t i, t (i+1)) ∈ B := by
    rw [ht i hi.le, ht (i+1) hi]; exact hmem i hi
  have hlt' (i) (hi : i < m) : t i < t (i+1) := by
    rw [ht i hi.le, ht (i+1) hi]; exact hlt i hi
  have hmono : Monotone t := monotone_nat_of_le_succ fun i => by
    rcases lt_or_ge i m with hi | hi
    · exact (hlt' i hi).le
    · simp [t, hi, hi.trans (Nat.le_succ i)]
  refine ⟨m, t, hm0, hmono, hlt', ht 0 hm0.le, (ht m le_rfl).trans hm1, hmem', fun e he => ?_⟩
  have h1 := h.proper e he
  have hex2 : ∃ i, e.1 < t (i+1) := ⟨m-1, by
    rw [Nat.sub_add_cancel hm0, ht m le_rfl, hm1]; linarith⟩
  let i := Nat.find hex2
  have hi1 : e.1 < t (i+1) := Nat.find_spec hex2
  have hi0 : t i ≤ e.1 := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, ht 0 hm0.le]; exact h1.1
    · have := Nat.find_min hex2 (show i-1 < i by omega)
      rw [Nat.sub_add_cancel h0] at this; exact not_lt.mp this
  have him : i < m := by
    by_contra! hge
    have : t i = 1 := by simp only [t, min_eq_right hge, hm1]
    linarith
  refine ⟨i, him, ?_⟩
  rcases h.sep _ he _ (hmem' i him) with h2 | h2 | h2
  · exact h2
  · simp only at h2; linarith
  · simp only at h2; linarith

/-! ### Taut paths -/

/-- S is linear between the knots t 0 = 0 < … < t m = 1, with slopes w. It is between L - ε and
U + ε and turns up only at the upper wall and down only at the lower wall. -/
structure Taut (L U S : ℝ → ℝ) (ε : ℝ) (m : ℕ) (t w : ℕ → ℝ) : Prop where
  pos : 0 < m
  mono : Monotone t
  lt : ∀ i < m, t i < t (i+1)
  zero : t 0 = 0
  one : t m = 1
  lin : ∀ i < m, ∀ x ∈ Icc (t i) (t (i+1)), S x = S (t i) + w i * (x - t i)
  left : S 0 = L 0 ∧ S 0 = U 0
  right : S 1 = L 1 ∧ S 1 = U 1
  low : ∀ x ∈ Icc (0:ℝ) 1, L x - ε ≤ S x
  high : ∀ x ∈ Icc (0:ℝ) 1, S x ≤ U x + ε
  turn : ∀ i, i+1 < m → (w i < w (i+1) ∧ S (t (i+1)) = U (t (i+1)) + ε) ∨
    (w (i+1) < w i ∧ S (t (i+1)) = L (t (i+1)) - ε)

/-- The string is taut. -/
theorem IsString.taut (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) : ∃ m t, Taut (upCdf X) (loCdf X) (path B v) ε m t (fun i => v (t i, t (i+1))) ∧
      (∀ i < m, (t i, t (i+1)) ∈ B) ∧ ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1)) := by
  obtain ⟨m, t, h1, h2, h3, h4, h5, h6, h7⟩ := exists_knots h.part
  refine ⟨m, t, ⟨h1, h2, h3, h4, h5, fun i hi x hx => path_bin h.part v (h6 i hi) hx, ?_, ?_,
    fun x hx => ?_, fun x hx => ?_, fun i hi => h.turn _ (h6 i (by omega)) _ (h6 (i+1) hi) rfl⟩,
    h6, h7⟩
  · rw [path_zero, upCdf_zero hX, loCdf_zero hX]; simp
  · rw [h.last, upCdf_one hX hn, loCdf_one hX hn]; simp
  · rcases hx.1.eq_or_lt with rfl | h0
    · rw [path_zero, upCdf_zero hX]; linarith
    rcases hx.2.eq_or_lt with rfl | h1
    · rw [h.last, upCdf_one hX hn]; linarith
    exact h.low x ⟨h0, h1⟩
  · rcases hx.1.eq_or_lt with rfl | h0
    · rw [path_zero, loCdf_zero hX]; linarith
    rcases hx.2.eq_or_lt with rfl | h1
    · rw [h.last, loCdf_one hX hn]; linarith
    exact h.high x ⟨h0, h1⟩

namespace Taut
variable (h : Taut L U S ε m t w)
include h

/-- Reflection of the values. -/
theorem neg : Taut (fun x => -U x) (fun x => -L x) (fun x => -S x) ε m t (fun i => -w i) where
  pos := h.pos
  mono := h.mono
  lt := h.lt
  zero := h.zero
  one := h.one
  lin i hi x hx := by rw [h.lin i hi x hx]; ring
  left := by simp [← h.left.1, ← h.left.2]
  right := by simp [← h.right.1, ← h.right.2]
  low x hx := by linarith [h.high x hx]
  high x hx := by linarith [h.low x hx]
  turn i hi := by
    rcases h.turn i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨by linarith, by rw [h2]; ring⟩
    · exact .inl ⟨by linarith, by rw [h2]; ring⟩

theorem mem (i : ℕ) (hi : i ≤ m) : t i ∈ Icc (0:ℝ) 1 :=
  ⟨h.zero ▸ h.mono (Nat.zero_le i), h.one ▸ h.mono hi⟩

theorem strict {i j : ℕ} (hij : i < j) (hi : i < m) : t i < t j :=
  (h.lt i hi).trans_le (h.mono hij)

theorem lin_sub {i : ℕ} (hi : i < m) (hx : x ∈ Icc (t i) (t (i+1))) (hy : y ∈ Icc (t i) (t (i+1))) :
    S y - S x = w i * (y - x) := by rw [h.lin i hi x hx, h.lin i hi y hy]; ring

/-- Reflection of [0,1]. -/
theorem flip : Taut (fun x => -U (1-x)) (fun x => -L (1-x)) (fun x => -S (1-x)) ε m
    (fun i => 1 - t (m-i)) (fun i => w (m-1-i)) where
  pos := h.pos
  mono i j hij := sub_le_sub_left (h.mono (Nat.sub_le_sub_left hij m)) 1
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
    have := h.lin_sub (i := m-1-i) (x := 1-x) (y := t (m-i)) (by omega)
      (by rw [e]; constructor <;> linarith [hx.1, hx.2]) (by rw [e]; exact ⟨h0.le, le_rfl⟩)
    rw [sub_sub_cancel]
    linarith
  left := by simp [← h.right.1, ← h.right.2]
  right := by simp [← h.left.1, ← h.left.2]
  low x hx := by linarith [h.high (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  high x hx := by linarith [h.low (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  turn i hi := by
    rw [sub_sub_cancel, show m-(i+1) = m-1-(i+1)+1 by omega, show m-1-i = m-1-(i+1)+1 by omega]
    rcases h.turn (m-1-(i+1)) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨h1, by rw [h2]; ring⟩
    · exact .inl ⟨h1, by rw [h2]; ring⟩

/-- Every point is in some closed bin. -/
theorem exists_bin (hx : x ∈ Icc (0:ℝ) 1) : ∃ i < m, x ∈ Icc (t i) (t (i+1)) := by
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

/-- **The component of {s ≥ s(x)} around a bin.** It begins at 0 or at an upper vertex and ends at 1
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

end Taut
end OracleCount.TautString
