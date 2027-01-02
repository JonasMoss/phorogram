module

public import StringLine.Meet

/-! # Slope and histogram of a string on [l,u]

On a bin of length a the histogram is the slope plus k ε/a, where k is the sum of `topR` and `topL`,
as on [0,1]. `Drawn` collects what the later proofs use of a string: the taut path with its bins in
order, its two ends, its slope s and its histogram h. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {n m : ℕ} {X : Fin n → ℝ} {ε l u x y : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}
  {L U S s h : ℝ → ℝ} {t w : ℕ → ℝ}

theorem LTaut.bin_eq (h : LTaut L U S ε l u m t w) {i k : ℕ} (hi : i < m) (hk : k < m)
    (hx : x ∈ Icc (t i) (t (i+1))) (hy : x ∈ Icc (t k) (t (k+1))) :
    k = i ∨ (k = i+1 ∧ x = t (i+1)) ∨ (i = k+1 ∧ x = t i) := by
  rcases lt_trichotomy k i with h1 | h1 | h1
  · right; right
    have h2 := h.mono (show k+1 ≤ i by omega)
    have h3 : k + 1 = i := by
      by_contra h4
      have := h.strict (show k+1 < i by omega) (by omega)
      linarith [hx.1, hy.2]
    exact ⟨h3.symm, le_antisymm (hy.2.trans h2) hx.1⟩
  · exact .inl h1
  · right; left
    have h2 := h.mono (show i+1 ≤ k by omega)
    have h3 : i + 1 = k := by
      by_contra h4
      have := h.strict (show i+1 < k by omega) (by omega)
      linarith [hy.1, hx.2]
    exact ⟨h3.symm, le_antisymm hx.2 (h2.trans hy.1)⟩

/-- **The mass of a bin**, with the observations at its ends counted in the taller bin. -/
theorem LTaut.tallMass_eq (h : LTaut (upCdf X) (loCdf X) S ε l u m t (fun i => v (t i, t (i+1))))
    (hl : S l = loCdf X l) (hu : S u = upCdf X u) (hB : ∀ i < m, (t i, t (i+1)) ∈ B)
    (hB' : ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1))) {i : ℕ} (hi : i < m) :
    tallMass X B v (t i, t (i+1)) = S (t (i+1)) - S (t i) +
      (topR (fun i => v (t i, t (i+1))) m i + topL (fun i => v (t i, t (i+1))) i) * ε := by
  classical
  set w : ℕ → ℝ := fun i => v (t i, t (i+1)) with hw
  have hlt := h.lt i hi
  let P : ℝ := if i+1 = m ∨ w (i+1) < w i then upCdf X (t (i+1)) else loCdf X (t (i+1))
  let Q : ℝ := if i = 0 ∨ w (i-1) < w i then loCdf X (t i) else upCdf X (t i)
  have hP : P = S (t (i+1)) + topR w m i * ε := by
    simp only [P, topR]
    by_cases h1 : i+1 = m
    · simp only [h1, true_or, ite_true, zero_mul, add_zero, h.one, hu]
    · rcases h.turn i (by omega) with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · simp only [h1, h2.not_gt, or_self, ite_false, h3]; ring
      · simp only [h1, h2, or_true, ite_true, ite_false, h3]; ring
  have hQ : Q = S (t i) - topL w i * ε := by
    simp only [Q, topL]
    rcases i with _ | j
    · simp only [true_or, ite_true, zero_mul, sub_zero, h.zero, hl]
    · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, false_or, ite_false]
      rcases h.turn j hi with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · simp only [h2, ite_true, h3]; ring
      · simp only [h2.not_gt, ite_false, h3]; ring
  have key : tallMass X B v (t i, t (i+1)) = P - Q := by
    have hP' : P = (∑ k, if X k < t (i+1) ∨ X k = t (i+1) ∧ (i+1 = m ∨ w (i+1) < w i)
        then (1:ℝ) else 0) / n := by
      simp only [P, upCdf, loCdf]
      split_ifs with h1 <;> simp [h1, le_iff_lt_or_eq]
    have hQ' : Q = (∑ k, if X k < t i ∨ X k = t i ∧ ¬ (i = 0 ∨ w (i-1) < w i)
        then (1:ℝ) else 0) / n := by
      simp only [Q, upCdf, loCdf]
      split_ifs with h1 <;> simp [h1, le_iff_lt_or_eq]
    rw [hP', hQ', ← sub_div, ← Finset.sum_sub_distrib, tallMass]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hall : (∀ e' ∈ B, X k ∈ Icc e'.1 e'.2 → v e' ≤ v (t i, t (i+1))) ↔
        ∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i :=
      ⟨fun h1 j hj => h1 _ (hB j hj), fun h1 e he => by
        obtain ⟨j, hj, rfl⟩ := hB' e he; exact h1 j hj⟩
    simp only [hall]
    rcases lt_trichotomy (X k) (t i) with h1 | h1 | h1
    · simp [h1, h1.trans hlt, h1.not_ge]
    · have h3 : (∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i) ↔ i = 0 ∨ w (i-1) < w i := by
        refine ⟨fun h6 => ?_, fun h6 j hj h7 => ?_⟩
        · rcases Nat.eq_zero_or_pos i with h2 | h2
          · exact .inl h2
          have h4 := h.turn (i-1) (by omega)
          rw [Nat.sub_add_cancel h2] at h4
          have h5 : X k ∈ Icc (t (i-1)) (t (i-1+1)) := by
            rw [Nat.sub_add_cancel h2, h1]; exact ⟨h.mono (Nat.sub_le _ _), le_rfl⟩
          have := h6 (i-1) (by omega) h5
          rcases h4 with h4 | h4
          · exact .inr h4.1
          · exact (this.not_gt h4.1).elim
        · rcases h.bin_eq hi hj ⟨h1.ge, h1.le.trans hlt.le⟩ h7 with h8 | h8 | h8
          · rw [h8]
          · linarith [h8.2]
          · rcases h6 with h6 | h6
            · omega
            · rw [show j = i-1 by omega]; exact h6.le
      have h9 : X k ∈ Icc (t i) (t (i+1)) := ⟨h1.ge, h1.le.trans hlt.le⟩
      have h10 : X k < t (i+1) := h1.le.trans_lt hlt
      have e1 := (and_iff_right h9).trans h3
      have e3 : (X k < t i ∨ X k = t i ∧ ¬ (i = 0 ∨ w (i-1) < w i)) ↔
          ¬ (i = 0 ∨ w (i-1) < w i) := by simp [h1]
      simp only [e1, e3, h10, true_or, ite_true]
      by_cases h11 : i = 0 ∨ w (i-1) < w i <;> simp [h11]
    · rcases lt_trichotomy (X k) (t (i+1)) with h2 | h2 | h2
      · have h3 : ∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i := fun j hj h7 => by
          rcases h.bin_eq hi hj ⟨h1.le, h2.le⟩ h7 with h8 | h8 | h8
          · rw [h8]
          · linarith [h8.2]
          · linarith [h8.2]
        have h9 : X k ∈ Icc (t i) (t (i+1)) := ⟨h1.le, h2.le⟩
        simp only [h9, h2, h1.not_gt, h1.ne', true_and, true_or, false_and, or_self, ite_true,
          ite_false, sub_zero]
        exact ite_eq_left h3
      · have h3 : (∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i) ↔ i+1 = m ∨ w (i+1) < w i := by
          refine ⟨fun h6 => ?_, fun h6 j hj h7 => ?_⟩
          · rcases (show i+1 ≤ m from hi).eq_or_lt with h2' | h2'
            · exact .inl h2'
            have h5 : X k ∈ Icc (t (i+1)) (t (i+1+1)) := by
              rw [h2]; exact ⟨le_rfl, h.mono (Nat.le_succ _)⟩
            have := h6 (i+1) h2' h5
            rcases h.turn i h2' with h4 | h4
            · exact (this.not_gt h4.1).elim
            · exact .inr h4.1
          · rcases h.bin_eq hi hj ⟨h1.le, h2.le⟩ h7 with h8 | h8 | h8
            · rw [h8]
            · rcases h6 with h6 | h6
              · omega
              · rw [h8.1]; exact h6.le
            · linarith [h8.2]
        have h9 : X k ∈ Icc (t i) (t (i+1)) := ⟨h1.le, h2.le⟩
        have e1 := (and_iff_right h9).trans h3
        have e3 : (X k < t (i+1) ∨ X k = t (i+1) ∧ (i+1 = m ∨ w (i+1) < w i)) ↔
            i+1 = m ∨ w (i+1) < w i := by simp [h2]
        simp only [e1, e3, h1.not_gt, h1.ne', false_and, or_self, ite_false, sub_zero]
      · have : X k ∉ Icc (t i) (t (i+1)) := fun h => h2.not_ge h.2
        simp [this, h2.not_gt, h2.ne', h1.not_gt, h1.ne']
  rw [key, hP, hQ]; ring

/-- k ε over the length of the bin i. -/
def excess (ε : ℝ) (m : ℕ) (t w : ℕ → ℝ) (i : ℕ) : ℝ :=
  (topR w m i + topL w i) * ε / (t (i+1) - t i)

/-- S is a taut path on [l,u] with slope s and histogram h, both zero outside [l,u). -/
structure Drawn (L U : ℝ → ℝ) (ε l u : ℝ) (s h S : ℝ → ℝ) (m : ℕ) (t w : ℕ → ℝ) : Prop where
  taut : LTaut L U S ε l u m t w
  left : S l = U l
  right : S u = L u
  slope : ∀ i < m, ∀ x ∈ Ico (t i) (t (i+1)), s x = w i
  hist : ∀ i < m, ∀ x ∈ Ico (t i) (t (i+1)), h x = w i + excess ε m t w i
  slope_out : ∀ x ∉ Ico l u, s x = 0
  hist_out : ∀ x ∉ Ico l u, h x = 0

/-- **What we use of a string.** -/
theorem IsStringOn.drawn (h : IsStringOn X ε l u B v) (hlu : l < u) (hX : Within X l u)
    (hi : Function.Injective X) (hn : 0 < n) (hε : 1/n ≤ ε) : ∃ m t w,
      Drawn (upCdf X) (loCdf X) ε l u (stepFn B v) (tautHist X B v) (pathOn l B v) m t w := by
  obtain ⟨m, t, h1, h2, h3⟩ := h.taut hlu hX hi hn hε
  have hl : pathOn l B v l = loCdf X l := by rw [pathOn_left, loCdf_low fun i => (hX i).1]
  have hu : pathOn l B v u = upCdf X u := by rw [h.last, upCdf_high hn fun i => (hX i).2]
  refine ⟨m, t, _, h1, hl, hu, fun i hi x hx => h.part.stepFn_eq v (h2 i hi) hx, fun i hi x hx => ?_,
    fun x hx => h.part.stepFn_out v hx, fun x hx => h.part.stepFn_out _ hx⟩
  have h4 := h1.lt i hi
  have h5 := h1.lin_sub hi (x := t i) (y := t (i+1)) ⟨le_rfl, h4.le⟩ ⟨h4.le, le_rfl⟩
  have h6 : t (i+1) - t i ≠ 0 := (sub_pos.mpr h4).ne'
  rw [tautHist, h.part.stepFn_eq _ (h2 i hi) hx]
  simp only
  rw [h1.tallMass_eq hl hu h2 h3 hi, h5, excess]
  field_simp

/-- A string on [0,1] is a string on the interval [0,1]. -/
theorem isStringOn_unit (h : IsString X ε B v) : IsStringOn X ε 0 1 B v :=
  ⟨⟨h.part.proper, h.part.sep, h.part.covers⟩, h.last, h.low, h.high, h.turn⟩

theorem unit_isString (h : IsStringOn X ε 0 1 B v) : IsString X ε B v :=
  ⟨⟨h.part.proper, fun _ _ => ⟨trivial, trivial⟩, h.part.sep, h.part.covers⟩, h.last, h.low, h.high,
    h.turn⟩

namespace Drawn
variable {l' u' p q a b : ℝ} {L' U' s' h' S' : ℝ → ℝ} {m' : ℕ} {t' w' : ℕ → ℝ}

/-- Every point of [l,u) is in one half-open bin. -/
theorem bin (hD : Drawn L U ε l u s h S m t w) (hx : x ∈ Ico l u) :
    ∃ i < m, x ∈ Ico (t i) (t (i+1)) := by
  obtain ⟨i, hi, h1⟩ := hD.taut.exists_bin (Ico_subset_Icc_self hx)
  rcases h1.2.eq_or_lt with h2 | h2
  · have h3 : i+1 < m := (show i+1 ≤ m from hi).lt_of_ne fun h3 => by
      rw [h3, hD.taut.one] at h2; exact hx.2.ne h2
    exact ⟨i+1, h3, h2.ge, h2.trans_lt (hD.taut.lt _ h3)⟩
  · exact ⟨i, hi, h1.1, h2⟩

/-- **Slope and histogram are locally determined.** Both paths agree on [p,q], and S has knots a in
(p,x] and b in (x,q). The knot a may also be the common start of both paths. -/
theorem same (hD : Drawn L U ε l u s h S m t w) (hD' : Drawn L' U' ε l' u' s' h' S' m' t' w')
    (hp : l ≤ p) (hp' : l' ≤ p) (hq : q ≤ u) (hq' : q ≤ u') (hS : ∀ x ∈ Icc p q, S x = S' x)
    {j k : ℕ} (hj : j ≤ m) (hk : k < m) (hjx : t j ≤ x) (hxk : x < t k) (hkq : t k < q)
    (ha : p < t j ∨ l = p ∧ l' = p) : s x = s' x ∧ h x = h' x := by
  have hT := hD.taut
  have hxu : x < u := hxk.trans (hkq.trans_le hq)
  obtain ⟨i, hi, hxi⟩ := hD.bin (x := x) ⟨(hT.mem j hj).1.trans hjx, hxu⟩
  have h1 : i+1 ≤ k := by by_contra! h2; linarith [hT.mono (show k ≤ i by omega), hxi.1]
  have h2 : j ≤ i := by by_contra! h2; linarith [hT.mono (show i+1 ≤ j by omega), hxi.2]
  obtain ⟨r, hr, e1, e2, e3, e4, e5⟩ := hT.same_bin hD'.taut hp hp' hq hq' hS (i := i) (by omega)
    (by
      rcases ha with h3 | h3
      · exact .inl (h3.trans_le (hT.mono h2))
      · rcases Nat.eq_zero_or_pos i with h4 | h4
        · exact .inr ⟨h4, h3⟩
        · left; rw [← h3.1, ← hT.zero]; exact hT.strict h4 (by omega))
    ((hT.mono h1).trans_lt hkq)
  have hx' : x ∈ Ico (t' r) (t' (r+1)) := by rw [e1, e2]; exact hxi
  rw [hD.slope i hi x hxi, hD.hist i hi x hxi, hD'.slope r (by omega) x hx',
    hD'.hist r (by omega) x hx']
  simp only [excess, e1, e2, e3, e4, e5, and_self]

/-- The affine map y ↦ o + W y. -/
theorem scale (hD : Drawn L U ε l u s h S m t w) {W : ℝ} (hW : 0 < W) (o : ℝ) :
    Drawn (fun x => L ((x-o)/W)) (fun x => U ((x-o)/W)) ε (o+W*l) (o+W*u)
      (fun x => s ((x-o)/W)/W) (fun x => h ((x-o)/W)/W) (fun x => S ((x-o)/W)) m
      (fun i => o+W*t i) (fun i => w i/W) := by
  have e (y : ℝ) : (o+W*y-o)/W = y := by field_simp; ring
  have hle {a x : ℝ} : o+W*a ≤ x ↔ a ≤ (x-o)/W := by rw [le_div_iff₀ hW]; constructor <;> intro <;> linarith
  have hlt {a x : ℝ} : x < o+W*a ↔ (x-o)/W < a := by rw [div_lt_iff₀ hW]; constructor <;> intro <;> linarith
  have hle' {a x : ℝ} : x ≤ o+W*a ↔ (x-o)/W ≤ a := by rw [div_le_iff₀ hW]; constructor <;> intro <;> linarith
  have hd {a b : ℝ} : a/W < b/W ↔ a < b := div_lt_div_iff_of_pos_right hW
  refine ⟨⟨hD.taut.pos, fun i j hij => ?_, fun i hi => ?_, ?_, ?_, fun i hi x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun i hi => ?_⟩, ?_, ?_, fun i hi x hx => ?_, fun i hi x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have := hD.taut.mono hij; nlinarith
  · have := hD.taut.lt i hi; nlinarith
  · simp [hD.taut.zero]
  · simp [hD.taut.one]
  · simp only [e]
    rw [hD.taut.lin i hi _ ⟨hle.mp hx.1, hle'.mp hx.2⟩]; field_simp; ring
  · exact hD.taut.low _ ⟨hle.mp hx.1, hle'.mp hx.2⟩
  · exact hD.taut.high _ ⟨hle.mp hx.1, hle'.mp hx.2⟩
  · simp only [e, hd]; exact hD.taut.turn i hi
  · simp only [e]; exact hD.left
  · simp only [e]; exact hD.right
  · rw [hD.slope i hi _ ⟨hle.mp hx.1, hlt.mp hx.2⟩]
  · rw [hD.hist i hi _ ⟨hle.mp hx.1, hlt.mp hx.2⟩]
    have h1 := (sub_pos.mpr (hD.taut.lt i hi)).ne'
    have h2 : o+W*t (i+1) - (o+W*t i) = W*(t (i+1) - t i) := by ring
    simp only [excess, topR, topL, hd, h2]
    field_simp
  · rw [hD.slope_out _ fun h1 => hx ⟨hle.mpr h1.1, hlt.mpr h1.2⟩, zero_div]
  · rw [hD.hist_out _ fun h1 => hx ⟨hle.mpr h1.1, hlt.mpr h1.2⟩, zero_div]

end Drawn
end OracleCount.StringLine
