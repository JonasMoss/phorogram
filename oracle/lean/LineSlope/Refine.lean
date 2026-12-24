module

public import LineSlope.Window
import Mathlib.Algebra.Order.Chebyshev

/-! # Every fit can be cut into short bins at a small price

Cut each bin longer than w into equal pieces of length in (w/2,w]. The squared bias does not
increase. The new count errors cost at most 4 S/w in total, where S has mean at most A/n. With
w = β n^{-1/3} this is a constant times n^{-2/3}/β. So the fits with short bins contain one that is
nearly as good as the oracle, without a construction. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w l r : ℝ} {e : ℝ × ℝ}

/-- The number of pieces of a bin. -/
def pieces (w : ℝ) (e : ℝ × ℝ) : ℕ := ⌈(e.2 - e.1) / w⌉₊

/-- The cut points. -/
def cut (w : ℝ) (e : ℝ × ℝ) (i : ℕ) : ℝ := e.1 + (e.2 - e.1) / pieces w e * i

/-- The pieces of one bin. -/
def cutBin (w : ℝ) (e : ℝ × ℝ) : Bins :=
  (Finset.range (pieces w e)).image fun i => (cut w e i, cut w e (i + 1))

/-- All bins cut. A bin of length at most w stays as it is. -/
def refine (w : ℝ) (B : Bins) : Bins := B.biUnion (cutBin w)

theorem pieces_pos (hw : 0 < w) (he : e.1 < e.2) : 0 < pieces w e :=
  Nat.ceil_pos.mpr (div_pos (sub_pos.mpr he) hw)

theorem piece_pos (hw : 0 < w) (he : e.1 < e.2) : 0 < (e.2 - e.1) / pieces w e :=
  div_pos (sub_pos.mpr he) (by exact_mod_cast pieces_pos hw he)

theorem piece_le (hw : 0 < w) (he : e.1 < e.2) : (e.2 - e.1) / pieces w e ≤ w := by
  have hk : (0:ℝ) < pieces w e := by exact_mod_cast pieces_pos hw he
  rw [div_le_iff₀ hk, ← div_le_iff₀' hw]
  exact Nat.le_ceil _

/-- Pieces of a long bin are longer than w/2. -/
theorem piece_ge (hw : 0 < w) (he : w < e.2 - e.1) : w / 2 ≤ (e.2 - e.1) / pieces w e := by
  have h1 : 1 < (e.2 - e.1) / w := (one_lt_div hw).mpr he
  have hk : (0:ℝ) < pieces w e := by
    exact_mod_cast Nat.ceil_pos.mpr (zero_lt_one.trans h1)
  have h2 : (pieces w e : ℝ) < (e.2 - e.1) / w + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : (e.2 - e.1) / w * w = e.2 - e.1 := div_mul_cancel₀ _ hw.ne'
  rw [le_div_iff₀ hk]
  nlinarith

theorem cut_succ (w : ℝ) (e : ℝ × ℝ) (i : ℕ) :
    cut w e (i + 1) - cut w e i = (e.2 - e.1) / pieces w e := by
  rw [cut, cut]; push_cast; ring

theorem cut_zero (w : ℝ) (e : ℝ × ℝ) : cut w e 0 = e.1 := by simp [cut]

theorem cut_last (hw : 0 < w) (he : e.1 < e.2) : cut w e (pieces w e) = e.2 := by
  have hk : (0:ℝ) < pieces w e := by exact_mod_cast pieces_pos hw he
  rw [cut, div_mul_cancel₀ _ hk.ne']; ring

theorem cut_strict (hw : 0 < w) (he : e.1 < e.2) : StrictMono (cut w e) :=
  strictMono_nat_of_lt_succ fun i => by
    have := cut_succ w e i; have := piece_pos hw he; linarith

theorem piece_sub (hw : 0 < w) (he : e.1 < e.2) {i : ℕ} (hi : i < pieces w e) :
    e.1 ≤ cut w e i ∧ cut w e (i + 1) ≤ e.2 := by
  have hm := (cut_strict hw he).monotone
  constructor
  · rw [← cut_zero w e]; exact hm (Nat.zero_le _)
  · rw [← cut_last hw he]; exact hm hi

theorem cut_inj (hw : 0 < w) (he : e.1 < e.2) :
    Function.Injective fun i => (cut w e i, cut w e (i + 1)) := fun _ _ h =>
  (cut_strict hw he).injective (congrArg Prod.fst h)

theorem exists_piece (hw : 0 < w) (he : e.1 < e.2) {x : ℝ} (hx : x ∈ Ico e.1 e.2) :
    ∃ i < pieces w e, x ∈ Ico (cut w e i) (cut w e (i + 1)) := by
  have hL := piece_pos hw he
  have h0 : 0 ≤ (x - e.1) / ((e.2 - e.1) / pieces w e) := div_nonneg (by linarith [hx.1]) hL.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((x - e.1) / ((e.2 - e.1) / pieces w e))
  set i := ⌊(x - e.1) / ((e.2 - e.1) / pieces w e)⌋₊
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  have h3 : cut w e i ≤ x := by rw [cut]; linarith
  have h4 : x < cut w e (i + 1) := by rw [cut]; push_cast; linarith
  refine ⟨i, ?_, h3, h4⟩
  rw [← (cut_strict hw he).lt_iff_lt, cut_last hw he]
  exact h3.trans_lt hx.2

theorem mem_refine {g : ℝ × ℝ} : g ∈ refine w B ↔
    ∃ e ∈ B, ∃ i < pieces w e, (cut w e i, cut w e (i + 1)) = g := by
  simp [refine, cutBin]

/-- The cut fit is a fit with short bins. -/
theorem refine_short (hw : 0 < w) (hB : LineFit X B) : LineShort X w (refine w B) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨e, he, i, hi, rfl⟩ := mem_refine.mp hg
    exact cut_strict hw (hB.proper e he) (Nat.lt_succ_self i)
  · intro g hg g' hg'
    obtain ⟨e, he, i, hi, rfl⟩ := mem_refine.mp hg
    obtain ⟨e', he', j, hj, rfl⟩ := mem_refine.mp hg'
    obtain ⟨a1, a2⟩ := piece_sub hw (hB.proper e he) hi
    obtain ⟨b1, b2⟩ := piece_sub hw (hB.proper e' he') hj
    rcases hB.sep e he e' he' with rfl | h | h
    · have hm := (cut_strict hw (hB.proper e he)).monotone
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl (hm h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hm h))
    · exact Or.inr (Or.inl (a2.trans (h.trans b1)))
    · exact Or.inr (Or.inr (b2.trans (h.trans a1)))
  · intro k
    obtain ⟨e, he, hk⟩ := hB.covers k
    obtain ⟨i, hi, h⟩ := exists_piece hw (hB.proper e he) hk
    exact ⟨_, mem_refine.mpr ⟨e, he, i, hi, rfl⟩, h⟩
  · intro g hg
    obtain ⟨e, he, i, hi, rfl⟩ := mem_refine.mp hg
    exact (cut_succ w e i).trans_le (piece_le hw (hB.proper e he))

/-- Sums over the cut fit. -/
theorem refine_sum (hw : 0 < w) (hB : LineFit X B) (φ : ℝ × ℝ → ℝ) :
    ∑ g ∈ refine w B, φ g =
      ∑ e ∈ B, ∑ i ∈ Finset.range (pieces w e), φ (cut w e i, cut w e (i + 1)) := by
  rw [refine, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [cutBin, Finset.sum_image fun i _ j _ h => cut_inj hw (hB.proper e he) h]
  · intro e he e' he' hne
    refine Finset.disjoint_left.mpr fun g hg hg' => ?_
    simp only [cutBin, Finset.mem_image, Finset.mem_range] at hg hg'
    obtain ⟨i, hi, rfl⟩ := hg
    obtain ⟨j, hj, h⟩ := hg'
    obtain ⟨a1, a2⟩ := piece_sub hw (hB.proper e he) hi
    obtain ⟨b1, b2⟩ := piece_sub hw (hB.proper e' he') hj
    have a3 := cut_strict hw (hB.proper e he) (Nat.lt_succ_self i)
    rw [Prod.ext_iff] at h
    simp only at h
    rw [h.1] at b1
    rw [h.2] at b2
    exact disjoint_left.mp (hB.disjoint he he' hne) (⟨a1, a3.trans_le a2⟩ : cut w e i ∈ Ico e.1 e.2)
      ⟨b1, a3.trans_le b2⟩

theorem binValue_eq (hf : Continuous f) (X : Fin n → ℝ) (hlr : l < r) :
    binValue f X l r = massErr f X l r ^ 2 / (r - l) - (prim f r - prim f l) ^ 2 / (r - l) := by
  rw [binValue, setIntegral_Ico_eq hlr.le, ← prim_sub hf, massErr]; ring

/-- The price of one bin. -/
theorem cut_value {S : ℝ} {D : ℝ → ℝ} (hf : Continuous f) (hw : 0 < w) (hD : ErrBound f X w S D)
    (he : e.1 < e.2) :
    ∑ i ∈ Finset.range (pieces w e), binValue f X (cut w e i) (cut w e (i + 1)) ≤
      binValue f X e.1 e.2 + 4 / w ^ 2 * ∫ x in Ico e.1 e.2, D x := by
  have hI0 : 0 ≤ ∫ x in Ico e.1 e.2, D x := integral_nonneg hD.nonneg
  have hk := pieces_pos hw he
  rcases le_or_gt (e.2 - e.1) w with hle | hlt
  · have h1 : pieces w e = 1 := by
      refine le_antisymm (Nat.ceil_le.mpr ?_) hk
      rw [Nat.cast_one]; exact (div_le_one hw).mpr hle
    have h2 := cut_last hw he
    rw [h1] at h2 ⊢
    rw [Finset.sum_range_one, zero_add, h2, cut_zero]
    have : 0 ≤ 4 / w ^ 2 * ∫ x in Ico e.1 e.2, D x := by positivity
    linarith
  set k := pieces w e
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  set v := (e.2 - e.1) / k with hv
  have hv0 : 0 < v := piece_pos hw he
  have hv2 : w / 2 ≤ v := piece_ge hw hlt
  have hvw : v ≤ w := piece_le hw he
  have hm := cut_strict hw he
  let a (i : ℕ) : ℝ := prim f (cut w e (i + 1)) - prim f (cut w e i)
  have hsum : ∑ i ∈ Finset.range k, a i = prim f e.2 - prim f e.1 := by
    rw [Finset.sum_range_sub fun i => prim f (cut w e i), cut_last hw he, cut_zero]
  have h1 (i : ℕ) : binValue f X (cut w e i) (cut w e (i + 1)) ≤
      4 / w ^ 2 * (∫ x in cut w e i..cut w e (i + 1), D x) - a i ^ 2 / v := by
    have hlt := hm (Nat.lt_succ_self i)
    have hs : cut w e (i + 1) - cut w e i = v := cut_succ w e i
    rw [binValue_eq hf X hlt, hs]
    refine sub_le_sub_right ?_ _
    have h2 : v * massErr f X (cut w e i) (cut w e (i + 1)) ^ 2 ≤
        ∫ x in cut w e i..cut w e (i + 1), D x := by
      have h3 := intervalIntegral.integral_mono_on hlt.le
        (f := fun _ => massErr f X (cut w e i) (cut w e (i + 1)) ^ 2) (g := D)
        intervalIntegrable_const hD.int.intervalIntegrable fun x hx =>
          hD.bound x _ _ hlt.le (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
            (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
      rwa [intervalIntegral.integral_const, smul_eq_mul, hs] at h3
    set q := massErr f X (cut w e i) (cut w e (i + 1)) ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    calc q / v ≤ 4 / w ^ 2 * (v * q) := by
          rw [div_le_iff₀ hv0]
          have h5 : 1 ≤ 4 / w ^ 2 * v ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
          nlinarith
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    intervalIntegral.sum_integral_adjacent_intervals fun i _ => hD.int.intervalIntegrable,
    cut_zero, cut_last hw he, ← setIntegral_Ico_eq he.le, binValue_eq hf X he]
  have h2 : (prim f e.2 - prim f e.1) ^ 2 / (e.2 - e.1) ≤ (∑ i ∈ Finset.range k, a i ^ 2) / v := by
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := a)
    rw [hsum, Finset.card_range] at h3
    have h4 : e.2 - e.1 = k * v := by rw [hv]; field_simp
    rw [h4, div_le_div_iff₀ (by positivity) hv0]
    calc _ ≤ (k * ∑ i ∈ Finset.range k, a i ^ 2) * v := by gcongr
      _ = _ := by ring
  have h3 : 0 ≤ massErr f X e.1 e.2 ^ 2 / (e.2 - e.1) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- **Short bins cost at most 4 S/w.** -/
theorem refine_loss {S : ℝ} {D : ℝ → ℝ} (h : LineH1 f) (hw : 0 < w) (hD : ErrBound f X w S D)
    (hB : LineFit X B) : lineLoss f X (refine w B) ≤ lineLoss f X B + 4 / w * S := by
  rw [(refine_short hw hB).1.loss_eq h.density.integrable h.density.sq,
    hB.loss_eq h.density.integrable h.density.sq, refine_sum hw hB fun g => binValue f X g.1 g.2]
  have h1 := Finset.sum_le_sum fun e he => cut_value (lineH1_cont h) hw hD (hB.proper e he)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left ((bins_le hB hD.int hD.nonneg).trans hD.total)
    (show 0 ≤ 4 / w ^ 2 by positivity)
  have h3 : 4 / w ^ 2 * (w * S) = 4 / w * S := by field_simp
  linarith

/-- Rational knots stay rational. -/
theorem refine_rat (hB : ∀ e ∈ B, (∃ q : ℚ, (q:ℝ) = e.1) ∧ ∃ q : ℚ, (q:ℝ) = e.2) :
    ∀ e ∈ refine w B, (∃ q : ℚ, (q:ℝ) = e.1) ∧ ∃ q : ℚ, (q:ℝ) = e.2 := by
  intro g hg
  obtain ⟨e, he, i, -, rfl⟩ := mem_refine.mp hg
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hB e he
  have key (i : ℕ) : ∃ q : ℚ, (q:ℝ) = cut w e i :=
    ⟨a + (b - a) / pieces w e * i, by rw [cut, ← ha, ← hb]; push_cast; ring⟩
  exact ⟨key i, key (i + 1)⟩

end OracleCount.LineSlope
