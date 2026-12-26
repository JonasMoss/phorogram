module

public import TameBins.GapLastInterface
public import TameBins.EdgePole
public import TameBins.EdgeNoise
public import TameBins.EdgeSparseCell
public import TameBins.EnvelopeZone
public import TameBins.ZoneCuts
import Mathlib.Tactic

/-!
# A knot next to a pole

All best histograms have a knot in `[0,x]`, if the mass of `[0,x/2]` is large compared with `B`
(`Guard.knot`). `Edge.poleKnot` needs a mass of the order of `log² n` for this. Here the counts
from the pole on are close to the mass up to a small multiple of the mass plus `B` (`Guard`), and
this holds with a probability near 1 for a fixed `B` (`guard_event`).

If there is no knot in `[0,x]`, a bin `[p,r)` lies over it. Let `q = r/2`, and let `A` be the mean
of the mass on `[0,q]`. On `[q,r]` the mean is at most `A/8`. If the height of the bin on `[p,q]`
is at least `A/3`, a cut at `q` lowers the loss. If it is less, then `p` is far to the left, the
height on `[p,0]` is less than `A/3`, and that on `[0,r]` is nearly `A/2`. So a cut at `0` lowers
the loss (`one_cut`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Last.Tip
open FreeCuts (Knot below upto)
open Edge (mass price total Slow mass_mono)
open OracleCount (Batch draw poissonSample countIn)
open OracleCount.CLT (countField countIn_field countField_mono countField_le countIn_mono)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {X : Fin n → ℝ} {B b x : ℝ} {z : Knot} {s : List Knot}

/-! ### One cut -/

/-- The gain of a cut: compare heights and energies on both sides. -/
theorem cut_gain {c₁ c₂ h₁ h₂ v₁ v₂ : ℝ} (h1 : 0 < h₁) (h2 : 0 < h₂) (hc : c₂ * h₁ < c₁ * h₂)
    (he : (c₁ - 2 * v₁) * h₂ < (c₂ - 2 * v₂) * h₁) :
    c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂ <
      (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) := by
  have e : (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) -
      (c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂) =
      (c₁ * h₂ - c₂ * h₁) * ((c₂ - 2 * v₂) * h₁ - (c₁ - 2 * v₁) * h₂) /
        (h₁ * h₂ * (h₁ + h₂)) := by
    field_simp; ring
  have : 0 < (c₁ * h₂ - c₂ * h₁) * ((c₂ - 2 * v₂) * h₁ - (c₁ - 2 * v₁) * h₂) /
      (h₁ * h₂ * (h₁ + h₂)) :=
    div_pos (mul_pos (sub_pos.2 hc) (sub_pos.2 he)) (by positivity)
  linarith

/-- The same with the larger height on the right. -/
theorem cut_gain' {c₁ c₂ h₁ h₂ v₁ v₂ : ℝ} (h1 : 0 < h₁) (h2 : 0 < h₂) (hc : c₁ * h₂ < c₂ * h₁)
    (he : (c₂ - 2 * v₂) * h₁ < (c₁ - 2 * v₁) * h₂) :
    c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂ <
      (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) := by
  have := cut_gain h2 h1 hc he
  rwa [add_comm c₂ c₁, add_comm v₂ v₁, add_comm h₂ h₁, add_comm (c₂ * _ / _)] at this

/-- The count `c` is close to the mass `v`. -/
def Close (B c v : ℝ) : Prop := 31 / 32 * v - B ≤ c ∧ c ≤ 33 / 32 * v + B

/-- **One cut is enough.** The bin has the counts `x` to the left of the pole, `y` in `[0,q]` and
`z` in `[0,2q]`, with the masses `L`, `M` and `M + w`. Its left end is at `-s`. -/
theorem one_cut {q s x y z L M w : ℝ} (hq : 0 < q) (hs : 0 < s) (hx0 : 0 ≤ x) (hyz : y ≤ z)
    (hL : Close B x L) (hy : Close B y M) (hz : Close B z (M + w)) (hw0 : 0 ≤ w) (hw : w ≤ M / 8)
    (hBM : 64 * B ≤ M) (hM : 0 < M) :
    ((z - y) * (s + q) < (x + y) * q ∧
      (x + y - 2 * (L + M)) * q < (z - y - 2 * w) * (s + q)) ∨
    (x * (2 * q) < z * s ∧ (z - 2 * (M + w)) * s < (x - 2 * L) * (2 * q)) := by
  obtain ⟨a1, a2⟩ := hL
  obtain ⟨b1, b2⟩ := hy
  obtain ⟨c1, c2⟩ := hz
  have hsq : 0 < s + q := by linarith
  rcases le_or_gt (M / 3 * (s + q)) ((x + y) * q) with h | h
  · left
    constructor
    · have k : z - y < M / 3 := by linarith
      exact (mul_lt_mul_of_pos_right k hsq).trans_le h
    · have k1 : (-(M / 4)) * (s + q) ≤ (z - y - 2 * w) * (s + q) :=
        mul_le_mul_of_nonneg_right (by linarith) hsq.le
      have k2 : 7 / 8 * (x + y) - M / 24 ≤ 2 * (L + M) - (x + y) := by linarith
      have k3 := mul_le_mul_of_nonneg_right k2 hq.le
      have k4 : 0 < M * s := by positivity
      have k5 : 0 < M * q := by positivity
      nlinarith
  · right
    have k0 : 61 / 64 * M ≤ y := by linarith
    have k1 : 61 / 64 * (M * q) ≤ y * q := by nlinarith
    have k6 : (0 : ℝ) < M * q := by positivity
    have k2 : 0 ≤ x * q := by positivity
    have k3 : x * q < M / 3 * (s + q) - 61 / 64 * (M * q) := by nlinarith
    have k4 : 61 / 64 * (M * s) ≤ z * s := by nlinarith
    have k5 : (z - 2 * (M + w)) * s ≤ -(61 / 64 * M) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    have k7 : (2 * L - x) * q ≤ (9 / 8 * x + M / 24) * q :=
      mul_le_mul_of_nonneg_right (by linarith) hq.le
    constructor <;> nlinarith

/-! ### The knot -/

/-- The counts from the pole on are close to the mass. -/
structure Guard (f : ℝ → ℝ) (X : Fin n → ℝ) (B b : ℝ) : Prop where
  left : ∀ z : Knot, z.1 < 0 → below X z.1 ≤ z.2 → z.2 ≤ upto X z.1 →
    Close B ((below X 0 : ℝ) - z.2) (-mass f n z.1)
  right : ∀ z : Knot, 0 < z.1 → z.1 ≤ b → below X z.1 ≤ z.2 → z.2 ≤ upto X z.1 →
    Close B ((z.2 : ℝ) - below X 0) (mass f n z.1)

/-- **All best histograms have a knot in `[0,x]`.** -/
theorem Guard.knot (h : Guard f X B b) (hf : Density f) (hs : Slow f (Icc 0 b)) (hD : IsDomain f D)
    (hn : 0 < n) (hx : 0 < x) (hB : 0 ≤ B) (hV : 64 * B < mass f n (x / 2))
    (hb : Gap.IsBest f D X s) (hw : ∃ w ∈ s, x < w.1 ∧ w.1 ≤ b) : ∃ z ∈ s, z.1 ∈ Icc 0 x := by
  by_contra! hno
  obtain ⟨w, hws, hxw, hwb⟩ := hw
  have hDb : Icc 0 b ⊆ D := by
    rw [← closure_Ioc (by linarith : (0 : ℝ) ≠ b)]
    refine hD.closed.closure_subset_iff.2 fun x hx => ?_
    by_contra hxD
    exact (hs.pos x ⟨hx.1.le, hx.2⟩ hx.1).ne' (hD.support x hxD)
  have knot {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ b) : (x, below X x) ∈ Gap.knots D X :=
    ⟨hDb ⟨h0, h1⟩, le_rfl, FreeCuts.below_le_upto X x⟩
  have hm0 : mass f n 0 = 0 := by simp [mass]
  obtain ⟨g1, g2, g3, g4, g5⟩ := FlatPiece.core_iff.1 hb.1
  obtain ⟨u, m, v, rfl, k1, k2, k3⟩ := FlatPiece.three_parts 0 x g2
  obtain rfl : m = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha =>
    hno a (by simp [ha]) (k2 a ha)
  rw [List.nil_append] at *
  -- the first knot `r` to the right
  have hwv : w ∈ v := by
    rcases List.mem_append.1 hws with k | k
    · linarith [k1 w k]
    · exact k
  obtain ⟨r, v, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hwv)
  have hxr := k3 r (by simp)
  have hrb : r.1 ≤ b := by
    rcases List.mem_cons.1 hwv with rfl | k
    · exact hwb
    · exact ((List.pairwise_cons.1 (List.pairwise_append.1 g2).2.1).1 w k).1.le.trans hwb
  obtain ⟨-, r1, r2⟩ := g3 r (by simp)
  have hr0 : 0 < r.1 := hx.trans hxr
  set q := r.1 / 2 with hq
  have hq0 : 0 < q := by positivity
  have hrq : r.1 = 2 * q := by rw [hq]; ring
  have hM : 64 * B < mass f n q := hV.trans_le (mass_mono hf n (by linarith))
  have hM0 : 0 < mass f n q := by linarith
  have cz := h.right r hr0 hrb r1 r2
  have cy := h.right (q, below X q) hq0 (by dsimp only; linarith) le_rfl
      (FreeCuts.below_le_upto X q)
  dsimp only at cy
  have hyz : below X q ≤ r.2 := (FreeCuts.below_mono X (by linarith)).trans r1
  have hyz' : (below X q : ℝ) ≤ r.2 := by exact_mod_cast hyz
  have hw1 := Edge.Pole.mean_right hf hs hq0 (by linarith : q ≤ r.1) hrb n
  have hw2 : mass f n r.1 - mass f n q ≤ mass f n q / 8 := by
    refine hw1.trans (le_of_eq ?_)
    rw [show r.1 - q = q by linarith]; field_simp
  have hw0 : 0 ≤ mass f n r.1 - mass f n q := sub_nonneg.2 (mass_mono hf n (by linarith))
  have cz' : Close B ((r.2 : ℝ) - below X 0) (mass f n q + (mass f n r.1 - mass f n q)) := by
    rwa [add_sub_cancel]
  have hv : ∀ a ∈ r :: v, r.1 ≤ a.1 := fun a ha => by
    rcases List.mem_cons.1 ha with rfl | k
    · exact le_rfl
    · exact ((List.pairwise_cons.1 (List.pairwise_append.1 g2).2.1).1 a k).1.le
  have better {z : Knot} (hz : z ∈ Gap.knots D X) (h1 : ∀ a ∈ u, a.1 < z.1) (h2 : z.1 < r.1)
      (hu : u = [] → ¬ BddBelow D) :
      total (mass f n) (u ++ r :: v) ≤ total (mass f n) (u ++ z :: r :: v) := by
    have := hb.2 _ (FlatPiece.core_insert hb.1 hz h1 (fun a ha => h2.trans_le (hv a ha)) hu
      (by simp))
    rwa [Edge.loss_eq hf.integrable hn, Edge.loss_eq hf.integrable hn,
      div_le_div_iff_of_pos_right (by positivity)] at this
  rcases List.eq_nil_or_concat u with rfl | ⟨u, p, rfl⟩
  · -- the bin is infinite
    have hu : ¬ BddBelow D := by
      refine (g4 r (by simp)).resolve_left fun h1 => ?_
      have := cz.1
      have k : (0 : ℝ) ≤ below X 0 := Nat.cast_nonneg _
      rw [h1] at this
      push_cast at this
      linarith
    have := better (knot le_rfl (hr0.le.trans hrb)) (by simp) hr0 fun _ => hu
    have k : price (mass f n) (0, below X 0) r < 0 := by
      unfold price
      dsimp only
      rw [hm0, sub_zero, sub_zero]
      obtain ⟨c1, c2⟩ := cz
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hr0
    simp only [List.nil_append, total] at this
    linarith
  · rw [List.concat_eq_append] at *
    have hp := k1 p (by simp)
    obtain ⟨-, p1, p2⟩ := g3 p (by simp)
    have cx := h.left p hp p1 p2
    have hx0 : (0 : ℝ) ≤ (below X 0 : ℝ) - p.2 :=
      sub_nonneg.2 (by exact_mod_cast p2.trans (FreeCuts.upto_le_below X hp))
    have e (w : List Knot) : u ++ [p] ++ w = u ++ p :: w := by simp
    have hup : ∀ a ∈ u ++ [p], a.1 < 0 := k1
    have one {z : Knot} (hz : z ∈ Gap.knots D X) (h1 : 0 ≤ z.1) (h2 : z.1 < r.1) :
        price (mass f n) p r ≤ price (mass f n) p z + price (mass f n) z r := by
      have := better hz (fun a ha => (hup a ha).trans_le h1) h2 (by simp)
      rw [e, e, Edge.Pole.total_append, Edge.Pole.total_append _ p (z :: r :: v)] at this
      simp only [total] at this
      linarith
    have o1 := one (knot hq0.le (by linarith)) hq0.le (by dsimp only; linarith)
    have o2 := one (knot le_rfl (hr0.le.trans hrb)) le_rfl hr0
    rcases one_cut hq0 (neg_pos.2 hp) hx0 (sub_le_sub_right hyz' _) cx cy cz' hw0 hw2 hM.le hM0
      with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := cut_gain (by linarith) hq0 h1 h2
      refine absurd o1 (not_le.2 ?_)
      convert this using 1 <;> unfold price
      · congr 2
        · congr 1 <;> ring
        · ring
        · congr 1 <;> ring
        · rw [hrq]; ring
      · congr 1
        · ring
        · rw [hrq]; ring
    · have := cut_gain' (neg_pos.2 hp) (by linarith : 0 < 2 * q) h1 h2
      refine absurd o2 (not_le.2 ?_)
      convert this using 1 <;> unfold price <;> try rw [hm0]
      · dsimp only; rw [hrq]; congr 2 <;> ring
      · rw [hrq]; congr 1 <;> ring

/-! ### The probability -/

theorem approx {g : ℝ → ℝ} (hg : Continuous g) {x y c : ℝ} (h : x < y) :
    ((∀ q : ℚ, x < q → (q : ℝ) < y → g q ≤ c) → g x ≤ c) ∧
      ((∀ q : ℚ, x < q → (q : ℝ) < y → g q ≤ c) → g y ≤ c) := by
  constructor <;> intro H <;> by_contra! hlt
  · obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (((hg.tendsto x).eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds |>.and
        (Ioo_mem_nhdsGT h))
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x < u from hu)
    obtain ⟨h2, h3⟩ := hs ⟨q1, q2⟩
    exact h2.not_ge (H q h3.1 h3.2)
  · obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (((hg.tendsto y).eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds |>.and
        (Ioo_mem_nhdsLT h))
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show u < y from hu)
    obtain ⟨h2, h3⟩ := hs ⟨q1, q2⟩
    exact h2.not_ge (H q h3.1 h3.2)

/-- The counts to the left of 0. -/
def SideL (f : ℝ → ℝ) (n : ℕ) (B : ℝ) : Set Batch :=
  {w | Edge.Sparse.GuardL f n univ 0 (33 / 32) B w} ∩ ⋂ q : ℚ, {w | (q : ℝ) < 0 →
    31 / 32 * (mass f n 0 - mass f n q) - B ≤ countIn (Ico (q : ℝ) 0) w}

/-- The counts to the right of 0, up to `b`. -/
def SideR (f : ℝ → ℝ) (n : ℕ) (B b : ℝ) : Set Batch :=
  {w | Edge.Sparse.GuardR f n (Icc 0 b) 0 (33 / 32) B w} ∩ ⋂ q : ℚ, {w | 0 < (q : ℝ) → (q : ℝ) ≤ b →
    31 / 32 * (mass f n q - mass f n 0) - B ≤ countIn (Ico 0 (q : ℝ)) w}

theorem count_ge_meas {S J : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ J) (M : ℝ) :
    MeasurableSet[countField J] {w | M ≤ (countIn S w : ℝ)} :=
  countIn_field hS h (.of_discrete : MeasurableSet {k : ℕ | M ≤ (k : ℝ)})

theorem sideL_meas (hf : Density f) (n : ℕ) (B : ℝ) :
    MeasurableSet[countField (Iio 0)] (SideL f n B) := by
  refine @MeasurableSet.inter _ (countField (Iio 0)) _ _ (countField_mono inter_subset_right _
    (Edge.Sparse.guardL_meas hf ordConnected_univ (mem_univ _)))
    (@MeasurableSet.iInter _ _ (countField (Iio 0)) _ _ fun q => ?_)
  by_cases h : (q : ℝ) < 0
  · simp only [h, true_imp_iff]
    exact count_ge_meas measurableSet_Ico Ico_subset_Iio_self _
  · simp only [h, false_imp_iff]
    exact @MeasurableSet.univ _ (countField (Iio 0))

theorem sideR_meas (hf : Density f) (n : ℕ) (B : ℝ) (hb : 0 ≤ b) :
    MeasurableSet[countField (Icc 0 b)] (SideR f n B b) := by
  refine @MeasurableSet.inter _ (countField (Icc 0 b)) _ _ (countField_mono inter_subset_left _
    (Edge.Sparse.guardR_meas hf ordConnected_Icc ⟨le_rfl, hb⟩))
    (@MeasurableSet.iInter _ _ (countField (Icc 0 b)) _ _ fun q => ?_)
  by_cases h : 0 < (q : ℝ) ∧ (q : ℝ) ≤ b
  · simp only [h.1, h.2, true_imp_iff]
    exact count_ge_meas measurableSet_Ico
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right h.2)) _
  · have e : {w : Batch | 0 < (q : ℝ) → (q : ℝ) ≤ b →
        31 / 32 * (mass f n q - mass f n 0) - B ≤ countIn (Ico 0 (q : ℝ)) w} = univ :=
      eq_univ_of_forall fun w h1 h2 => absurd ⟨h1, h2⟩ h
    rw [e]; exact @MeasurableSet.univ _ (countField (Icc 0 b))

theorem side_prob (hf : Density f) (n : ℕ) (hB : 0 ≤ B) :
    (poissonSample (law f) n).real (SideL f n B)ᶜ ≤ 4 * Real.exp (-(B / 32)) ∧
      (poissonSample (law f) n).real (SideR f n B b)ᶜ ≤ 4 * Real.exp (-(B / 32)) := by
  obtain ⟨h1, h2⟩ := Edge.lineBound f n 0 B (1 / 32) hf hB (by norm_num) (by norm_num)
  have two {E F G : Set Batch} (hE : poissonSample (law f) n E ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 32 * B)))) (hF : poissonSample (law f) n F ≤
      ENNReal.ofReal (2 * Real.exp (-((33 / 32 - 1) * B)))) (hG : G ⊆ E ∪ F) :
      (poissonSample (law f) n).real G ≤ 4 * Real.exp (-(B / 32)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hG).trans
      ((measure_union_le _ _).trans ((add_le_add hE hF).trans_eq ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show (33 / 32 - 1) * B = B / 32 by ring, show 1 / 32 * B = B / 32 by ring]; ring
  constructor
  · refine two h2 (Edge.Sparse.guardL_le (J := univ) (c := 0) (ρ := 33 / 32) Edge.lineBound hf hB
      (by norm_num) (by norm_num)) fun w hw => ?_
    simp only [SideL, mem_compl_iff, mem_inter_iff, mem_iInter, not_and_or, not_forall] at hw
    rcases hw with hw | ⟨q, hq⟩
    · exact .inr hw
    · simp only [mem_ofPred_eq] at hq; push Not at hq
      refine .inl ⟨q, hq.1.le, ?_⟩
      rw [abs_sub_comm]
      exact le_trans (by linarith [hq.2]) (le_abs_self _)
  · refine two h1 (Edge.Sparse.guardR_le (J := Icc 0 b) (d := 0) (ρ := 33 / 32) Edge.lineBound hf hB
      (by norm_num) (by norm_num)) fun w hw => ?_
    simp only [SideR, mem_compl_iff, mem_inter_iff, mem_iInter, not_and_or, not_forall] at hw
    rcases hw with hw | ⟨q, hq⟩
    · exact .inr hw
    · simp only [mem_ofPred_eq] at hq; push Not at hq
      refine .inl ⟨q, hq.1.le, ?_⟩
      rw [abs_sub_comm]
      exact le_trans (by linarith [hq.2.2]) (le_abs_self _)

theorem guard_of (hf : Density f) (h0 : ∀ i, X i ≠ 0) (h1 : draw n X ∈ SideL f n B)
    (h2 : draw n X ∈ SideR f n B b) : Guard f X B b := by
  have hm0 : mass f n 0 = 0 := by simp [mass]
  have hc := Edge.Sparse.cont hf n
  have ico {a c : ℝ} (h : a ≤ c) :
      (countIn (Ico a c) (draw n X) : ℝ) = (below X c : ℝ) - below X a := by
    rw [OracleCount.CLT.count_ico _ h]
    exact congrArg₂ _ (congrArg _ (Edge.Sparse.below_eq X c))
      (congrArg _ (Edge.Sparse.below_eq X a))
  obtain ⟨l1, l2⟩ := h1
  obtain ⟨r1, r2⟩ := h2
  rw [mem_iInter] at l2 r2
  refine ⟨fun z hz k1 k2 => ⟨?_, ?_⟩, fun z hz hzb k1 k2 => ⟨?_, ?_⟩⟩
  · refine (approx (g := fun x => 31 / 32 * -mass f n x - B) (by fun_prop) hz).1 fun q q1 q2 => ?_
    have a1 := l2 q q2
    rw [ico q2.le, hm0, zero_sub] at a1
    have a2 : (z.2 : ℝ) ≤ below X q := by exact_mod_cast k2.trans (FreeCuts.upto_le_below X q1)
    linarith
  · have a1 := l1 z.1 (mem_univ _) hz.le
    rw [ico hz.le, hm0, zero_sub] at a1
    have a2 : (below X z.1 : ℝ) ≤ z.2 := by exact_mod_cast k1
    linarith
  · refine (approx (g := fun x => 31 / 32 * mass f n x - B) (by fun_prop) hz).2 fun q q1 q2 => ?_
    have a1 := r2 q q1 (q2.le.trans hzb)
    rw [ico q1.le, hm0, sub_zero] at a1
    have a2 : (below X q : ℝ) ≤ z.2 := by exact_mod_cast (FreeCuts.below_mono X q2.le).trans k1
    linarith
  · have a1 := r1 z.1 ⟨hz.le, hzb⟩ hz.le
    rw [hm0, sub_zero] at a1
    have a3 : countIn (Iic z.1) (draw n X) = countIn (Iic 0) (draw n X) +
        countIn (Ioc 0 z.1) (draw n X) := by
      have k3 : Disjoint (Iic (0 : ℝ)) (Ioc 0 z.1) := disjoint_left.2 fun y h h' => h'.1.not_ge h
      rw [← Iic_union_Ioc_eq_Iic hz.le, OracleCount.AlmostSure.countIn_union k3]
    have e1 : countIn (Iic z.1) (draw n X) = upto X z.1 := Edge.Sparse.upto_eq X z.1
    have e2 : countIn (Iic (0 : ℝ)) (draw n X) = below X 0 := by
      refine (Edge.Sparse.upto_eq X 0).trans ?_
      simp only [upto, below]
      congr 1
      exact Finset.filter_congr fun i _ => ⟨fun h => lt_of_le_of_ne h (h0 i), le_of_lt⟩
    rw [e1, e2] at a3
    have a2 : (z.2 : ℝ) ≤ below X 0 + countIn (Ioc 0 z.1) (draw n X) := by
      exact_mod_cast k2.trans a3.le
    linarith

/-- **The counts from the pole on are close to the mass**, with a probability near 1. -/
theorem guard_event (hf : Density f) (hb : 0 ≤ b) (h1 : (law f).real (Iio 0) < 1)
    (h2 : (law f).real (Icc 0 b) < 1) {η : ℝ} (hη : 0 < η) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      samples f n {X | ¬ Guard f X B b} ≤ ENNReal.ofReal η := by
  have := hf.prob
  obtain ⟨C₁, hC₁, T₁⟩ := Zone.Cut.transfer_event (sub_pos.2 h1)
  obtain ⟨C₂, hC₂, T₂⟩ := Zone.Cut.transfer_event (sub_pos.2 h2)
  have lim : Tendsto (fun B : ℝ => (C₁ + C₂) * (4 * Real.exp (-(B / 32)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 32 by norm_num))).const_mul ((C₁ + C₂) * 4)
    simpa [Function.comp_def, mul_assoc] using this
  obtain ⟨B, hB, hB0⟩ := ((lim.eventually_le_const hη).and (eventually_ge_atTop 0)).exists
  refine ⟨B, hB0, ?_⟩
  filter_upwards [T₁, T₂] with n t1 t2
  have hP := hf.prob_samples n
  obtain ⟨p1, p2⟩ := side_prob (b := b) hf n hB0
  have a1 := t1 (law f) (Iio 0) measurableSet_Iio le_rfl _
    (@MeasurableSet.compl _ _ (countField (Iio 0)) (sideL_meas hf n B))
  have a2 := t2 (law f) (Icc 0 b) measurableSet_Icc le_rfl _
    (@MeasurableSet.compl _ _ (countField (Icc 0 b)) (sideR_meas hf n B hb))
  have key : samples f n {X | ¬ Guard f X B b} ≤
      samples f n ({X | draw n X ∈ (SideL f n B)ᶜ} ∪ {X | draw n X ∈ (SideR f n B b)ᶜ}) := by
    refine measure_mono_ae ?_
    filter_upwards [Envelope.ae_ne hf n 0] with X hX hG
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_not] at hno
    exact hG (guard_of hf hX hno.1 hno.2)
  refine key.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 ?_)
  refine (measureReal_union_le _ _).trans ((add_le_add a1 a2).trans ?_)
  calc _ ≤ C₁ * (4 * Real.exp (-(B / 32))) + C₂ * (4 * Real.exp (-(B / 32))) := by gcongr
    _ ≤ η := by rw [← add_mul]; exact hB

end TameBins.Last.Tip
