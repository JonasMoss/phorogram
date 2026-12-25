module

public import TameBins.CriticalCutSup
import Mathlib.Tactic

/-!
# Count errors at all lengths, and the cost of a cut

`dev_dyadic`, `dev_scales` and `dev_short` bound the count errors between `v` and `s` for all `s` in
a set `S`, from bounds for the expected counts. Nothing depends on the side of `v`.
`cut_eq` is the split identity in terms of the count errors, also without sides.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Cut
open OracleCount OracleCount.LineCount

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {A B G R c t v s κ δ δ' h₀ : ℝ} {S : Set ℝ}
  {P Q : (Fin n → ℝ) → Prop}

/-! ### Events -/

theorem Rare.mono (h : Rare f n δ P) (hδ : δ ≤ δ') (hPQ : ∀ X, P X → Q X) : Rare f n δ' Q :=
  (measure_mono (ofPred_subset_ofPred.2 fun X hX hP => hX (hPQ X hP))).trans
    (h.trans (ENNReal.ofReal_le_ofReal hδ))

theorem Rare.and (h : Rare f n δ P) (h' : Rare f n δ' Q) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    Rare f n (δ + δ') fun X => P X ∧ Q X := by
  unfold Rare
  rw [ENNReal.ofReal_add hδ hδ']
  refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans (add_le_add h h'))
  exact not_and_or.1 hX

theorem Rare.true : Rare f n 0 fun _ => True := by simp [Rare]

/-! ### All lengths at once -/

/-- The expected count is at most `G g` and the bound for the squared error is `c g²`. -/
theorem dev_dyadic (hA : MaxIneq A) (hf : Density f) (hG : 0 < G) (hc : 0 < c) {g : ℝ → ℝ}
    (h : ∀ s ∈ S, 1 ≤ g s ∧ pop f n v s ≤ G * g s) :
    Rare f n (4 * A * G / c) fun X => ∀ s ∈ S, dev f X v s ^ 2 ≤ c * g s ^ 2 := by
  have hA0 := hA.1
  have h1 (j : ℕ) := hA.2 f hf n v (G * 2 ^ (j + 1)) (c * 4 ^ j) (by positivity) (by positivity)
  have hsub : {X : Fin n → ℝ | ¬∀ s ∈ S, dev f X v s ^ 2 ≤ c * g s ^ 2} ⊆
      ⋃ j : ℕ, {X | ¬∀ s, pop f n v s ≤ G * 2 ^ (j + 1) → dev f X v s ^ 2 ≤ c * 4 ^ j} := by
    intro X hX
    by_contra h2
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at h2
    refine hX fun s hs => ?_
    obtain ⟨h3, h4⟩ := h s hs
    obtain ⟨j, h5, h6⟩ := exists_nat_pow_near h3 one_lt_two
    refine (h2 j s (h4.trans (by gcongr))).trans ?_
    have : (4:ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; gcongr
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((tsum_le_tsum h1).trans ?_))
  have e (j : ℕ) : A * (G * 2 ^ (j + 1)) / (c * 4 ^ j) = 2 * A * G / c * (1 / 2) ^ j := by
    have : (4:ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    rw [this, pow_succ, one_div, inv_pow]; field_simp
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The error is small relative to the expected count. -/
theorem dev_rel (hA : MaxIneq A) (hf : Density f) {q η : ℝ} (hq : 0 < q) (hη : 0 < η) :
    Rare f n (4 * A / (η * q)) fun X => ∀ s, q ≤ pop f n v s →
      dev f X v s ^ 2 ≤ η * pop f n v s ^ 2 := by
  refine (dev_dyadic hA hf (S := {s | q ≤ pop f n v s}) (v := v) (n := n)
    (g := fun s => pop f n v s / q) hq (c := η * q ^ 2) (by positivity) fun s hs =>
      ⟨(one_le_div hq).2 hs, by rw [mul_div_cancel₀ _ hq.ne']⟩).mono
    (le_of_eq (by field_simp)) fun X hX s hs => (hX s hs).trans (le_of_eq (by field_simp))

/-- Lengths at least `t`, if the expected count grows like the root of the length. -/
theorem dev_long (hA : MaxIneq A) (hf : Density f) (hG : 0 < G) (hc : 0 < c) (ht : 0 < t)
    (h : ∀ s ∈ S, t ≤ |s - v| ∧ pop f n v s ≤ G * √(|s - v| / t)) :
    Rare f n (4 * A * G / (c * t)) fun X => ∀ s ∈ S, dev f X v s ^ 2 ≤ c * |s - v| := by
  refine (dev_dyadic hA hf (g := fun s => √(|s - v| / t)) hG (c := c * t) (by positivity)
    fun s hs => ⟨Real.one_le_sqrt.2 ((one_le_div ht).2 (h s hs).1), (h s hs).2⟩).mono le_rfl
    fun X hX s hs => (hX s hs).trans (le_of_eq ?_)
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- `J` scales, if the expected count is at most a multiple of the length. -/
theorem dev_scales (hA : MaxIneq A) (hf : Density f) (hG : 0 < G) (hc : 0 < c) (h0 : 0 < h₀)
    (hR : 1 ≤ R) (v : ℝ) (J : ℕ) : Rare f n (J * (A * G * R / c)) fun X => ∀ s, h₀ < |s - v| →
      |s - v| ≤ h₀ * R ^ J → pop f n v s ≤ G * |s - v| → dev f X v s ^ 2 ≤ c * |s - v| := by
  have hA0 := hA.1
  have hR0 : 0 < R := one_pos.trans_le hR
  induction J with
  | zero => exact Rare.true.mono (by simp) fun X _ s h1 h2 => by simp at h2; linarith
  | succ J ih =>
    have h1 := hA.2 f hf n v (G * (h₀ * R ^ (J + 1))) (c * (h₀ * R ^ J)) (by positivity)
      (by positivity)
    refine (ih.and h1 (by positivity) (by positivity)).mono (le_of_eq ?_) ?_
    · push_cast; rw [pow_succ]; field_simp
    · rintro X ⟨g1, g2⟩ s h2 h3 h4
      rcases le_total |s - v| (h₀ * R ^ J) with h5 | h5
      · exact g1 s h2 h5 h4
      · exact (g2 s (h4.trans (by gcongr))).trans (by gcongr)

/-- The number of observations between `v` and `s` is zero, if error and expected count are small. -/
theorem dev_eq_pop (h1 : dev f X v s ^ 2 ≤ 1 / 4) (h2 : pop f n v s ≤ 1 / 4) :
    dev f X v s ^ 2 = pop f n v s ^ 2 := by
  have h3 : |dev f X v s| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have h4 : |n * (dist f s - dist f v)| ≤ 1 / 4 := by
    rw [abs_mul, Nat.abs_cast]; exact h2
  have h5 : dev f X v s = ((FreeCuts.below X s : ℝ) - FreeCuts.below X v) -
      n * (dist f s - dist f v) := by unfold dev; ring
  have h6 : ((FreeCuts.below X s : ℤ) - FreeCuts.below X v) = 0 := by
    rw [← Int.abs_lt_one_iff]
    have : |((FreeCuts.below X s : ℝ) - FreeCuts.below X v)| < 1 := by
      rw [h5] at h3
      rw [abs_le] at h3 h4
      rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have h7 : ((FreeCuts.below X s : ℝ) - FreeCuts.below X v) = 0 := by exact_mod_cast h6
  rw [h5, h7, zero_sub, neg_sq, pop, mul_pow, mul_pow, sq_abs]

/-- Lengths at most `t`. The strength is `R^6`. -/
theorem dev_short (hA : MaxIneq A) (hf : Density f) (hB : 0 < B) (hκ : 0 < κ) (ht : 0 < t)
    (hR : 1 ≤ R) (h1 : 4 * B ≤ R ^ 2) (h2 : B ^ 2 ≤ κ * R ^ 4) (v : ℝ) :
    Rare f n ((8 * A * B / κ + 4 * A * B) / R) fun X => ∀ s, |s - v| ≤ t →
      pop f n v s ≤ B * R ^ 6 / t * |s - v| → dev f X v s ^ 2 ≤ κ * R ^ 8 / t * |s - v| := by
  have hA0 := hA.1
  have hR0 : 0 < R := one_pos.trans_le hR
  have h3 := hA.2 f hf n v (B / R ^ 2) (1 / 4) (by positivity) (by norm_num)
  have h4 := dev_scales (n := n) hA hf (G := B * R ^ 6 / t) (c := κ * R ^ 8 / t) (h₀ := t / R ^ 8)
    (by positivity) (by positivity) (by positivity) hR v 8
  refine (h4.and h3 (by positivity) (by positivity)).mono ?_ ?_
  · have e : 8 * (A * (B * R ^ 6 / t) * R / (κ * R ^ 8 / t)) = 8 * A * B / κ / R := by
      field_simp
    have e2 : A * (B / R ^ 2) / (1 / 4) = 4 * A * B / R ^ 2 := by ring
    push_cast
    rw [e, e2, add_div]
    gcongr
    exact le_self_pow₀ hR two_ne_zero
  · rintro X ⟨g1, g2⟩ s h5 h6
    rcases lt_or_ge (t / R ^ 8) |s - v| with h7 | h7
    · exact g1 s h7 (by rw [div_mul_cancel₀ _ (by positivity)]; exact h5) h6
    have h8 : B * R ^ 6 / t * |s - v| ≤ B / R ^ 2 := by
      calc _ ≤ B * R ^ 6 / t * (t / R ^ 8) := by gcongr
        _ = _ := by field_simp
    have h9 : B / R ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [dev_eq_pop (g2 s (h6.trans h8)) ((h6.trans h8).trans h9)]
    calc pop f n v s ^ 2 ≤ (B * R ^ 6 / t * |s - v|) ^ 2 := pow_le_pow_left₀ pop_nonneg h6 2
      _ = B ^ 2 * (R ^ 12 / t ^ 2 * |s - v|) * |s - v| := by ring
      _ ≤ B ^ 2 * (R ^ 12 / t ^ 2 * (t / R ^ 8)) * |s - v| := by gcongr
      _ = B ^ 2 * (R ^ 4 / t * |s - v|) := by field_simp
      _ ≤ κ * R ^ 4 * (R ^ 4 / t * |s - v|) := by gcongr
      _ = _ := by ring

/-! ### The split identity -/

/-- `n²` times the value of the bin between `x` and `y`, in any order. -/
def val (f : ℝ → ℝ) (X : Fin n → ℝ) (x y : ℝ) : ℝ :=
  (dev f X x y ^ 2 - pop f n x y ^ 2) / |x - y|

theorem val_comm (f : ℝ → ℝ) (X : Fin n → ℝ) (x y : ℝ) : val f X x y = val f X y x := by
  rw [val, val, dev_comm, neg_sq, pop_comm, abs_sub_comm]

theorem val_eq (hf : Density f) (X : Fin n → ℝ) {x y : ℝ} (h : x < y) :
    n ^ 2 * binValue f X x y = val f X x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [val, dev, pop, FreeCuts.below]
  have h1 := massErr_below hf hn X h.le
  have h2 : dist f y - dist f x = ∫ t in Ico x y, f t := by
    rw [dist, dist, hf.cdf_diff, intervalIntegral.integral_of_le h.le, integral_Ico_eq_integral_Ioc]
  have h3 : dev f X x y = n * (sampleMass X x y - (dist f y - dist f x)) := by
    rw [dev, dist, dist, ← h1, massErr, prim_diff hf.integrable, ← hf.cdf_diff]
  have h4 : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
  rw [val, h3, h4, pop, mul_pow (n:ℝ) |_|, sq_abs, h2, binValue]
  ring

/-- **The split identity.** -/
theorem cut_eq (hf : Density f) (X : Fin n → ℝ) {l v r : ℝ} (hl : l < v) (hr : v < r) :
    n ^ 2 * cutCost f X l v r = val f X v l + val f X v r - val f X l r := by
  rw [cutCost, mul_sub, mul_add, val_eq hf X hl, val_eq hf X hr, val_eq hf X (hl.trans hr),
    val_comm f X l v]

theorem dev_add (f : ℝ → ℝ) (X : Fin n → ℝ) (x y z : ℝ) :
    dev f X x z = dev f X x y + dev f X y z := by unfold dev; ring

/-- `v` lies between `a` and `b`. -/
def Mid (a v b : ℝ) : Prop := a < v ∧ v < b ∨ b < v ∧ v < a

theorem Mid.pop (h : Mid s v t) (f : ℝ → ℝ) (n : ℕ) : pop f n s t = pop f n v s + pop f n v t := by
  rw [Cut.pop, Cut.pop, Cut.pop, ← mul_add]
  congr 1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := dist_mono f h1.le
    have := dist_mono f h2.le
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  · have := dist_mono f h1.le
    have := dist_mono f h2.le
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem Mid.pos (h : Mid s v t) : 0 < |s - v| ∧ 0 < |t - v| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨abs_pos.2 (sub_ne_zero.2 h1.ne), abs_pos.2 (sub_ne_zero.2 h2.ne')⟩
  · exact ⟨abs_pos.2 (sub_ne_zero.2 h2.ne'), abs_pos.2 (sub_ne_zero.2 h1.ne)⟩

theorem Mid.len (h : Mid s v t) : |s - t| = |s - v| + |t - v| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]; ring
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]; ring

/-- **The cost of a cut**, without an order of the two ends. The last term is the gain. -/
theorem split_le {a b : ℝ} (h : Mid a v b) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    val f X v a + val f X v b - val f X a b ≤ |a - v| * |b - v| / (|a - v| + |b - v|) *
      (2 * (dev f X v a / |a - v|) ^ 2 + 2 * (dev f X v b / |b - v|) ^ 2 -
        (pop f n v a / |a - v| - pop f n v b / |b - v|) ^ 2) := by
  have ha : 0 < |a - v| := h.pos.1
  have hb : 0 < |b - v| := h.pos.2
  have hd : dev f X a b = dev f X v b - dev f X v a := by unfold dev; ring
  rw [val, val, val, h.pop, h.len, hd, abs_sub_comm v a, abs_sub_comm v b]
  generalize |a - v| = p at *
  generalize |b - v| = q at *
  generalize dev f X v a = x at *
  generalize dev f X v b = y at *
  generalize Cut.pop f n v a = z at *
  generalize Cut.pop f n v b = w at *
  rw [← sub_nonneg]
  have : p * q / (p + q) * (2 * (x / p) ^ 2 + 2 * (y / q) ^ 2 - (z / p - w / q) ^ 2) -
      ((x ^ 2 - z ^ 2) / p + (y ^ 2 - w ^ 2) / q - ((y - x) ^ 2 - (z + w) ^ 2) / (p + q)) =
      p * q / (p + q) * (x / p - y / q) ^ 2 := by
    field_simp; ring
  rw [this]; positivity

end TameBins.Profile.Tails.Cut
