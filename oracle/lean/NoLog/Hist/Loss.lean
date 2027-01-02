import NoLog.Hist.Place
import NoLog.Hist.Excess
import NoLog.Hist.Cheap

/-! # The mean loss of the best tree

The tree with the largest sum of gain minus fee is compared with any tree that is chosen with f known. At each interval the
loss is at most the cost in the second tree, five times the excess of the noise, and twice the difference of the two scores
(`node_loss`). The scores add up to at most 0. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace NoLog
open OracleCount SampleTree Survey OracleCount.PrunedTree
open TailCounts (hits)

variable {n : ℕ} {f : ℝ → ℝ}

/-- The level of I in the price. -/
def base (n : ℕ) (I : Node) : ℝ := (n:ℝ)^(4/3:ℝ) * len I ^ 2

/-- The step of the empirical law. -/
def raw (X : Sample n) (I : Node) : ℝ := diff X I / (n * len I)

/-- The price of a cut, divided by |I|. -/
def fee (X : Sample n) (I : Node) : ℝ := 5 * (price (base n I) (number X I) * number X I) / (n * len I)^2

/-- The noise of a cut that its price does not pay, divided by |I|. -/
def extra (f : ℝ → ℝ) (X : Sample n) (I : Node) : ℝ :=
  excess (base n I) (n * len I * step I f) (number X I) (diff X I) / (n * len I)^2

lemma extra_nonneg (X : Sample n) (I : Node) : 0 ≤ extra f X I := div_nonneg (le_max_right _ _) (sq_nonneg _)

lemma extra_ge (hn : 1 ≤ n) (X : Sample n) (I : Node) : (raw X I - step I f)^2 - 2/5 * fee X I ≤ extra f X I := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl := len_pos I
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rw [raw, fee]; field_simp

lemma node_loss {a s w r : ℝ} (P Q : Prop) [Decidable P] [Decidable Q] (h0 : 0 ≤ r) (hr : (a - s)^2 - 2/5 * w ≤ r) :
    ((if P then a else 0) - s)^2 ≤ (if Q then 2 * w + 2 * (a - s)^2 else 4 * s^2) + 5 * r +
      2 * ((if Q then a^2 - w else 0) - if P then a^2 - w else 0) := by
  split_ifs <;> nlinarith [sq_nonneg (a - s), sq_nonneg s, sq_nonneg (a + s), sq_nonneg (a - 2*s), sq_nonneg (2*a - s)]

/-- A rooted set of words is a tree. -/
lemma tree_of_rooted (hn : 1 ≤ n) {U : Finset Node} (hU : Rooted U) :
    IsTree n ((U ∩ words (depth n)).image place) := by
  intro i hi
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hI
  refine ⟨(allowed_place hn I).2 h2, fun h0 => ?_⟩
  rcases List.eq_nil_or_concat I with rfl | ⟨J, c, rfl⟩
  · simp [place] at h0
  rw [List.concat_eq_append] at *
  refine Finset.mem_image.2 ⟨J, Finset.mem_inter.2 ⟨hU J c h1, mem_words.2 ?_⟩, ?_⟩
  · have := mem_words.1 h2; simp at this; omega
  · simp only [place, num_child, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    congr 1; split_ifs <;> omega

open Classical in
/-- **The loss at one sample.** -/
theorem loss_le (hn : 1 ≤ n) (h : SqDens f) {U : Finset Node} (hU : Rooted U) (X : Sample n) {T : Finset (ℕ × ℕ)} (hT : IsTree n T)
    {s : ℕ × ℕ → ℝ} (hs : ∀ I, s (place I) = len I * (raw X I ^ 2 - fee X I))
    (hb : ∀ S, IsTree n S → ∑ i ∈ S, s i ≤ ∑ i ∈ T, s i) :
    avg (fun x => (hist X (treeBins T) x - f x)^2) ≤ (1 - number X [] / n) +
      ∑ I ∈ words (depth n), len I * ((if I ∈ U then 2 * fee X I + 2 * (raw X I - step I f)^2 else 4 * step I f ^ 2) +
        5 * extra f X I) + res (depth n) f := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : avg (fun x => (hist X (treeBins T) x - f x)^2) = avg fun x => (number X [] / n +
      ∑ I ∈ words (depth n), (if place I ∈ T then raw X I else 0) * wave I x - f x)^2 :=
    avg_congr fun x hx => by rw [hist_tree hn hT X hx]; rfl
  rw [e, loss_eq (depth n) h.two, h.mass]
  have hN : (number X [] : ℝ) ≤ n := by
    have : number X [] ≤ Fintype.card (Fin n) := by unfold number Survey.count; exact Finset.card_le_univ _
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have h1 : ((number X [] : ℝ)/n - 1)^2 ≤ 1 - number X [] / n := by
    have a1 : (number X [] : ℝ)/n ≤ 1 := (div_le_one hn0).2 hN
    have a2 : 0 ≤ (number X [] : ℝ)/n := by positivity
    nlinarith
  have h2 := hb _ (tree_of_rooted hn hU)
  rw [sum_place hn hT, sum_place hn (tree_of_rooted hn hU)] at h2
  have hm : ∀ I ∈ words (depth n), (place I ∈ (U ∩ words (depth n)).image place ↔ I ∈ U) := fun I hI => by
    rw [place_inj.mem_finset_image, Finset.mem_inter]; exact and_iff_left hI
  have h3 : ∑ I ∈ words (depth n), len I * ((if place I ∈ T then raw X I else 0) - step I f)^2 ≤
      ∑ I ∈ words (depth n), (len I * ((if I ∈ U then 2 * fee X I + 2 * (raw X I - step I f)^2 else 4 * step I f ^ 2) +
        5 * extra f X I) + 2 * ((if place I ∈ (U ∩ words (depth n)).image place then s (place I) else 0) -
          if place I ∈ T then s (place I) else 0)) := Finset.sum_le_sum fun I hI => by
    have := mul_le_mul_of_nonneg_left (node_loss (place I ∈ T) (I ∈ U) (extra_nonneg X I) (extra_ge (f := f) hn X I)) (len_pos I).le
    refine this.trans (le_of_eq ?_)
    simp only [hm I hI, hs]
    split_ifs <;> ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h3
  linarith

/-- The mean unpaid noise, divided by |I|. -/
def unpaid (f : ℝ → ℝ) (n : ℕ) (I : Node) : ℝ := ∫ X : Sample n, extra f X I ∂samples f n

/-- The means at one interval. Here x = n |I| h is the mean count. -/
theorem node_means (h : SqDens f) (hn : 1 ≤ n) (I : Node) {x : ℝ} (hx : x = n * len I * height f I) :
    (Bd (fun X : Sample n => fee X I) ∧ Bd (fun X : Sample n => (raw X I - step I f)^2) ∧ Bd fun X : Sample n => extra f X I) ∧
    (1 ≤ x → ∫ X : Sample n, (2 * fee X I + 2 * (raw X I - step I f)^2) ∂samples f n ≤
      31 * price (base n I) x * (height f I / (n * len I))) ∧
    (n * len I)^2 * unpaid f n I ≤ x ∧
    (n * len I)^2 * unpaid f n I ≤ 16390 * ((n * len I * step I f)^2 + x * min 1 x * Real.exp (-price (base n I) x/64)) := by
  have := h.prob
  have hl := len_pos I
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hθ : 0 < base n I := by unfold base; positivity
  have mA : MeasurableSet (lo I) := measurableSet_Ico
  have mB : MeasurableSet (hi I) := measurableSet_Ico
  obtain ⟨m1, m2⟩ := h.masses I
  have ex : x = n * (law (Icc 0 1) f).real (lo I) + n * (law (Icc 0 1) f).real (hi I) := by rw [hx, ← mul_add, m1]; ring
  have em : n * len I * step I f = n * (law (Icc 0 1) f).real (lo I) - n * (law (Icc 0 1) f).real (hi I) := by
    rw [← mul_sub, m2]; ring
  set m := n * len I * step I f with hm
  have bD := (((bd_hits (n := n) mA).sub (bd_hits (n := n) mB)).sub (.const m)).sq
  have bF := bd_fee (n := n) mA mB hθ
  have bX := bd_excess (n := n) mA mB hθ m
  set c := (n * len I)^2 with hc
  have c0 : 0 < c := by positivity
  have e1 : (fun X : Sample n => fee X I) =
      fun X => 5 / c * (price (base n I) (hits X (lo I) + hits X (hi I)) * (hits X (lo I) + hits X (hi I))) := by
    funext X; rw [fee, number_eq]; ring
  have e2 : (fun X : Sample n => (raw X I - step I f)^2) = fun X => 1 / c * (hits X (lo I) - hits X (hi I) - m)^2 := by
    funext X; rw [raw, diff_eq, hm, hc]; field_simp
  have e3 : (fun X : Sample n => extra f X I) =
      fun X => 1 / c * excess (base n I) m (hits X (lo I) + hits X (hi I)) (hits X (lo I) - hits X (hi I)) := by
    funext X; rw [extra, number_eq, diff_eq]; ring
  have b1 : Bd (fun X : Sample n => fee X I) := by rw [e1]; exact bF.smul _
  have b2 : Bd (fun X : Sample n => (raw X I - step I f)^2) := by rw [e2]; exact bD.smul _
  have b3 : Bd (fun X : Sample n => extra f X I) := by rw [e3]; exact bX.smul _
  have hP : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  obtain ⟨k1, k2⟩ := excess_mean (n := n) (ν := law (Icc 0 1) f) mA mB (lo_hi I) hθ ex em
  have e4 : c * unpaid f n I = ∫ X : Sample n,
      excess (base n I) m (hits X (lo I) + hits X (hi I)) (hits X (lo I) - hits X (hi I)) ∂samples f n := by
    rw [unpaid, e3, integral_const_mul, ← mul_assoc, mul_one_div_cancel c0.ne', one_mul]
  refine ⟨⟨b1, b2, b3⟩, fun h1 => ?_, e4.trans_le k1, e4.trans_le k2⟩
  have k3 := fee_mean (n := n) (ν := law (Icc 0 1) f) mA mB (lo_hi I) hθ ex h1
  have k4 := diff_var (n := n) (ν := law (Icc 0 1) f) mA mB (lo_hi I) ex em
  rw [integral_add ((b1.smul 2).integrable _) ((b2.smul 2).integrable _), integral_const_mul, integral_const_mul, e1, e2,
    integral_const_mul, integral_const_mul]
  have t0 := price_ge (base n I) x
  have e5 : x / c = height f I / (n * len I) := by rw [hx, hc]; field_simp
  rw [← e5]
  have k3' := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 2 * (5/c))
  have k4' := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 2 * (1/c))
  have k5 : 2 * (1/c) * x ≤ price (base n I) x * (x/c) := by
    rw [show 2 * (1/c) * x = 2 * (x/c) by ring]; gcongr; linarith
  calc _ ≤ 2 * (5/c) * (3 * (price (base n I) x * x)) + 2 * (1/c) * x := by
        refine le_trans (le_of_eq ?_) (add_le_add k3' k4'); rw [mul_assoc, mul_assoc]; rfl
    _ ≤ 2 * (5/c) * (3 * (price (base n I) x * x)) + price (base n I) x * (x/c) := by gcongr
    _ = _ := by ring

end NoLog
