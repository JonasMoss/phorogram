import Greedy.FewTube
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Few allowed knots cost bias

`free_point`: away from the multiples of a few large spacings there is room in every interval. `cube`
is the sum of the cubed lengths of the bins. If no knot lies in any of M disjoint intervals of length
a, this sum is at least M a³ (`cube_low`).
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyPool
noncomputable section
namespace GreedyFew

/-- An interval has a point far from all multiples of the spacings in Gs. -/
theorem free_point {Gs : Finset ℝ} {r ρ y L : ℝ} (hr : 0 < r) (hG : ∀ g ∈ Gs, r ≤ g) (hρ : 0 ≤ ρ)
    (h1 : L + 2*ρ ≤ r) (h2 : 4*Gs.card*ρ < L) :
    ∃ p ∈ Icc y (y+L), ∀ g ∈ Gs, ∀ m : ℤ, ρ < |p - g*m| := by
  by_contra hno
  push Not at hno
  let u (g : ℝ) : ℝ := g*⌈(y-ρ)/g⌉
  have hsub : Icc y (y+L) ⊆ ⋃ g ∈ Gs, (Icc (u g - ρ) (u g + ρ) ∪ Icc (u g + g - ρ) (u g + g + ρ)) := by
    intro p hp
    obtain ⟨g, hg, m, hm⟩ := hno p hp
    have hg0 : 0 < g := hr.trans_le (hG g hg)
    have hm' := abs_le.mp hm
    have m1 : ⌈(y-ρ)/g⌉ ≤ m := Int.ceil_le.mpr ((div_le_iff₀' hg0).mpr (by linarith [hp.1]))
    have m2 : m < ⌈(y-ρ)/g⌉ + 2 := by
      have h3 : y-ρ ≤ u g := (div_le_iff₀' hg0).mp (Int.le_ceil _)
      by_contra h4
      have h5 : (⌈(y-ρ)/g⌉:ℝ) + 2 ≤ m := by exact_mod_cast not_lt.mp h4
      have h6 := mul_le_mul_of_nonneg_left h5 hg0.le
      have := hG g hg
      simp only [u] at h3
      nlinarith [hp.2]
    refine mem_iUnion₂.mpr ⟨g, hg, ?_⟩
    rcases (by omega : m = ⌈(y-ρ)/g⌉ ∨ m = ⌈(y-ρ)/g⌉ + 1) with h | h
    · left; rw [h] at hm'; simp only [u, mem_Icc]; constructor <;> linarith
    · right; rw [h] at hm'; push_cast at hm'; simp only [u, mem_Icc]; constructor <;> linarith
  have hL : 0 < L := lt_of_le_of_lt (by positivity) h2
  have key : ENNReal.ofReal L ≤ ENNReal.ofReal (Gs.card*(4*ρ)) := by
    calc ENNReal.ofReal L = volume (Icc y (y+L)) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ _ := measure_mono hsub
      _ ≤ ∑ g ∈ Gs, volume (Icc (u g - ρ) (u g + ρ) ∪ Icc (u g + g - ρ) (u g + g + ρ)) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ g ∈ Gs, ENNReal.ofReal (4*ρ) := by
        refine Finset.sum_le_sum fun g _ => (measure_union_le _ _).trans_eq ?_
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
  linarith

/-- The sum of the cubed lengths of the bins with the knots cs from t to v. -/
def cube : ℝ → List ℝ → ℝ → ℝ
  | t, [], v => (v-t)^3
  | t, c :: cs, v => (c-t)^3 + cube c cs v

/-- The number of the first M intervals that start at t or later. -/
def later (Lf : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℕ := ((Finset.range M).filter fun i => t ≤ Lf i).card

variable {Lf : ℕ → ℝ} {a : ℝ} {M : ℕ}

theorem sep_far (hsep : ∀ i, Lf i + a ≤ Lf (i+1)) (i k : ℕ) : Lf i + k*a ≤ Lf (i+k) := by
  induction k with
  | zero => simp
  | succ k ih => have := hsep (i+k); rw [← add_assoc]; push_cast; linarith

/-- A bin holds at most its length over a of the intervals. -/
theorem later_step (ha : 0 < a) (hsep : ∀ i, Lf i + a ≤ Lf (i+1)) {t c : ℝ} (htc : t ≤ c)
    (h : ∀ i < M, c ≤ Lf i ∨ Lf i + a ≤ c) : a^3*later Lf M t ≤ (c-t)^3 + a^3*later Lf M c := by
  classical
  set A := (Finset.range M).filter fun i => t ≤ Lf i
  set B := (Finset.range M).filter fun i => c ≤ Lf i
  set D := (Finset.range M).filter fun i => t ≤ Lf i ∧ Lf i < c
  have h1 : A.card ≤ D.card + B.card := by
    refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le D B)
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hi
    rcases le_or_gt c (Lf i) with h4 | h4
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, h4⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2, h3, h4⟩)
  have h1' : (A.card:ℝ) ≤ D.card + B.card := by exact_mod_cast h1
  have h2 : a^3*D.card ≤ (c-t)^3 := by
    rcases D.eq_empty_or_nonempty with h3 | h3
    · rw [h3]; simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      exact pow_nonneg (sub_nonneg.mpr htc) 3
    · obtain ⟨p1, p2, -⟩ := Finset.mem_filter.mp (D.min'_mem h3)
      obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.mp (D.max'_mem h3)
      have h4 : D.min' h3 ≤ D.max' h3 := D.min'_le_max' h3
      have h5 : D.card ≤ D.max' h3 - D.min' h3 + 1 := by
        have : D ⊆ Finset.Icc (D.min' h3) (D.max' h3) := fun i hi =>
          Finset.mem_Icc.mpr ⟨D.min'_le i hi, D.le_max' i hi⟩
        have := Finset.card_le_card this
        rw [Nat.card_Icc] at this; omega
      have h6 := sep_far hsep (D.min' h3) (D.max' h3 - D.min' h3)
      rw [Nat.add_sub_cancel' h4] at h6
      have h7 : Lf (D.max' h3) + a ≤ c := (h _ (Finset.mem_range.mp q1)).resolve_left (not_le.mpr q3)
      have h5' : (D.card:ℝ) ≤ ((D.max' h3 - D.min' h3 : ℕ):ℝ) + 1 := by exact_mod_cast h5
      have h8 : a*D.card ≤ c-t := by nlinarith
      have h9 : (1:ℝ) ≤ D.card := by exact_mod_cast h3.card_pos
      calc a^3*D.card ≤ a^3*(D.card:ℝ)^3 := by gcongr; exact le_self_pow₀ h9 (by norm_num)
        _ = (a*D.card)^3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h8 3
  change a^3*(A.card:ℝ) ≤ (c-t)^3 + a^3*(B.card:ℝ)
  have := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ a^3)
  linarith

theorem cube_end {t w v : ℝ} (h1 : t + 1 ≤ w) (h2 : w ≤ v) : (w-t)^3 + ((v-w)^3 + 3*(v-w)^2) ≤ (v-t)^3 := by
  have h3 : 0 ≤ v-w := by linarith
  have h4 : 1 ≤ w-t := by linarith
  have e : (v-t)^3 = (w-t)^3 + (v-w)^3 + 3*(w-t)*(v-w)^2 + 3*(w-t)^2*(v-w) := by ring
  rw [e]
  have h5 : 1*(v-w)^2 ≤ (w-t)*(v-w)^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have h6 : 0 ≤ (w-t)^2*(v-w) := by positivity
  linarith

/-- **Few knots leave much bias.** No knot lies in the M intervals or near w. -/
theorem cube_low (ha : 0 < a) (hsep : ∀ i, Lf i + a ≤ Lf (i+1)) {w v : ℝ} (hv : w ≤ v) (hw : ∀ i < M, Lf i + a ≤ w)
    (cs : List ℝ) : ∀ t, t + 1 ≤ w → Increasing id t cs v → (∀ c ∈ cs, c + 1 ≤ w) →
      (∀ c ∈ cs, ∀ i < M, c ≤ Lf i ∨ Lf i + a ≤ c) →
      a^3*later Lf M t + ((v-w)^3 + 3*(v-w)^2) ≤ cube t cs v := by
  induction cs with
  | nil =>
    intro t ht _ _ _
    have h1 := later_step ha hsep (by linarith : t ≤ w) fun i hi => Or.inr (hw i hi)
    have h2 : later Lf M w = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i hi => ?_)
      have := hw i (Finset.mem_range.mp hi); linarith
    rw [h2, Nat.cast_zero, mul_zero, add_zero] at h1
    have := cube_end ht hv
    unfold cube; linarith
  | cons c cs ih =>
    intro t ht hi h1 h2
    obtain ⟨h3, h4⟩ := increasing_cons.mp hi
    have h5 := later_step ha hsep (le_of_lt h3 : t ≤ c) (h2 c (by simp))
    have h6 := ih c (h1 c (by simp)) h4 (fun d hd => h1 d (by simp [hd])) fun d hd => h2 d (by simp [hd])
    unfold cube; linarith

/-- The first bin starts at u, a distance d before s. -/
theorem cube_first {u s v : ℝ} (hd : u ≤ s) (cs : List ℝ) (hv : s + 1 ≤ v) (hc : ∀ c ∈ cs, s + 1 ≤ c) :
    (s-u)^3 + 3*(s-u)^2 + cube s cs v ≤ cube u cs v := by
  have key {x : ℝ} (hx : s + 1 ≤ x) : (s-u)^3 + 3*(s-u)^2 + (x-s)^3 ≤ (x-u)^3 := by
    have h1 : 0 ≤ s-u := by linarith
    have h2 : 1 ≤ x-s := by linarith
    have e : (x-u)^3 = (s-u)^3 + 3*((s-u)^2*(x-s)) + 3*((s-u)*(x-s)^2) + (x-s)^3 := by ring
    rw [e]
    have h3 : (s-u)^2*1 ≤ (s-u)^2*(x-s) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h4 : 0 ≤ (s-u)*(x-s)^2 := by positivity
    linarith
  cases cs with
  | nil => exact key hv
  | cons c cs => have := key (hc c (by simp)); unfold cube; linarith

variable {n : ℕ} {b : ℝ} {X : Fin n → ℝ} {l r : Cut (List.ofFn X)}

theorem cuts_pos (hn : 0 < n) {cs : List (Cut (List.ofFn X))} : ∀ {l}, Cuts l cs r →
    Increasing id (pos l) (cs.map pos) (pos r) := by
  induction cs with
  | nil => intro l h; exact increasing_nil.mpr ((pos_lt hn).mpr (increasing_nil.mp h))
  | cons c cs ih =>
    intro l h
    obtain ⟨h1, h2⟩ := increasing_cons.mp h
    exact increasing_cons.mpr ⟨(pos_lt hn).mpr h1, ih h2⟩

theorem cons_loss {c : Cut (List.ofFn X)} (h1 : l.x < c.x) {cs : List (Cut (List.ofFn X))} (h2 : Cuts c cs r) :
    loss (line b) l (c :: cs) r = loss (line b) l [] c + loss (line b) c cs r :=
  loss_append (line_cont b) (cs := []) (increasing_nil.mpr h1) h2

/-- The loss is at least the bias. -/
theorem bias_le (hn : 0 < n) (cs : List (Cut (List.ofFn X))) : ∀ {l}, Cuts l cs r →
    b^2/12*cube (pos l) (cs.map pos) (pos r) ≤ n*loss (line b) l cs r := by
  have key {l r : Cut (List.ofFn X)} (h : l.x < r.x) : b^2/12*(pos r - pos l)^3 ≤ n*loss (line b) l [] r := by
    rw [bin_loss hn h, binCost]
    have := sub_pos.mpr ((pos_lt hn).mpr h)
    have : 0 ≤ (noiseAt b r - noiseAt b l)^2/(pos r - pos l) := by positivity
    linarith
  induction cs with
  | nil => intro l h; exact key (increasing_nil.mp h)
  | cons c cs ih =>
    intro l h
    obtain ⟨h1, h2⟩ := increasing_cons.mp h
    rw [cons_loss h1 h2, List.map_cons, cube]
    have := key h1
    have := ih h2
    linarith

/-- The loss of a chain of short bins with bounded costs. -/
theorem chain_up {q : ℕ → Cut (List.ofFn X)} {B : ℝ} (k : ℕ) : ∀ i,
    (∀ j, i ≤ j → j < i+k → (q j).x < (q (j+1)).x ∧ (n:ℝ)*loss (line b) (q j) [] (q (j+1)) ≤ B) →
    (q (i+k)).x < r.x →
    Cuts (q i) ((List.range' (i+1) k).map q) r ∧
    n*loss (line b) (q i) ((List.range' (i+1) k).map q) r ≤ k*B + n*loss (line b) (q (i+k)) [] r := by
  induction k with
  | zero => intro i _ h; exact ⟨increasing_nil.mpr h, by simp⟩
  | succ k ih =>
    intro i h hr
    obtain ⟨h1, h2⟩ := h i le_rfl (by omega)
    have e : i+1+k = i+(k+1) := by ring
    obtain ⟨h3, h4⟩ := ih (i+1) (fun j h5 h6 => h j (by omega) (by omega)) (by rw [e]; exact hr)
    rw [e] at h4
    rw [List.range'_succ, List.map_cons]
    refine ⟨increasing_cons.mpr ⟨h1, h3⟩, ?_⟩
    rw [cons_loss h1 h3]
    push_cast; linarith

end GreedyFew
