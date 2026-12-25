module

public import TameBins.ProfileInterface
import Mathlib.Tactic

/-!
# No ties, part 1: rows of bins without gaps, and best rows

A row is a packing without gaps, listed from right to left by the knots `(k, t)`: a place `t` and the
number `k` of points to the left. For a convex scale each packing can be replaced by a row with the
same counts that costs no more. Among the rows with given counts there is a best one.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tie

variable {x : ℕ → ℝ} {N K : ℕ} {b B : ℝ} {P : List (ℕ × ℝ)} {S : ℝ → ℝ}

/-- The cost of the bin `[t,b)` with `c` points. -/
def bin (S : ℝ → ℝ) (c : ℕ) (t b : ℝ) : ℝ := (c : ℝ) * (c - 2 * (b - t)) / (S b - S t)

/-- Bins without gaps that end at the knot `(K,b)`, listed from right to left by their left knots.
The last knot is `(0, x 0)`. -/
def Row (x : ℕ → ℝ) : ℕ → ℝ → List (ℕ × ℝ) → Prop
  | K, b, [] => K = 0 ∧ b = x 0
  | K, b, (k, t) :: P => k < K ∧ t < b ∧ x k ≤ t ∧ t ≤ x (k + 1) ∧ Row x k t P

/-- The counts of a row, from right to left. -/
def nums : ℕ → List (ℕ × ℝ) → List ℕ
  | _, [] => []
  | K, (k, _) :: P => (K - k) :: nums k P

/-- The cost of a row. -/
def cost (S : ℝ → ℝ) : ℕ → ℝ → List (ℕ × ℝ) → ℝ
  | _, _, [] => 0
  | K, b, (k, t) :: P => bin S (K - k) t b + cost S k t P

theorem Row.first_le : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P → x 0 ≤ b
  | [], _, _, h => h.2.ge
  | (_, _) :: _, _, _, h => h.2.2.2.2.first_le.trans h.2.1.le

theorem Row.lt : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P → ∀ p ∈ P, p.2 < b
  | [], _, _, _ => by simp
  | (k, t) :: P, _, _, h => by
    rintro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.2.1
    · exact (h.2.2.2.2.lt p hp).trans h.2.1

theorem Row.nums_pos : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P → ∀ c ∈ nums K P, 1 ≤ c
  | [], _, _, _ => by simp [nums]
  | (k, t) :: P, _, _, h => by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · have := h.1; omega
    · exact h.2.2.2.2.nums_pos c hc

theorem nums_congr : ∀ {P Q : List (ℕ × ℝ)} (K : ℕ), P.map Prod.fst = Q.map Prod.fst →
    nums K P = nums K Q
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | (k, _) :: P, (k', _) :: Q, K, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp [nums, nums_congr k h]

/-! ## Rows and packings -/

/-- A row as the first part of a packing. -/
def toPack : ℕ → ℝ → List (ℕ × ℝ) → List (ℕ × ℝ × ℝ) → List (ℕ × ℝ × ℝ)
  | _, _, [], R => R
  | K, b, (k, t) :: P, R => toPack k t P ((K - k, t, b) :: R)

theorem Row.pack {s : ℝ} : ∀ {P : List (ℕ × ℝ)} {K b R}, Row x K b P → K ≤ N → x K ≤ b →
    (K < N → b ≤ x (K + 1)) → Pack x N s K b R →
    Pack x N s 0 (x 0) (toPack K b P R) ∧ counts (toPack K b P R) = (nums K P).reverse ++ counts R ∧
      packCost S (toPack K b P R) = cost S K b P + packCost S R
  | [], K, b, R, h, _, _, _, hR => by
    obtain ⟨rfl, rfl⟩ := h
    simpa [toPack, nums, cost] using hR
  | (k, t) :: P, K, b, R, h, hK, h1, h2, hR => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    have e : k + (K - k) = K := by omega
    obtain ⟨g1, g2, g3⟩ := a5.pack (R := (K - k, t, b) :: R) (by omega) a3 (fun _ => a4)
      ⟨by omega, by omega, le_rfl, a2, a4, by rwa [e], by rwa [e], by rwa [e]⟩
    refine ⟨g1, ?_, ?_⟩
    · rw [toPack, g2]; simp [nums, counts]
    · rw [toPack, g3]; simp [cost, packCost, bin]; ring

/-- For a convex scale a bin costs no more if it is extended to the left. -/
theorem bin_extend (hS : StrictMono S) (hv : ConvexOn ℝ univ S) (c : ℕ) {t l r : ℝ} (h : t ≤ l)
    (h' : l < r) : bin S c t r ≤ bin S c l r := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  have h1 := hv.slope_mono_adjacent (mem_univ t) (mem_univ r) h h'
  have d1 := sub_pos.2 (hS h)
  have d2 := sub_pos.2 (hS h')
  rw [div_le_div_iff₀ (sub_pos.2 h) (sub_pos.2 h')] at h1
  unfold bin
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ c.cast_nonneg
  rw [div_le_div_iff₀ (by linarith) d2]
  have := mul_nonneg (c.cast_nonneg (α := ℝ)) d1.le
  nlinarith

theorem exists_row (hS : StrictMono S) (hv : ConvexOn ℝ univ S) :
    ∀ {Q : List (ℕ × ℝ × ℝ)} {K t P}, Pack x N (x N) K t Q → Row x K t P → x K ≤ t →
      ∃ P', Row x N (x N) P' ∧ nums N P' = (counts Q).reverse ++ nums K P ∧
        cost S N (x N) P' ≤ packCost S Q + cost S K t P
  | [], K, t, P, h, hP, h1 => by
    obtain ⟨rfl, h2⟩ := h
    obtain rfl := le_antisymm h2 h1
    exact ⟨P, hP, by simp [counts], by simp [packCost]⟩
  | (c, l, r) :: Q, K, t, P, h, hP, h1 => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    have hP' : Row x (K + c) r ((K, t) :: P) := ⟨by omega, by linarith, h1, by linarith, hP⟩
    obtain ⟨P', g1, g2, g3⟩ := exists_row hS hv a8 hP' a6
    refine ⟨P', g1, ?_, g3.trans ?_⟩
    · rw [g2]; simp [nums, counts]
    · have := bin_extend hS hv c a3 a4
      simp only [cost, Nat.add_sub_cancel_left, packCost, List.map_cons, List.sum_cons]
      unfold bin at this ⊢
      linarith

/-! ## Best rows -/

/-- Lengths are at most `B` times the increments of the scale. -/
def Steep (S : ℝ → ℝ) (a B : ℝ) : Prop := ∀ t b, a ≤ t → t < b → b - t ≤ B * (S b - S t)

theorem bin_ge (hS : StrictMono S) (hB : Steep S (x 0) B) (c : ℕ) {t b : ℝ} (h0 : x 0 ≤ t)
    (h : t < b) : -(B * (b - t)) ≤ bin S c t b := by
  have d := sub_pos.2 (hS h)
  have h1 := hB t b h0 h
  have h2 := sub_pos.2 h
  unfold bin
  rw [le_div_iff₀ d]
  nlinarith [sq_nonneg ((c : ℝ) - (b - t)), mul_le_mul_of_nonneg_left h1 h2.le]

theorem Row.cost_ge (hS : StrictMono S) (hB : Steep S (x 0) B) : ∀ {P : List (ℕ × ℝ)} {K b},
    Row x K b P → -(B * (b - x 0)) ≤ cost S K b P
  | [], _, _, h => by obtain ⟨rfl, rfl⟩ := h; simp [cost]
  | (k, t) :: P, K, b, h => by
    have h1 := h.2.2.2.2.cost_ge hS hB
    have h2 := bin_ge hS hB (K - k) h.2.2.2.2.first_le h.2.1
    simp only [cost]
    linarith

/-- The cost of a bin tends to infinity if its length tends to zero. -/
theorem tendsto_bin_top {ι : Type*} {l : Filter ι} (hS : StrictMono S) (hc : Continuous S) {c : ℕ}
    (h1 : 1 ≤ c) {t b : ι → ℝ} {a : ℝ} (ht : Tendsto t l (𝓝 a)) (hb : Tendsto b l (𝓝 a))
    (h : ∀ᶠ i in l, t i < b i) : Tendsto (fun i => bin S c (t i) (b i)) l atTop := by
  have a1 : Tendsto (fun i => (c : ℝ) * (c - 2 * (b i - t i))) l (𝓝 ((c : ℝ) * c)) := by
    simpa using ((((hb.sub ht).const_mul 2).const_sub (c : ℝ)).const_mul (c : ℝ))
  have a2 : Tendsto (fun i => S (b i) - S (t i)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h.mono fun i hi => sub_pos.2 (hS hi)⟩
    simpa using ((hc.tendsto a).comp hb).sub ((hc.tendsto a).comp ht)
  have : (0 : ℝ) < (c : ℝ) * c := by positivity
  exact (a1.pos_mul_atTop this (tendsto_inv_nhdsGT_zero.comp a2)).congr fun i => by
    simp [bin, div_eq_mul_inv]

theorem tendsto_bin {ι : Type*} {l : Filter ι} (hS : StrictMono S) (hc : Continuous S) (c : ℕ)
    {t b : ι → ℝ} {t₀ b₀ : ℝ} (ht : Tendsto t l (𝓝 t₀)) (hb : Tendsto b l (𝓝 b₀)) (h : t₀ < b₀) :
    Tendsto (fun i => bin S c (t i) (b i)) l (𝓝 (bin S c t₀ b₀)) :=
  (((hb.sub ht).const_mul 2).const_sub (c : ℝ) |>.const_mul (c : ℝ)).div
    (((hc.tendsto _).comp hb).sub ((hc.tendsto _).comp ht)) (sub_pos.2 (hS h)).ne'

/-- **Compactness.** Rows have a limit along an ultrafilter. The numbers are constant in the end. -/
theorem row_limit (hS : StrictMono S) (hc : Continuous S) (hB : Steep S (x 0) B) {ι : Type*}
    (U : Ultrafilter ι) : ∀ (K : ℕ) (b a : ι → ℝ) (P : ι → List (ℕ × ℝ)) (b₀ a₀ : ℝ),
    (∀ᶠ i in U, Row x K (b i) (P i)) → (∀ᶠ i in U, cost S K (b i) (P i) ≤ a i) →
    Tendsto b U (𝓝 b₀) → Tendsto a U (𝓝 a₀) →
    ∃ Q, Row x K b₀ Q ∧ cost S K b₀ Q ≤ a₀ ∧
      ∀ᶠ i in U, (P i).map Prod.fst = Q.map Prod.fst := by
  intro K
  induction K using Nat.strong_induction_on with | _ K ih
  intro b a P b₀ a₀ hP ha hb ha₀
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h1 : ∀ᶠ i in U, P i = [] ∧ b i = x 0 := by
      filter_upwards [hP] with i hi
      match P i, hi with
      | [], hi => exact ⟨rfl, hi.2⟩
      | (k, t) :: P, hi => exact absurd hi.1 (by omega)
    refine ⟨[], ⟨rfl, ?_⟩, ?_, h1.mono fun i hi => by rw [hi.1]⟩
    · exact tendsto_nhds_unique hb (tendsto_const_nhds.congr' (h1.mono fun i hi => hi.2.symm))
    · refine ge_of_tendsto ha₀ ?_
      filter_upwards [h1, ha] with i hi hi'
      rw [hi.1] at hi'
      exact hi'
  let t (i : ι) : ℝ := ((P i).headD (0, 0)).2
  have h1 : ∀ᶠ i in U, ∃ k ∈ Iio K, P i = (k, t i) :: (P i).tail ∧ t i < b i ∧
      x k ≤ t i ∧ t i ≤ x (k + 1) ∧ Row x k (t i) (P i).tail := by
    filter_upwards [hP] with i hi
    simp only [t]
    match P i, hi with
    | [], hi => exact absurd hi.1 hK.ne'
    | (k, t) :: P, hi => exact ⟨k, hi.1, rfl, hi.2⟩
  obtain ⟨k, hk, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iio K)).1 h1
  obtain ⟨t₀, ht₀, h3⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map t) (s := Icc (x k) (x (k + 1)))
    (le_principal_iff.2 (h2.mono fun i hi => ⟨hi.2.2.1, hi.2.2.2.1⟩))
  have ht : Tendsto t U (𝓝 t₀) := h3
  have hc1 : 1 ≤ K - k := by have : k < K := hk; omega
  have h4 : ∀ᶠ i in U, cost S k (t i) (P i).tail ≤ a i - bin S (K - k) (t i) (b i) := by
    filter_upwards [h2, ha] with i hi hi'
    rw [hi.1, cost] at hi'
    linarith
  have hle : t₀ ≤ b₀ := le_of_tendsto_of_tendsto ht hb (h2.mono fun i hi => hi.2.1.le)
  have hlt : t₀ < b₀ := by
    refine lt_of_le_of_ne hle ?_
    rintro rfl
    have h5 := tendsto_bin_top hS hc hc1 ht hb (h2.mono fun i hi => hi.2.1)
    have h6 : Tendsto (fun i => a i + B * (t i - x 0)) U (𝓝 (a₀ + B * (t₀ - x 0))) :=
      ha₀.add ((ht.sub_const _).const_mul _)
    obtain ⟨i, i1, i2, i3, i4⟩ := (h4.and (h2.and
      ((h5.eventually_ge_atTop (a₀ + B * (t₀ - x 0) + 1)).and
        (h6.eventually_lt_const (lt_add_one _))))).exists
    have := i2.2.2.2.2.cost_ge hS hB
    linarith
  obtain ⟨Q, q1, q2, q3⟩ := ih k hk t _ (fun i => (P i).tail) t₀ _
    (h2.mono fun i hi => hi.2.2.2.2) h4 ht (ha₀.sub (tendsto_bin hS hc (K - k) ht hb hlt))
  refine ⟨(k, t₀) :: Q, ⟨hk, hlt, ht₀.1, ht₀.2, q1⟩, by rw [cost]; linarith, ?_⟩
  filter_upwards [h2, q3] with i hi hi'
  rw [hi.1, List.map_cons, List.map_cons, hi']

/-- **Best rows exist**, also with a condition on the counts. -/
theorem exists_best (hS : StrictMono S) (hc : Continuous S) (hB : Steep S (x 0) B) (K : ℕ) (b : ℝ)
    (p : List ℕ → Prop) (hp : ∃ P, Row x K b P ∧ p (nums K P)) :
    ∃ P, Row x K b P ∧ p (nums K P) ∧ ∀ Q, Row x K b Q → p (nums K Q) →
      cost S K b P ≤ cost S K b Q := by
  let C : Set ℝ := cost S K b '' {P | Row x K b P ∧ p (nums K P)}
  have h1 : C.Nonempty := Set.Nonempty.image _ hp
  have h2 : BddBelow C := ⟨-(B * (b - x 0)), by rintro _ ⟨P, hP, rfl⟩; exact hP.1.cost_ge hS hB⟩
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sInf h1 h2
  choose P hP hP' using hu'
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Q, q1, q2, q3⟩ := row_limit hS hc hB U K (fun _ => b) u P b _
    (.of_forall fun i => (hP i).1) (.of_forall fun i => (hP' i).le) tendsto_const_nhds
    (hu.mono_left hU)
  obtain ⟨i, hi⟩ := q3.exists
  refine ⟨Q, q1, ?_, fun R hR hR' => q2.trans (csInf_le h2 ⟨R, ⟨hR, hR'⟩, rfl⟩)⟩
  rw [← nums_congr K hi]
  exact (hP i).2

end TameBins.Profile.Tie
