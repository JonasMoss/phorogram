module

public import TameBins.SureLlnStat
import Mathlib.Tactic

/-!
# The law of large numbers, almost surely: the events of a sample

`Inside` and `Outside` hold off an event with a probability like `exp (-t ^ 2 / n)`, where `t` times
a power of `log n` is small against the number of stretches. The bounds with probability one half are
those of `ProfileLlnRows`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount
open TameBins.Sparse (num)
open TameBins.Sparse.Prob (Spread pts)
open TameBins.Profile.Lln

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {Y : ℝ}
  {G H K W q k R i₀ i₁ : ℕ} {κ K₂ θ η δ t c : ℝ} {lam : ℕ → ℝ} {Z : Fin n → ℝ}

theorem pts_finite (Y : ℝ) (Z : Fin n → ℝ) : (pts Y Z).Finite := (finite_range Z).inter_of_left _

theorem row_finite (Y : ℝ) (L : ℕ) (Z : Fin n → ℝ) (j : ℕ) : (row Y L Z j).Finite :=
  ((pts_finite Y Z).inter_of_left _).image _

/-- All sites have guards from the distance `R` on. -/
def Quiet (Y : ℝ) (G R m : ℕ) (Z : Fin n → ℝ) : Prop :=
  ∀ b ∈ Finset.range (m + 1), GuardsAt (pts Y Z) G R b

theorem quiet_fail (h : Spread ν n Y) (G R m : ℕ) :
    (sampleLaw n ν).real {Z | ¬Quiet Y G R m Z} ≤ (m + 1 : ℕ) * (9 / 10) ^ R := by
  have h1 := guard_fail h (Finset.range (m + 1)) G R
  rw [Finset.card_range] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext Z
  simp [Quiet]

/-- No stretch has many points. -/
theorem Quiet.row {L j : ℕ} (h : Quiet Y G R (i₁ * L) Z) (hL : L ≤ R + 1) (hj : j < i₁) :
    ((row Y L Z j).ncard : ℝ) ≤ 3 / 2 * R + 20 := by
  have hj' : (j + 1) * L ≤ i₁ * L := Nat.mul_le_mul_right L hj
  refine le_trans ?_ (h ((j + 1) * L) (Finset.mem_range.2 (by omega)) R le_rfl).1
  rw [Sure.row, ncard_seen]
  refine Nat.cast_le.2 (ncard_le_ncard (inter_subset_inter_right _ (Ioc_subset_Ioc ?_ ?_))
    ((pts_finite Y Z).inter_of_left _))
  · have : (L : ℝ) ≤ R + 1 := by exact_mod_cast hL
    push_cast; linarith
  · push_cast; linarith

/-- **Lifting a bound** for a statistic that agrees with the one of interest off a rare event. -/
theorem lift_off (hn : 0 < n) {S S' : (Fin n → ℝ) → ℝ} {E : Set (Fin n → ℝ)} {a a' b : ℝ}
    (hb : 0 ≤ b) (hS : Lip b S) (hE : ∀ Z ∉ E, S Z = S' Z)
    (h : (sampleLaw n ν).real {Z | a < S' Z} + (sampleLaw n ν).real E ≤ 1 / 2) (ht : 0 ≤ t)
    (ha : a + t * b ≤ a') :
    (sampleLaw n ν).real {Z | Z ∉ E ∧ a' < S' Z} ≤ 4 * Real.exp (-(t ^ 2 / n)) := by
  have h1 : (sampleLaw n ν).real {Z | a < S Z} < 1 - 1 / 4 := by
    refine lt_of_le_of_lt (le_trans (measureReal_mono (s₂ := {Z | a < S' Z} ∪ E) (fun Z hZ => ?_)
      (measure_ne_top _ _)) ((measureReal_union_le _ _).trans h)) (by norm_num)
    by_cases h2 : Z ∈ E
    · exact .inr h2
    · refine .inl ?_
      have h3 : a < S Z := hZ
      rwa [hE Z h2] at h3
  refine le_trans (measureReal_mono (fun Z hZ => ?_) (measure_ne_top _ _))
    ((lift hn hb hS (by norm_num : (0 : ℝ) < 1 / 4) h1 ht).trans_eq (by ring))
  change a + t * b < S Z
  rw [hE Z hZ.1]
  exact ha.trans_lt hZ.2

/-- Everything that must be small for one half. -/
structure HalfBounds (n G H K W q i₀ i₁ R : ℕ) (C K₂ θ η δ t c : ℝ) : Prop where
  pos : 0 < n ∧ 0 < q * q * W ∧ i₀ < i₁ ∧ 0 < K₂ ∧ 0 < θ ∧ 0 < η ∧ 0 ≤ δ ∧ 0 ≤ t ∧ 0 < C
  shape : Shape' G H K W q
  reach : q * q * W ≤ R + 1
  quiet : ((i₁ * (q * q * W) + 1 : ℕ) : ℝ) * (9 / 10) ^ R ≤ 1 / 4
  half : C * (1 / K₂ + δ / θ + 2 / (η ^ 2 * (Finset.Ico i₀ i₁).card)) + δ / θ ≤ 1 / 4
  watch : (q * q * W + 1 : ℕ) * (9 / 10 : ℝ) ^ (q * W) + 2 * K * (9 / 10) ^ H ≤ δ
  size : c = 3 / 2 * R + 20
  square : t * (2 * c ^ 2) ≤ K₂ * (2 * ((q * q * W : ℕ) : ℝ) ^ 2 * (Finset.Ico i₀ i₁).card)
  mean : t * (2 * c) ≤ η * ((q * q * W : ℕ) * (Finset.Ico i₀ i₁).card)
  bad : t * 2 ≤ θ * (Finset.Ico i₀ i₁).card
  zones : t * (2 * (2 * R + 2 * G + 5 : ℕ)) ≤ θ * (Finset.Ico i₀ i₁).card

variable {C : ℝ}

/-- The probability of the event for independent stretches, seen in the sample. -/
theorem inside_half (H0 : ∀ Q : (Fin i₁ → Set ℝ) → Prop,
      (sampleLaw n ν).real {Z | Q fun i => seen (pts Y Z) ((i * (q * q * W) : ℕ) : ℝ)
        (q * q * W : ℕ)} ≤ C * (rows i₁).real {v | Q fun i => part (q * q * W) (v i)})
    (h : HalfBounds n G H K W q i₀ i₁ R C K₂ θ η δ t c) (hl : ∀ i, 0 < lam i)
    (hb : ∀ i, Greedy.gapLaw {w | BadRow G H K W q κ (lam i) (part (q * q * W) w)} ≤
      ENNReal.ofReal δ) :
    (sampleLaw n ν).real {Z | ¬Inside G H K W q k i₀ i₁ κ K₂ θ η lam (row Y (q * q * W) Z)} ≤
      C * (1 / K₂ + δ / θ + 2 / (η ^ 2 * (Finset.Ico i₀ i₁).card)) := by
  obtain ⟨hn, hL, hi, hK, hθ, hη, hδ, ht, hC⟩ := h.pos
  refine le_trans (measureReal_mono (fun Z hZ => ?_) (measure_ne_top _ _))
    ((H0 fun x => ¬∀ y : ℕ → Set ℝ, (∀ i : Fin i₁, y i = x i) →
      Inside G H K W q k i₀ i₁ κ K₂ θ η lam y).trans
        (mul_le_mul_of_nonneg_left (inside_rows hL hi hK hθ hη hδ hl hb) hC.le))
  exact fun h1 => hZ (h1 _ fun i => rfl)

open Classical in
/-- **The part inside of the stretches.** -/
theorem inside_sure (H0 : ∀ Q : (Fin i₁ → Set ℝ) → Prop,
      (sampleLaw n ν).real {Z | Q fun i => seen (pts Y Z) ((i * (q * q * W) : ℕ) : ℝ)
        (q * q * W : ℕ)} ≤ C * (rows i₁).real {v | Q fun i => part (q * q * W) (v i)})
    (hν : Spread ν n Y) (h : HalfBounds n G H K W q i₀ i₁ R C K₂ θ η δ t c) (hl : ∀ i, 0 < lam i)
    (hb : ∀ i, Greedy.gapLaw {w | BadRow G H K W q κ (lam i) (part (q * q * W) w)} ≤
      ENNReal.ofReal δ) :
    (sampleLaw n ν).real {Z | Quiet Y G R (i₁ * (q * q * W)) Z ∧
      ¬Inside G H K W q k i₀ i₁ κ (2 * K₂) (2 * θ) (2 * η) lam (row Y (q * q * W) Z)} ≤
        16 * Real.exp (-(t ^ 2 / n)) := by
  obtain ⟨hn, hL, hi, hK, hθ, hη, hδ, ht, hC⟩ := h.pos
  have hhalf := inside_half (Y := Y) (k := k) (κ := κ) H0 h hl hb
  set L := q * q * W
  set A := Finset.Ico i₀ i₁
  set E : Set (Fin n → ℝ) := {Z | ¬Quiet Y G R (i₁ * L) Z}
  have hE : (sampleLaw n ν).real E ≤ 1 / 4 := (quiet_fail hν G R _).trans h.quiet
  have hc : 0 ≤ c := by rw [h.size]; positivity
  have hcard : ∀ Z ∉ E, ∀ j ∈ A, ((row Y L Z j).ncard : ℝ) ≤ c := fun Z hZ j hj => by
    rw [h.size]
    exact (not_not.1 hZ).row h.reach (Finset.mem_Ico.1 hj).2
  have hδθ : 0 ≤ δ / θ := by positivity
  have total : ∀ {S' : (Fin n → ℝ) → ℝ} {a : ℝ}, (∀ Z, a < S' Z →
      ¬Inside G H K W q k i₀ i₁ κ K₂ θ η lam (row Y L Z)) →
      (sampleLaw n ν).real {Z | a < S' Z} + (sampleLaw n ν).real E ≤ 1 / 2 := fun {S' a} h1 => by
    have h2 := (measureReal_mono (μ := sampleLaw n ν) (s₁ := {Z | a < S' Z}) (fun Z hZ => h1 Z hZ)
      (measure_ne_top _ _)).trans hhalf
    have h3 := h.half
    linarith
  -- the four statistics
  have s1 := lift_off (ν := ν) hn (S := fun Z => ∑ j ∈ A, min (((row Y L Z j).ncard : ℝ) ^ 2) (c ^ 2))
    (S' := fun Z => ∑ j ∈ A, ((row Y L Z j).ncard : ℝ) ^ 2) (E := E)
    (a := K₂ * (2 * (L : ℝ) ^ 2 * A.card)) (a' := 2 * K₂ * (2 * (L : ℝ) ^ 2 * A.card))
    (by positivity)
    (lip_rows A (F := fun _ x => min ((x.ncard : ℝ) ^ 2) (c ^ 2)) (sq_nonneg c) fun j x =>
      ⟨le_min (sq_nonneg _) (sq_nonneg _), min_le_right _ _⟩).1
    (fun Z hZ => Finset.sum_congr rfl fun j hj => min_eq_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard Z hZ j hj) 2))
    (total fun Z hZ h1 => (not_le.2 hZ) h1.squares) ht (by linarith [h.square])
  have s2 := lift_off (ν := ν) hn
    (S := fun Z => ∑ j ∈ A, if BadRow G H K W q κ (lam j) (row Y L Z j) then (1 : ℝ) else 0)
    (S' := fun Z => ∑ j ∈ A, if BadRow G H K W q κ (lam j) (row Y L Z j) then (1 : ℝ) else 0)
    (E := E) (a := θ * A.card) (a' := 2 * θ * A.card) (by norm_num)
    (lip_rows A (F := fun j x => if BadRow G H K W q κ (lam j) x then (1 : ℝ) else 0) zero_le_one
      fun j x => by split_ifs <;> simp).1 (fun Z _ => rfl)
    (total fun Z hZ h1 => (not_le.2 hZ) (by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact h1.few)) ht
    (by linarith [h.bad])
  have hz : ∀ j x, 0 ≤ min (Z G (q * W) L k (lam j) x : ℝ) c ∧
      min (Z G (q * W) L k (lam j) x : ℝ) c ≤ c := fun j x =>
    ⟨le_min (Nat.cast_nonneg _) hc, min_le_right _ _⟩
  have hz' : ∀ Z ∉ E, ∑ j ∈ A, min (Profile.Lln.Z G (q * W) L k (lam j) (row Y L Z j) : ℝ) c =
      ∑ j ∈ A, (Profile.Lln.Z G (q * W) L k (lam j) (row Y L Z j) : ℝ) := fun Z hZ =>
    Finset.sum_congr rfl fun j hj => min_eq_left
      ((Nat.cast_le.2 (Z_le (row_finite Y L Z j) k)).trans (hcard Z hZ j hj))
  set m := ∑ i ∈ A, (L : ℝ) * Profile.Lln.rate G (q * W) L k (lam i)
  have s3 := lift_off (ν := ν) hn (E := E) (a := m + η * (L * A.card))
    (a' := m + 2 * η * (L * A.card)) (by positivity)
    (lip_rows (n := n) (Y := Y) (L := L) A hc hz).1 hz'
    (total fun Z hZ h1 => by
      have h2 := (abs_le.1 h1.mean).2
      have h3 : m + η * (L * A.card) < _ := hZ
      linarith) ht (by linarith [h.mean])
  have s4 := lift_off (ν := ν) hn (E := E) (a := -m + η * (L * A.card))
    (a' := -m + 2 * η * (L * A.card)) (by positivity)
    (lip_rows (n := n) (Y := Y) (L := L) A hc hz).2 (fun Z hZ => congrArg _ (hz' Z hZ))
    (total fun Z hZ h1 => by
      have h2 := (abs_le.1 h1.mean).1
      have h3 : -m + η * (L * A.card) < _ := hZ
      linarith) ht (by linarith [h.mean])
  refine le_trans (measureReal_mono (s₂ := (_ ∪ _) ∪ (_ ∪ _)) (fun Z hZ => ?_)
    (measure_ne_top _ _)) ((measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add s1 s2))
      ((measureReal_union_le _ _).trans (add_le_add s3 s4))).trans_eq (by ring)))
  obtain ⟨g1, g2⟩ := hZ
  have g1 : Z ∉ E := not_not.2 g1
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_and, not_lt] at hno
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hno
  refine g2 ⟨n1 g1, ?_, ?_⟩
  · have := n2 g1
    rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  · rw [abs_le]
    constructor <;> linarith [n3 g1, n4 g1]

open Classical in
/-- **The part outside of the stretches.** -/
theorem outside_sure (hν : Spread ν n Y) (h : HalfBounds n G H K W q i₀ i₁ R C K₂ θ η δ t c)
    {l α β : ℝ} (h0 : α ≤ ((i₀ * (q * q * W) : ℕ) : ℝ)) (h1 : ((i₁ * (q * q * W) : ℕ) : ℝ) < β)
    (hl : (((i₀ * (q * q * W) : ℕ) : ℝ) - α) + (β - ((i₁ * (q * q * W) : ℕ) : ℝ)) ≤ l)
    (hl' : (Finset.Ico i₀ i₁).card * (((q + K) * W : ℕ) : ℝ) ≤ l) :
    (sampleLaw n ν).real {Z | Quiet Y G R (i₁ * (q * q * W)) Z ∧
      ¬Outside G H K W q i₀ i₁ (2 * θ) l α β (pts Y Z)} ≤
        4 * Real.exp (-(t ^ 2 / n)) + 3 * Real.exp (-l) := by
  obtain ⟨hn, hL, hi, hK, hθ, hη, hδ, ht, hC⟩ := h.pos
  set E : Set (Fin n → ℝ) := {Z | ¬Quiet Y G R (i₁ * (q * q * W)) Z}
  have hE : (sampleLaw n ν).real E ≤ 1 / 4 := (quiet_fail hν G R _).trans h.quiet
  have hA : 0 < (Finset.Ico i₀ i₁).card := by rw [Nat.card_Ico]; omega
  have hA' : (0 : ℝ) < (Finset.Ico i₀ i₁).card := by exact_mod_cast hA
  let S (Z : Fin n → ℝ) : ℝ := (((Finset.Ico i₀ i₁).filter fun j =>
    ¬WatchTo G H K W q R (pts Y Z) (j * (q * q * W))).card : ℝ)
  have hhalf : (sampleLaw n ν).real {Z | θ * (Finset.Ico i₀ i₁).card < S Z} ≤ δ / θ := by
    refine le_trans (measureReal_mono (fun Z hZ => ?_) (measure_ne_top _ _))
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (few_events (μ := sampleLaw n ν)
        (Finset.Ico i₀ i₁) hA hδ hθ
        (E := fun i => {Z | ¬Watch G H K W q (pts Y Z) (i * (q * q * W))}) fun i _ => ?_))
    · have hZ : θ * (Finset.Ico i₀ i₁).card < S Z := hZ
      refine hZ.le.trans (Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_))
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
      exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨h2, fun h4 => h3 (WatchTo.of h4)⟩
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal ((watch_fail hν G H K W q _).trans h.watch)
  have s1 := lift_off (ν := ν) hn (S := S) (S' := S) (E := E) (a := θ * (Finset.Ico i₀ i₁).card)
    (a' := 2 * θ * (Finset.Ico i₀ i₁).card) (by positivity) (lip_watch h.shape hL _)
    (fun _ _ => rfl) (by
      have h2 := h.half
      have h3 : 0 ≤ C * (1 / K₂ + δ / θ + 2 / (η ^ 2 * (Finset.Ico i₀ i₁).card)) := by positivity
      linarith) ht (by linarith [h.zones])
  have fin : ∀ I : Set ℝ, MeasurableSet I → (volume.real (I ∩ Ioo 0 Y) ≤ l) →
    (sampleLaw n ν).real {Z | 3 * l ≤ num (pts Y Z) I} ≤ Real.exp (-l) := fun I h1 h2 =>
      edge_fail hν h1 h2
  have s2 := fin (ends α β (q * q * W) i₀ i₁) (measurableSet_Ioc.union measurableSet_Ioo) (by
    refine le_trans (measureReal_mono inter_subset_left ?_) (((measureReal_union_le _ _).trans_eq
      ?_).trans hl)
    · exact ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨measure_Ioc_lt_top, measure_Ioo_lt_top⟩)).ne
    · rw [Real.volume_real_Ioc_of_le h0, Real.volume_real_Ioo_of_le h1.le])
  have s3 := fin (⋃ i ∈ Finset.Ico i₀ i₁, Ioc ((i * (q * q * W) : ℕ) : ℝ)
    (((i * (q * q * W) : ℕ) : ℝ) + ((q + K) * W : ℕ)))
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc)
    ((union_volume _ _ _ Y).trans hl')
  have s4 := fin (⋃ i ∈ Finset.Ico i₀ i₁, Ioc (((i * (q * q * W) : ℕ) : ℝ) + (q * q * W : ℕ) -
    ((q + K) * W : ℕ)) (((i * (q * q * W) : ℕ) : ℝ) + (q * q * W : ℕ)))
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc) (by
      have := (union_volume (Finset.Ico i₀ i₁) (fun i => ((i * (q * q * W) : ℕ) : ℝ) +
        (q * q * W : ℕ) - ((q + K) * W : ℕ)) ((q + K) * W) Y).trans hl'
      simpa only [sub_add_cancel] using this)
  have s5 := integer_fail hn hν
  refine le_trans (measureReal_mono (s₂ := _ ∪ (_ ∪ (_ ∪ (_ ∪ _)))) ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans ((add_le_add s1 ((measureReal_union_le _ _).trans
      (add_le_add s2 ((measureReal_union_le _ _).trans (add_le_add s3
        ((measureReal_union_le _ _).trans (add_le_add s4 s5.le))))))).trans_eq (by ring)))
  rintro Z ⟨g1, g2⟩
  have g1' : Z ∉ E := not_not.2 g1
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_le, not_not, not_and, not_lt] at hno
  obtain ⟨n1, n2, n3, n4, n5⟩ := hno
  refine g2 ⟨(Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)).trans (n1 g1'), n2.le, n3.le,
    n4.le, n5⟩
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨h2, fun h4 => h3 (h4.all h.shape fun b hb => ?_)⟩
  have h5 := Nat.mul_le_mul_right (q * q * W) (Finset.mem_Ico.1 h2).2
  rw [Nat.succ_mul] at h5
  have h6 := (Finset.mem_Icc.1 hb).2
  exact g1 b (Finset.mem_range.2 (by omega))

end TameBins.Sure
