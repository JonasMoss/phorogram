module

public import FrequencyRule.Low
public import FrequencyRule.Compare

/-! # Cutting bins

`Splits e S`: the intervals S are a partition of the bin e. If every bin of a partition B is split,
the pieces are a partition (`refine_free`). `cutLong w v B` cuts the bins that are longer than w
into equal pieces of length between v/2 and v. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {B S : Bins} {e p : ℝ × ℝ} {w v : ℝ} {R : ℝ × ℝ → Bins}

/-- S is a partition of the bin e. -/
structure Splits (e : ℝ × ℝ) (S : Bins) : Prop where
  proper : ∀ p ∈ S, e.1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ e.2
  sep : ∀ p ∈ S, ∀ q ∈ S, p = q ∨ p.2 ≤ q.1 ∨ q.2 ≤ p.1
  covers : ∀ t ∈ Ico e.1 e.2, ∃ p ∈ S, t ∈ Ico p.1 p.2

theorem Splits.self (he : e.1 < e.2) : Splits e {e} where
  proper p hp := by rw [Finset.mem_singleton.mp hp]; exact ⟨le_rfl, he, le_rfl⟩
  sep p hp q hq := Or.inl ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)
  covers t ht := ⟨e, Finset.mem_singleton_self e, ht⟩

theorem Splits.disjoint (h : Splits e S) :
    Set.PairwiseDisjoint (↑S : Set (ℝ × ℝ)) fun p => Ico p.1 p.2 := by
  intro p hp q hq hpq
  refine disjoint_left.mpr fun x hx hy => ?_
  rcases (h.sep p hp q hq).resolve_left hpq with h' | h'
  · exact hx.2.not_ge (h'.trans hy.1)
  · exact hy.2.not_ge (h'.trans hx.1)

theorem Splits.union_eq (h : Splits e S) : (⋃ p ∈ S, Ico p.1 p.2) = Ico e.1 e.2 := by
  refine Subset.antisymm (iUnion₂_subset fun p hp =>
    Ico_subset_Ico (h.proper p hp).1 (h.proper p hp).2.2) fun x hx => ?_
  obtain ⟨p, hp, hx'⟩ := h.covers x hx
  exact mem_iUnion₂.mpr ⟨p, hp, hx'⟩

/-- Integrals over the pieces add up. -/
theorem Splits.sum_int (h : Splits e S) (he : e.1 < e.2) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume e.1 e.2) :
    ∑ p ∈ S, ∫ x in p.1..p.2, φ x = ∫ x in e.1..e.2, φ x := by
  have hi : IntegrableOn φ (Ico e.1 e.2) volume := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le he.le).mp hφ
  rw [intervalIntegral.integral_of_le he.le, ← integral_Ico_eq_integral_Ioc,
    ← h.union_eq, integral_biUnion_finset S (fun _ _ => measurableSet_Ico) h.disjoint fun p hp =>
      hi.mono_set (Ico_subset_Ico (h.proper p hp).1 (h.proper p hp).2.2)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [intervalIntegral.integral_of_le (h.proper p hp).2.1.le, ← integral_Ico_eq_integral_Ioc]

theorem Splits.sum_mass (h : Splits e S) (X : Fin n → ℝ) :
    ∑ p ∈ S, sampleMass X p.1 p.2 = sampleMass X e.1 e.2 := by
  simp only [sampleMass]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : e.1 ≤ X i ∧ X i < e.2
  · obtain ⟨p, hp, hip⟩ := h.covers _ hi
    rw [ite_eq_left hi, Finset.sum_eq_single p, ite_eq_left ⟨hip.1, hip.2⟩]
    · exact fun q hq hne => ite_eq_right fun h' =>
        disjoint_left.mp (h.disjoint hq hp hne) ⟨h'.1, h'.2⟩ hip
    · exact fun h' => (h' hp).elim
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun p hp => ite_eq_right fun h' => hi ?_
    exact ⟨(h.proper p hp).1.trans h'.1, h'.2.trans_le (h.proper p hp).2.2⟩

/-! ### Refinements -/

theorem refine_free (hB : FreePartition B) (hR : ∀ e ∈ B, Splits e (R e)) :
    FreePartition (B.biUnion R) := by
  refine ⟨fun p hp => ?_, fun _ _ => ⟨trivial, trivial⟩, fun p hp q hq => ?_, fun t ht => ?_⟩
  · obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h0, -, h1⟩ := hB.proper e he
    obtain ⟨a, b, c⟩ := (hR e he).proper p hpe
    exact ⟨h0.trans a, b, c.trans h1⟩
  · obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨d, hd, hqd⟩ := Finset.mem_biUnion.mp hq
    have a := (hR e he).proper p hpe
    have b := (hR d hd).proper q hqd
    rcases hB.sep e he d hd with rfl | h | h
    · exact (hR e he).sep p hpe q hqd
    · exact Or.inr (Or.inl (a.2.2.trans (h.trans b.1)))
    · exact Or.inr (Or.inr (b.2.2.trans (h.trans a.1)))
  · obtain ⟨e, he, hte⟩ := hB.covers t ht
    obtain ⟨p, hp, htp⟩ := (hR e he).covers t hte
    exact ⟨p, Finset.mem_biUnion.mpr ⟨e, he, hp⟩, htp⟩

theorem refine_sum (hB : FreePartition B) (hR : ∀ e ∈ B, Splits e (R e)) (φ : ℝ × ℝ → ℝ) :
    ∑ p ∈ B.biUnion R, φ p = ∑ e ∈ B, ∑ p ∈ R e, φ p := by
  refine Finset.sum_biUnion fun e he d hd hne => Finset.disjoint_left.mpr fun p hp hq => ?_
  have a := (hR e he).proper p hp
  have b := (hR d hd).proper p hq
  exact disjoint_left.mp (hB.disjoint he hd hne)
    (show p.1 ∈ Ico e.1 e.2 from ⟨a.1, a.2.1.trans_le a.2.2⟩) ⟨b.1, b.2.1.trans_le b.2.2⟩

/-- An integral over a bin of a function that is known on the inside of the bin. -/
theorem bin_congr {u z : ℝ → ℝ} (he : e.1 < e.2) (h : ∀ x ∈ Ico e.1 e.2, u x = z x) :
    ∫ x in e.1..e.2, u x = ∫ x in e.1..e.2, z x := by
  rw [intervalIntegral.integral_of_le he.le, intervalIntegral.integral_of_le he.le,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico h

theorem hist_pow_int (B : Bins) (X : Fin n → ℝ) :
    IntervalIntegrable (histogram X B) volume 0 1 := by
  simpa using mul_int (histogram_memLp X B) (cont_memLp (continuous_const (y := (1:ℝ))))

/-- The refined histogram has the same integral over the old bins. -/
theorem refine_int (hB : FreePartition B) (hR : ∀ e ∈ B, Splits e (R e)) (X : Fin n → ℝ)
    (he : e ∈ B) : ∫ x in e.1..e.2, histogram X (B.biUnion R) x = sampleMass X e.1 e.2 := by
  have hF := refine_free hB hR
  rw [← (hR e he).sum_int (hB.proper e he).2.1 (bin_int hB he (hist_pow_int _ X)),
    ← (hR e he).sum_mass X]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ∈ B.biUnion R := Finset.mem_biUnion.mpr ⟨e, he, hp⟩
  have hl := (hF.proper p hp').2.1
  rw [bin_congr hl fun x hx => hF.histogram_eq X hp' hx, intervalIntegral.integral_const,
    smul_eq_mul, sampleHeight]
  have := (sub_pos.mpr hl).ne'
  field_simp

/-- **Orthogonality.** Refining a histogram adds the energy of the difference. -/
theorem refine_energy (hB : FreePartition B) (hR : ∀ e ∈ B, Splits e (R e)) (X : Fin n → ℝ) :
    ∫ x in (0:ℝ)..1, histogram X (B.biUnion R) x ^ 2 =
      (∫ x in (0:ℝ)..1, histogram X B x ^ 2) +
        ∫ x in (0:ℝ)..1, (histogram X (B.biUnion R) x - histogram X B x) ^ 2 := by
  have m1 := histogram_memLp X B
  have m2 := histogram_memLp X (B.biUnion R)
  have h1 : ∫ x in (0:ℝ)..1, histogram X (B.biUnion R) x * histogram X B x =
      ∫ x in (0:ℝ)..1, histogram X B x ^ 2 := by
    rw [← bins_sum hB (mul_int m2 m1), ← bins_sum hB (memLp_sq_int m1)]
    refine Finset.sum_congr rfl fun e he => ?_
    have hl := (hB.proper e he).2.1
    have hh : ∀ x ∈ Ico e.1 e.2, histogram X B x = sampleHeight X e.1 e.2 :=
      fun x hx => hB.histogram_eq X he hx
    rw [bin_congr hl fun x hx => by rw [hh x hx], intervalIntegral.integral_mul_const,
      refine_int hB hR X he, bin_congr (u := fun x => histogram X B x ^ 2) hl
        fun x hx => by rw [hh x hx], intervalIntegral.integral_const, smul_eq_mul, sampleHeight]
    have := (sub_pos.mpr hl).ne'
    field_simp
  have e (x : ℝ) : (histogram X (B.biUnion R) x - histogram X B x) ^ 2 =
      histogram X (B.biUnion R) x ^ 2 - 2 * (histogram X (B.biUnion R) x * histogram X B x) +
        histogram X B x ^ 2 := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((memLp_sq_int m2).sub ((mul_int m2 m1).const_mul 2))
    (memLp_sq_int m1), intervalIntegral.integral_sub (memLp_sq_int m2) ((mul_int m2 m1).const_mul 2),
    intervalIntegral.integral_const_mul, h1]
  ring

/-! ### Equal pieces -/

/-- N equal pieces of e. -/
def evenCut (e : ℝ × ℝ) (N : ℕ) : Bins :=
  (evenBins N).image fun p => (e.1 + (e.2 - e.1) * p.1, e.1 + (e.2 - e.1) * p.2)

theorem evenCut_splits (he : e.1 < e.2) {N : ℕ} (hN : 0 < N) : Splits e (evenCut e N) := by
  have hl := sub_pos.mpr he
  have hB := (evenBins_short hN).1
  refine ⟨fun p hp => ?_, fun p hp q hq => ?_, fun t ht => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h0, h1, h2⟩ := hB.proper a ha
    refine ⟨by simpa using mul_nonneg hl.le h0, ?_, ?_⟩
    · simpa using mul_lt_mul_of_pos_left h1 hl
    · have := mul_le_mul_of_nonneg_left h2 hl.le
      dsimp only; linarith
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    rcases hB.sep a ha b hb with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simpa using mul_le_mul_of_nonneg_left h hl.le))
    · exact Or.inr (Or.inr (by simpa using mul_le_mul_of_nonneg_left h hl.le))
  · obtain ⟨a, ha, h1, h2⟩ := hB.covers ((t - e.1) / (e.2 - e.1))
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hl.le, (div_lt_one hl).mpr (by linarith [ht.2])⟩
    rw [le_div_iff₀ hl] at h1
    rw [div_lt_iff₀ hl] at h2
    exact ⟨_, Finset.mem_image_of_mem _ ha, by dsimp only; linarith, by dsimp only; linarith⟩

theorem evenCut_length {N : ℕ} (hN : 0 < N) (hp : p ∈ evenCut e N) :
    p.2 - p.1 = (e.2 - e.1) / N := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only; field_simp; ring

/-- Pieces of e of length between v/2 and v. -/
def pieces (v : ℝ) (e : ℝ × ℝ) : Bins := evenCut e ⌈(e.2 - e.1) / v⌉₊

theorem pieces_splits (hv : 0 < v) (he : e.1 < e.2) : Splits e (pieces v e) :=
  evenCut_splits he (Nat.ceil_pos.mpr (div_pos (sub_pos.mpr he) hv))

theorem pieces_length (hv : 0 < v) (he : v ≤ e.2 - e.1) (hp : p ∈ pieces v e) :
    v/2 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ v := by
  have hl : 0 < e.2 - e.1 := hv.trans_le he
  have h0 : 0 < (e.2 - e.1) / v := div_pos hl hv
  have hN := Nat.ceil_pos.mpr h0
  have hN' : (0:ℝ) < ⌈(e.2 - e.1) / v⌉₊ := by exact_mod_cast hN
  rw [evenCut_length hN hp]
  have h1 : (e.2 - e.1) / v ≤ ⌈(e.2 - e.1) / v⌉₊ := Nat.le_ceil _
  have h2 := Nat.ceil_lt_add_one h0.le
  have h3 : 1 ≤ (e.2 - e.1) / v := (one_le_div hv).mpr he
  have e1 : (e.2 - e.1) / v * v = e.2 - e.1 := div_mul_cancel₀ _ hv.ne'
  constructor
  · rw [le_div_iff₀ hN']; nlinarith
  · rw [div_le_iff₀ hN']; nlinarith

/-- The pieces of a bin if it is longer than w, else the bin. -/
def cutBin (w v : ℝ) (e : ℝ × ℝ) : Bins := if w < e.2 - e.1 then pieces v e else {e}

/-- The bins longer than w are cut into pieces of length between v/2 and v. -/
def cutLong (w v : ℝ) (B : Bins) : Bins := B.biUnion (cutBin w v)

theorem cutBin_splits (hv : 0 < v) (he : e.1 < e.2) : Splits e (cutBin w v e) := by
  unfold cutBin; split_ifs
  · exact pieces_splits hv he
  · exact Splits.self he

theorem cutLong_short (hv : 0 < v) (hvw : v ≤ w) (hB : FreePartition B) :
    Short w (cutLong w v B) := by
  refine ⟨refine_free hB fun e he => cutBin_splits hv (hB.proper e he).2.1, fun p hp => ?_⟩
  obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp
  unfold cutBin at hpe
  split_ifs at hpe with h
  · exact (pieces_length hv (hvw.trans h.le) hpe).2.trans hvw
  · rw [Finset.mem_singleton.mp hpe]; exact not_lt.mp h

end OracleCount.FrequencyRule
