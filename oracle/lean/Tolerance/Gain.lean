module

public import Threshold.Gain
public import Budget.SmallGain
import Mathlib.Tactic

/-! # Three new knots in each window

A knot at a zero of the gap does not change the histogram (`knot_zero`, `knot_zeros`). So if the gap
takes large values of both signs in turn in a window without a knot, then two zeros p < q of the gap
can be made the ends of a bin, and a split of this bin at a point with a small gap lowers the loss.
The gains of disjoint windows add up (`gain_windows`). -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk AlmostSure SharpCount Budget Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {l r t : ℝ}

/-- The two parts of a bin have the height of the bin if the gap vanishes at the cut. -/
theorem zero_height (hlt : l < t) (htr : t < r) (h : leftCDF X t = fittedCDF X l r t) :
    sampleHeight X l t = sampleHeight X l r ∧ sampleHeight X t r = sampleHeight X l r := by
  have h1 := sub_pos.mpr hlt
  have h2 := sub_pos.mpr htr
  have h3 := sub_pos.mpr (hlt.trans htr)
  have e0 : sampleMass X l r = sampleHeight X l r * (r-l) := by
    rw [sampleHeight]; field_simp
  have e1 : sampleMass X l t = sampleHeight X l r * (t-l) := by
    rw [sampleMass_eq X hlt.le, h, fittedCDF]; ring
  have e2 := sampleMass_split X hlt.le htr.le
  constructor
  · rw [sampleHeight, e1]; field_simp
  · have e3 : sampleMass X t r = sampleHeight X l r * (r-t) := by rw [e0, e1] at e2; linarith
    rw [sampleHeight, e3]; field_simp

/-- **A knot at a zero of the gap.** -/
theorem knot_zero (hD : Dens f g) (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (hn : 0 < n)
    (ht : t ∈ Ioo (0:ℝ) 1) (h0 : gap X B t = 0) :
    ∃ Q, FreePartition Q ∧ lossOf f X Q = lossOf f X B ∧
      (∀ z, histogram X Q z = histogram X B z) ∧ OracleCount.IsKnot Q t ∧
      (∀ u, OracleCount.IsKnot B u → OracleCount.IsKnot Q u) ∧
      ∀ e ∈ Q, (e.1 ∈ endsOf B ∨ e.1 = t) ∧ (e.2 ∈ endsOf B ∨ e.2 = t) := by
  classical
  by_cases hk : OracleCount.IsKnot B t
  · exact ⟨B, hB, rfl, fun _ => rfl, hk, fun _ h => h, fun e he =>
      ⟨.inl (fst_endsOf he), .inl (snd_endsOf he)⟩⟩
  obtain ⟨e, he, hte⟩ := hB.covers t ⟨ht.1.le, ht.2⟩
  have hlt : e.1 < t := by
    refine hte.1.lt_of_ne fun h1 => hk fun d hd h2 => ?_
    rcases hB.sep d hd e he with rfl | h3 | h3
    · exact absurd h1 h2.ne
    · exact h3.trans hte.1
    · have := (hB.proper e he).2.1; linarith
  have htr : t < e.2 := hte.2
  obtain ⟨p1, p2, p3⟩ := hB.proper e he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : leftCDF X t = fittedCDF X e.1 e.2 t := by
    rw [gap, hB.integral_eq_fittedCDF hX he ⟨hte.1, hte.2.le⟩] at h0
    rcases mul_eq_zero.mp h0 with h | h <;> linarith
  obtain ⟨q1, q2⟩ := zero_height hlt htr h1
  have sepe (d) (hd : d ∈ B.erase e) : d.2 ≤ e.1 ∨ e.2 ≤ d.1 := by
    obtain ⟨a1, a2⟩ := Finset.mem_erase.mp hd
    exact (hB.sep d a2 e he).resolve_left a1
  have hne : (e.1,t) ≠ (t,e.2) := fun h => hlt.ne (congrArg Prod.fst h)
  have n1 : (t,e.2) ∉ B.erase e := fun h => by
    rcases sepe _ h with h2 | h2 <;> simp only at h2 <;> linarith
  have n2 : (e.1,t) ∉ insert (t,e.2) (B.erase e) := fun h => by
    rcases Finset.mem_insert.mp h with h2 | h2
    · exact hne h2
    · rcases sepe _ h2 with h2 | h2 <;> simp only at h2 <;> linarith
  have hsum (φ : ℝ × ℝ → ℝ) (hφ : φ (e.1,t) + φ (t,e.2) = φ e) :
      ∑ d ∈ insert (e.1,t) (insert (t,e.2) (B.erase e)), φ d = ∑ d ∈ B, φ d := by
    rw [Finset.sum_insert n2, Finset.sum_insert n1, ← Finset.add_sum_erase B φ he, ← hφ]; ring
  have mem (d) : d ∈ insert (e.1,t) (insert (t,e.2) (B.erase e)) ↔
      d = (e.1,t) ∨ d = (t,e.2) ∨ d ∈ B.erase e := by simp only [Finset.mem_insert]
  refine ⟨insert (e.1,t) (insert (t,e.2) (B.erase e)), ⟨fun d hd => ?_, fun _ _ =>
    ⟨trivial, trivial⟩, fun d hd d' hd' => ?_, fun z hz => ?_⟩, ?_, fun z => ?_, ?_, ?_, ?_⟩
  · rcases (mem d).mp hd with rfl | rfl | hd
    · exact ⟨p1, hlt, ht.2.le⟩
    · exact ⟨ht.1.le, htr, p3⟩
    · exact hB.proper d (Finset.mem_of_mem_erase hd)
  · rcases (mem d).mp hd with rfl | rfl | hd <;> rcases (mem d').mp hd' with rfl | rfl | hd'
    · exact .inl rfl
    · exact .inr (.inl le_rfl)
    · rcases sepe _ hd' with h | h
      · exact .inr (.inr h)
      · exact .inr (.inl (htr.le.trans h))
    · exact .inr (.inr le_rfl)
    · exact .inl rfl
    · rcases sepe _ hd' with h | h
      · exact .inr (.inr (h.trans hlt.le))
      · exact .inr (.inl h)
    · rcases sepe _ hd with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (htr.le.trans h))
    · rcases sepe _ hd with h | h
      · exact .inr (.inl (h.trans hlt.le))
      · exact .inr (.inr h)
    · exact hB.sep d (Finset.mem_of_mem_erase hd) d' (Finset.mem_of_mem_erase hd')
  · obtain ⟨d, hd, hzd⟩ := hB.covers z hz
    by_cases hde : d = e
    · subst hde
      rcases lt_or_ge z t with h2 | h2
      · exact ⟨_, (mem _).mpr (.inl rfl), hzd.1, h2⟩
      · exact ⟨_, (mem _).mpr (.inr (.inl rfl)), h2, hzd.2⟩
    · exact ⟨d, (mem _).mpr (.inr (.inr (Finset.mem_erase.mpr ⟨hde, hd⟩))), hzd⟩
  · refine hsum (fun d => binLossOf f X d.1 d.2) ?_
    simp only [binLossOf, q1, q2]
    exact intervalIntegral.integral_add_adjacent_intervals
      (((hD.cont.sub continuous_const).pow 2).intervalIntegrable _ _)
      (((hD.cont.sub continuous_const).pow 2).intervalIntegrable _ _)
  · refine hsum (fun d => (Ico d.1 d.2).indicator (fun _ => sampleHeight X d.1 d.2) z) ?_
    simp only [q1, q2]
    rw [← Ico_union_Ico_eq_Ico hlt.le htr.le, indicator_union_of_disjoint]
    exact Set.disjoint_left.mpr fun y h2 h3 => h2.2.not_ge h3.1
  · intro d hd hdt
    rcases (mem d).mp hd with rfl | rfl | hd
    · exact le_rfl
    · exact absurd hdt (lt_irrefl _)
    · rcases sepe _ hd with h | h
      · exact h.trans hlt.le
      · exact absurd (htr.trans_le h) hdt.not_gt
  · intro u hu d hd hdu
    rcases (mem d).mp hd with rfl | rfl | hd
    · exact htr.le.trans (hu e he hdu)
    · exact hu e he (hlt.trans hdu)
    · exact hu d (Finset.mem_of_mem_erase hd) hdu
  · intro d hd
    rcases (mem d).mp hd with rfl | rfl | hd
    · exact ⟨.inl (fst_endsOf he :), .inr rfl⟩
    · exact ⟨.inr rfl, .inl (snd_endsOf he :)⟩
    · exact ⟨.inl (fst_endsOf (Finset.mem_of_mem_erase hd)),
        .inl (snd_endsOf (Finset.mem_of_mem_erase hd))⟩

theorem gap_congr {Q : Bins} (h : ∀ z, histogram X Q z = histogram X B z) (x : ℝ) :
    gap X Q x = gap X B x := by simp only [gap, h]

/-- Finitely many knots at zeros of the gap. -/
theorem knot_zeros (hD : Dens f g) (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (hn : 0 < n)
    (Z : Finset ℝ) (hZ : ∀ t ∈ Z, t ∈ Ioo (0:ℝ) 1 ∧ gap X B t = 0) :
    ∃ Q, FreePartition Q ∧ lossOf f X Q = lossOf f X B ∧
      (∀ z, histogram X Q z = histogram X B z) ∧ (∀ t ∈ Z, OracleCount.IsKnot Q t) ∧
      ∀ e ∈ Q, (e.1 ∈ endsOf B ∨ e.1 ∈ Z) ∧ (e.2 ∈ endsOf B ∨ e.2 ∈ Z) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨B, hB, rfl, fun _ => rfl, by simp, fun e he =>
      ⟨.inl (fst_endsOf he), .inl (snd_endsOf he)⟩⟩
  | insert t Z _ ih =>
    obtain ⟨Q, h1, h2, h3, h4, h5⟩ := ih fun s hs => hZ s (Finset.mem_insert_of_mem hs)
    obtain ⟨t1, t2⟩ := hZ t (Finset.mem_insert_self _ _)
    obtain ⟨Q', k1, k2, k3, k4, k5, k6⟩ := knot_zero hD h1 hX hn t1 (by rw [gap_congr h3, t2])
    refine ⟨Q', k1, k2.trans h2, fun z => (k3 z).trans (h3 z), fun s hs => ?_, fun e he => ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact k4
      · exact k5 s (h4 s hs)
    · have key (x : ℝ) (hx : x ∈ endsOf Q ∨ x = t) : x ∈ endsOf B ∨ x ∈ insert t Z := by
        rcases hx with hx | rfl
        · have : x ∈ endsOf B ∨ x ∈ Z := by
            rcases Finset.mem_union.mp hx with hx | hx <;>
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
            · exact (h5 d hd).1
            · exact (h5 d hd).2
          exact this.imp_right Finset.mem_insert_of_mem
        · exact .inr (Finset.mem_insert_self _ _)
      exact ⟨key _ (k6 e he).1, key _ (k6 e he).2⟩

/-- The gap takes large values of both signs in turn at six points, no knot lies between them, and
f' is close to a. -/
structure Zigzag (g : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (c ℓ a : ℝ) (y : ℕ → ℝ) : Prop where
  left : 0 ≤ y 0
  right : y 5 ≤ 1
  step : ∀ k < 5, y k + ℓ ≤ y (k+1)
  free : ∀ e ∈ endsOf B, e ∉ Ioo (y 0) (y 5)
  high : ∀ k < 3, n*(c*ℓ^2/4) ≤ gap X B (y (2*k))
  low : ∀ k < 3, gap X B (y (2*k+1)) ≤ -(n*(c*ℓ^2/4))
  steep : c ≤ |a|
  near : ∀ p ∈ Icc (y 0) (y 1), ∀ q ∈ Icc (y 4) (y 5), NearSlope g a p q

theorem gap_pass (hB : FreePartition B) {x y v : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1)
    (hx : v ≤ gap X B x) (hy : gap X B y ≤ v) : ∃ z ∈ Icc x y, gap X B z = v := by
  have h2 : ContinuousOn (fun x => (n:ℝ)*∫ z in (0:ℝ)..x, histogram X B z) (Icc x y) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine (intervalIntegral.continuousOn_primitive_interval' (hB.histogram_integrable X)
      left_mem_uIcc).mono ?_
    rw [uIcc_of_le zero_le_one]
    exact Icc_subset_Icc h0 h1
  have e (z : ℝ) : gap X B z = n*leftCDF X z - n*∫ z in (0:ℝ)..z, histogram X B z := by
    rw [gap, mul_sub]
  simp only [e] at hx hy ⊢
  exact exists_pass (N := fun z => n*leftCDF X z)
    (fun a b hab => mul_le_mul_of_nonneg_left (leftCDF_mono X hab) (Nat.cast_nonneg n)) h2 hxy hx hy

/-- The three points in one window. -/
theorem Zigzag.points (hB : FreePartition B) (hn : 0 < n) {c ℓ a : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ)
    {y : ℕ → ℝ} (h : Zigzag g X B c ℓ a y) : ∃ p x q, p ∈ Ioo (y 0) (y 5) ∧ q ∈ Ioo (y 0) (y 5) ∧
      p + ℓ ≤ x ∧ x + ℓ ≤ q ∧ gap X B p = 0 ∧ gap X B q = 0 ∧ NearSlope g a p q ∧
      gap X B x = -((n:ℝ)*((SignType.sign a:ℝ) * (c*ℓ^2/4))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < n*(c*ℓ^2/4) := by positivity
  have s0 := h.step 0 (by norm_num)
  have s1 := h.step 1 (by norm_num)
  have s2 := h.step 2 (by norm_num)
  have s3 := h.step 3 (by norm_num)
  have s4 := h.step 4 (by norm_num)
  have a0 := h.high 0 (by norm_num)
  have a1 := h.low 0 (by norm_num)
  have a2 := h.high 1 (by norm_num)
  have a3 := h.low 1 (by norm_num)
  have a4 := h.high 2 (by norm_num)
  have a5 := h.low 2 (by norm_num)
  have b0 := h.left
  have b1 := h.right
  norm_num at s0 s1 s2 s3 s4 a0 a1 a2 a3 a4 a5
  obtain ⟨p, hp, hp0⟩ := gap_pass (X := X) (v := 0) hB b0 (by linarith) (by linarith) (by linarith)
    (show gap X B (y 1) ≤ 0 by linarith)
  obtain ⟨q, hq, hq0⟩ := gap_pass (X := X) (v := 0) hB (show 0 ≤ y 4 by linarith) (by linarith) b1
    (by linarith) (by linarith)
  have hs : |(SignType.sign a : ℝ)| ≤ 1 := by
    rcases lt_trichotomy a 0 with h | h | h <;> simp [h]
  generalize (SignType.sign a : ℝ) = σ at hs ⊢
  have hs' := abs_le.mp (show |-((n:ℝ)*(σ * (c*ℓ^2/4)))| ≤ n*(c*ℓ^2/4) by
    rw [abs_neg, show (n:ℝ)*(σ * (c*ℓ^2/4)) = σ * (n*(c*ℓ^2/4)) by ring, abs_mul, abs_of_pos hv]
    exact mul_le_of_le_one_left hv.le hs)
  obtain ⟨x, hx, hx0⟩ := gap_pass (X := X) (v := -((n:ℝ)*(σ * (c*ℓ^2/4)))) hB
    (show 0 ≤ y 2 by linarith) (show y 2 ≤ y 3 by linarith) (by linarith) (by linarith)
    (by linarith)
  have p1 : y 0 < p := hp.1.lt_of_ne fun e => by rw [← e] at hp0; linarith
  have q1 : q < y 5 := hq.2.lt_of_ne fun e => by rw [e] at hq0; linarith
  exact ⟨p, x, q, ⟨p1, by linarith [hp.2]⟩, ⟨by linarith [hq.1], q1⟩, by linarith [hp.2, hx.1],
    by linarith [hq.1, hx.2], hp0, hq0, h.near p hp q hq, hx0⟩

/-- **The gains add up.** -/
theorem gain_windows (hD : Dens f g) (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (hn : 0 < n)
    {c ℓ K : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q)
    {ι : Type*} (F : Finset ι) (a : ι → ℝ) (y : ι → ℕ → ℝ)
    (hF : ∀ i ∈ F, Zigzag g X B c ℓ (a i) (y i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → y i 5 ≤ y j 0 ∨ y j 5 ≤ y i 0) :
    F.card * (c^2*ℓ^3/8) ≤ lossOf f X B - K := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hpt (i) (hi : i ∈ F) := (hF i hi).points hB hn hc hℓ
  choose! p x q h1 h2 h3 h4 h5 h6 h7 h8 using hpt
  let Z := F.image p ∪ F.image q
  have mZ (t) : t ∈ Z ↔ ∃ i ∈ F, t = p i ∨ t = q i := by
    simp only [Z, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, hi, .inl h.symm⟩
      · exact ⟨i, hi, .inr h.symm⟩
    · rintro ⟨i, hi, h | h⟩
      · exact .inl ⟨i, hi, h.symm⟩
      · exact .inr ⟨i, hi, h.symm⟩
  obtain ⟨Q, k1, k2, k3, k4, k5⟩ := knot_zeros hD hB hX hn Z fun t ht => by
    obtain ⟨i, hi, h⟩ := (mZ t).mp ht
    have b0 := (hF i hi).left
    have b1 := (hF i hi).right
    rcases h with rfl | rfl
    · exact ⟨⟨by linarith [(h1 i hi).1], by linarith [(h1 i hi).2]⟩, h5 i hi⟩
    · exact ⟨⟨by linarith [(h2 i hi).1], by linarith [(h2 i hi).2]⟩, h6 i hi⟩
  have hmem (i) (hi : i ∈ F) : (p i, q i) ∈ Q := by
    have b0 := (hF i hi).left
    have b1 := (hF i hi).right
    obtain ⟨e, he, e1, e2⟩ := k1.covers (p i) ⟨by linarith [(h1 i hi).1], by linarith [(h1 i hi).2]⟩
    have c1 : e.1 = p i := by
      by_contra hne
      exact e2.not_ge (k4 (p i) ((mZ _).mpr ⟨i, hi, .inl rfl⟩) e he (e1.lt_of_ne hne))
    have c2 : e.2 ≤ q i := k4 (q i) ((mZ _).mpr ⟨i, hi, .inr rfl⟩) e he (by
      rw [c1]; linarith [h3 i hi, h4 i hi])
    have c3 : e.2 ∈ Ioo (y i 0) (y i 5) := ⟨(h1 i hi).1.trans e2, c2.trans_lt (h2 i hi).2⟩
    have c4 : e.2 = q i := by
      rcases (k5 e he).2 with h | h
      · exact absurd c3 ((hF i hi).free _ h)
      · obtain ⟨j, hj, h⟩ := (mZ _).mp h
        by_cases hij : i = j
        · subst hij
          rcases h with h | h
          · exact absurd h e2.ne'
          · exact h
        · have c5 : e.2 ∈ Ioo (y j 0) (y j 5) := by
            rcases h with h | h
            · exact h ▸ h1 j hj
            · exact h ▸ h2 j hj
          rcases hd i hi j hj hij with h | h
          · linarith [c3.2, c5.1]
          · linarith [c3.1, c5.2]
    rw [← c1, ← c4]; exact he
  have hlx (i) (hi : i ∈ F) : p i < x i := by linarith [h3 i hi]
  have hxr (i) (hi : i ∈ F) : x i < q i := by linarith [h4 i hi]
  have g1 := gains_le (f := f) (X := X) hK (l := p) (r := q)
    (C := fun i => {(p i, x i)} ∪ {(x i, q i)}) F k1 (fun i hi => by
      obtain ⟨a1, a2, -⟩ := bin_knots k1 (hmem i hi)
      obtain ⟨p1, p2, p3⟩ := k1.proper _ (hmem i hi)
      exact ⟨p1, p2, p3, a1, a2, (split_patch (f := f) (X := X) (hlx i hi) (hxr i hi)).1⟩)
    fun i hi j hj hij => by
      rcases hd i hi j hj hij with h | h
      · exact .inl (by linarith [(h2 i hi).2, (h1 j hj).1])
      · exact .inr (by linarith [(h2 j hj).2, (h1 i hi).1])
  rw [← k2]
  refine le_trans ?_ g1
  rw [← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
  have e0 : insideBins Q (p i) (q i) = {(p i, q i)} := (bin_knots k1 (hmem i hi)).2.2
  rw [e0, (split_patch (hlx i hi) (hxr i hi)).2, lossOf, Finset.sum_singleton]
  have hca := (hF i hi).steep
  have d1 : ℓ ≤ x i - p i := by linarith [h3 i hi]
  have d2 : ℓ ≤ q i - x i := by linarith [h4 i hi]
  have hgap : fittedCDF X (p i) (q i) (x i) - leftCDF X (x i) =
      SignType.sign (a i) * (c*ℓ^2/4) := by
    have e1 := h8 i hi
    rw [← gap_congr k3, gap, k1.integral_eq_fittedCDF hX (hmem i hi)
      ⟨(hlx i hi).le, (hxr i hi).le⟩, ← mul_neg] at e1
    have := mul_left_cancel₀ hn'.ne' e1
    linarith
  have g2 := hD.gain_small (h7 i hi) (hlx i hi) (hxr i hi)
    (by positivity : 0 ≤ c*ℓ^2/4) (by
      have : c*ℓ^2 ≤ |a i| * ((x i-p i)*(q i-x i)) := by
        have : ℓ*ℓ ≤ (x i-p i)*(q i-x i) := mul_le_mul d1 d2 hℓ.le (by linarith)
        rw [sq]; exact mul_le_mul hca this (by positivity) (abs_nonneg _)
      linarith) hgap
  have g3 : c^2*ℓ^3/8 ≤ (q i-p i)*(c*ℓ^2/4)*|a i|/4 := by
    calc c^2*ℓ^3/8 = (2*ℓ)*(c*ℓ^2/4)*c/4 := by ring
      _ ≤ _ := by
        have e2 : 2*ℓ ≤ q i-p i := by linarith
        have e3 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ c*ℓ^2/4)
        have e4 := mul_le_mul e3 hca hc.le
          (mul_nonneg (by linarith) (by positivity) : 0 ≤ (q i-p i)*(c*ℓ^2/4))
        linarith
  linarith

end OracleCount.Tolerance
