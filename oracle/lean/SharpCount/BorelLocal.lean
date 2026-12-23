module

public import SharpCount.BorelCurve
import Mathlib.Tactic

/-! # Bin contents of the completed partition on one interval

For one sample. The bins of the completed partition inside [l,r] have knots s₀ ≤ ... ≤ s_M. Their
ranks form the data of `LocalFit` on the time interval from s₀ to s_M. Contact holds because the
completed partition has a knot at every zero of the gap. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n k q M : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {C : Bins} {T lo hi l r x E U η : ℝ}
  {s : ℕ → ℝ}

/-! ### Ranks of a weakly increasing list -/

theorem image_range_succ (c : ℕ → ℤ) (N : ℕ) :
    (Finset.range (N + 1 + 1)).image c = insert (c (N + 1)) ((Finset.range (N + 1)).image c) := by
  rw [Finset.range_add_one, Finset.image_insert]

theorem ranks_gaps {c : ℕ → ℤ} (hc : Monotone c) {k : ℤ} (hk : k ≠ 0) (N : ℕ) :
    setGaps k ((Finset.range (N + 1)).image c) =
      ∑ i ∈ Finset.range N, if c (i + 1) - c i = k then 1 else 0 := by
  induction N with
  | zero => simp [setGaps]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, image_range_succ]
    have hm : c N ∈ (Finset.range (N + 1)).image c := Finset.mem_image_of_mem _ (by simp)
    have hmax : ∀ a ∈ (Finset.range (N + 1)).image c, a ≤ c N := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rcases (hc (Nat.le_succ N)).eq_or_lt with h | h
    · rw [Nat.succ_eq_add_one] at h
      rw [← h, Finset.insert_eq_of_mem hm, sub_self, ite_eq_right hk.symm, add_zero]
    · exact setGaps_insert_max hm hmax h

theorem ranks_card {c : ℕ → ℤ} (hc : Monotone c) (N : ℕ) :
    ((Finset.range (N + 1)).image c).card =
      (∑ i ∈ Finset.range N, if c i < c (i + 1) then 1 else 0) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, image_range_succ]
    rcases (hc (Nat.le_succ N)).eq_or_lt with h | h
    · rw [Nat.succ_eq_add_one] at h
      rw [← h, Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (by simp)), ih]
      simp
    · have hnot : c (N + 1) ∉ (Finset.range (N + 1)).image c := by
        intro ha
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ha
        have := hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        exact (h.trans_le (he ▸ this)).false
      rw [Finset.card_insert_of_notMem hnot, ih, ite_eq_left h]

/-! ### Bins inside an interval -/

/-- The bins of C inside [l,r]. -/
def inside (C : Bins) (l r : ℝ) : Bins := C.filter fun e => l ≤ e.1 ∧ e.2 ≤ r

/-- The bins inside [l,r] are consecutive, and the gap is zero at their ends. -/
theorem inside_seq (hC : FreePartition C) (hX : ∀ i, 0 ≤ X i) (l r : ℝ) :
    inside C l r = ∅ ∨ ∃ (s : ℕ → ℝ) (M : ℕ), Monotone s ∧ (∀ j ≤ M, s j ∈ Icc l r) ∧
      (∀ j ≤ M, gap X C (s j) = 0) ∧ inside C l r = seqBins s M := by
  classical
  obtain ⟨t, hm, h0, h1, hB⟩ := hC.exists_seq le_rfl
  set N := C.card
  have hg : ∀ i ≤ N, gap X C (t i) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      have h2 : leftCDF X 0 = 0 := by simp [leftCDF, fun j => not_lt.mpr (hX j)]
      rw [h0, gap, h2]; simp
    | succ i ih =>
      intro hi
      rcases (hm (Nat.le_succ i)).eq_or_lt with h | h
      · rw [Nat.succ_eq_add_one] at h
        rw [← h]; exact ih (by omega)
      · refine (gap_knot hC hX (e := (t i, t (i+1))) ?_).2
        rw [hB]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩)
  let I := (Finset.range (N+1)).filter fun i => t i ∈ Icc l r
  rcases I.eq_empty_or_nonempty with hI | hI
  · left
    refine Finset.filter_eq_empty_iff.mpr fun e he hle => ?_
    rw [hB] at he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hi
    have hi := Finset.mem_range.mp hi
    exact Finset.eq_empty_iff_forall_notMem.mp hI i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hle.1, hlt.le.trans hle.2⟩)
  · right
    let i₀ := I.min' hI
    let i₁ := I.max' hI
    have m₀ := Finset.mem_filter.mp (I.min'_mem hI)
    have m₁ := Finset.mem_filter.mp (I.max'_mem hI)
    have h01 : i₀ ≤ i₁ := I.min'_le _ (I.max'_mem hI)
    have hN : i₁ < N+1 := Finset.mem_range.mp m₁.1
    refine ⟨fun j => t (i₀+j), i₁-i₀, fun a b h => hm (by omega), fun j hj => ?_,
      fun j hj => hg _ (by omega), ?_⟩
    · exact ⟨m₀.2.1.trans (hm (by omega)), (hm (show i₀+j ≤ i₁ by omega)).trans m₁.2.2⟩
    ext e
    unfold inside seqBins
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨he, hl, hr⟩
      rw [hB] at he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hi
      have hi := Finset.mem_range.mp hi
      have h2 : i₀ ≤ i := I.min'_le _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hl, hlt.le.trans hr⟩)
      have h3 : i+1 ≤ i₁ := I.le_max' _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hl.trans hlt.le, hr⟩)
      refine ⟨i-i₀, ⟨by omega, ?_⟩, ?_⟩
      · rwa [show i₀+(i-i₀) = i by omega, show i₀+(i-i₀+1) = i+1 by omega]
      · rw [show i₀+(i-i₀) = i by omega, show i₀+(i-i₀+1) = i+1 by omega]
    · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
      refine ⟨?_, m₀.2.1.trans (hm (by omega)), (hm (show i₀+(j+1) ≤ i₁ by omega)).trans m₁.2.2⟩
      rw [hB]
      exact Finset.mem_image.mpr ⟨i₀+j, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hlt⟩, rfl⟩

/-! ### The data of the block argument -/

theorem histogram_nonneg (hC : FreePartition C) (x : ℝ) : 0 ≤ histogram X C x :=
  Finset.sum_nonneg fun e he => indicator_nonneg (fun _ _ =>
    div_nonneg (by rw [sampleMass_card]; positivity) (sub_pos.mpr (hC.proper e he).2.1).le) _

theorem step_of_mem {s : ℕ → ℝ} (hx : x ∈ Ico (s 0) (s M)) :
    ∃ j < M, s j ≤ x ∧ x < s (j+1) := by
  by_contra! h
  have : ∀ j ≤ M, s j ≤ x := by
    intro j
    induction j with
    | zero => exact fun _ => hx.1
    | succ j ih => exact fun hj => h j (by omega) (ih (by omega))
  exact (this M le_rfl).not_gt hx.2

/-- **Knot ranks of the completed partition form a `LocalFit`.** -/
theorem exists_localFit (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hn : 0 < n)
    (hT : 0 < T) (hnT : (n:ℝ) = T^3) (sp : Spot f lo hi l r) (hC : FreePartition C)
    (h0 : contacts X C = ∅) (hs : Monotone s) (hsI : ∀ j ≤ M, s j ∈ Icc l r)
    (hknot : ∀ j ≤ M, gap X C (s j) = 0) (hbin : inside C l r = seqBins s M) :
    ∃ (S : Finset ℤ) (y : ℤ → ℝ), LocalFit (scaled fun i => prim f (X i))
        (fitAt n (spotCurve f X C T l r)) S y (n*prim f (s 0)) (n*prim f (s M)) ∧
      (∀ k : ℕ, 1 ≤ k → sizeCount X (inside C l r) k = setGaps k S) ∧
      occupied X (inside C l r) + 1 = S.card := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hX (i) : 0 ≤ X i := (hr.mem i).1.le
  set z := scaled fun i => prim f (X i)
  set A := fitAt n (spotCurve f X C T l r)
  have h01 {x : ℝ} (hx : x ∈ Icc l r) : x ∈ Icc (0:ℝ) 1 :=
    ⟨sp.left.trans hx.1, hx.2.trans sp.right⟩
  -- the fitted count at time n F(x)
  have hA {x : ℝ} (hx : x ∈ Icc l r) : A (n*prim f x) = countLt X x - gap X C x := by
    rw [gap, mul_sub, mul_leftCDF, sub_sub_cancel]; exact spotCurve_fit sp hD hT hnT hx
  have hmem {j : ℕ} (hj : j < M) (h : s j < s (j+1)) : (s j, s (j+1)) ∈ C := by
    have : (s j, s (j+1)) ∈ inside C l r := by
      rw [hbin]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩)
    exact (Finset.mem_filter.mp this).1
  let c : ℕ → ℤ := fun j => countLt X (s j)
  have hcm : Monotone c := fun a b h => Int.ofNat_le.mpr (countLt_mono X (hs h))
  let S := (Finset.range (M+1)).image c
  let y : ℤ → ℝ := fun r => if h : ∃ i, c i = r then n*prim f (s (Nat.find h)) else 0
  have hy (r : ℤ) (hr : r ∈ S) :
      ∃ i ≤ M, c i = r ∧ y r = n*prim f (s i) ∧ ∀ j, c j = r → i ≤ j := by
    obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp hr
    have hex : ∃ i, c i = r := ⟨j, hjr⟩
    exact ⟨Nat.find hex,
      (Nat.find_min' hex hjr).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      Nat.find_spec hex, by simp only [y, dite_eq_left hex], fun j hj => Nat.find_min' hex hj⟩
  have htime {x x' : ℝ} (h : x ≤ x') : n*prim f x ≤ n*prim f x' :=
    mul_le_mul_of_nonneg_left (hD.mono h) hn'.le
  have hsub : Icc (s 0) (s M) ⊆ Icc l r :=
    Icc_subset_Icc (hsI 0 (Nat.zero_le _)).1 (hsI M le_rfl).2
  have honto {t : ℝ} (ht : t ∈ Icc (n*prim f (s 0)) (n*prim f (s M))) :
      ∃ x ∈ Icc (s 0) (s M), n*prim f x = t := time_onto hD.cont (hs (Nat.zero_le M)) ht
  refine ⟨S, y, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hv := (spotCurve_energy (X := X) sp hD hT hnT hC).continuousOn
    refine continuousOn_id.add (continuousOn_const.mul (hv.comp
      (continuousOn_id.div_const _) fun t ht => ?_))
    obtain ⟨x, hx, rfl⟩ := honto ht
    simp only [mul_div_cancel_left₀ _ hn'.ne']
    rw [← hD.image]; exact mem_image_of_mem _ (h01 (hsub hx))
  · intro t ht t' ht' htt
    obtain ⟨x, hx, rfl⟩ := honto ht
    obtain ⟨x', hx', rfl⟩ := honto ht'
    rw [show A (n*prim f x) = _ from spotCurve_fit sp hD hT hnT (hsub hx),
      show A (n*prim f x') = _ from spotCurve_fit sp hD hT hnT (hsub hx')]
    rcases le_total x x' with h | h
    · refine mul_le_mul_of_nonneg_left ?_ hn'.le
      have h3 := h01 (hsub hx)
      have h4 := h01 (hsub hx')
      rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left
        (restrict_interval (hC.histogram_integrable X) le_rfl h4.1 h4.2)
        (restrict_interval (hC.histogram_integrable X) le_rfl h3.1 h3.2)]
      exact intervalIntegral.integral_nonneg_of_forall h (histogram_nonneg hC)
    · rw [le_antisymm (le_of_not_gt fun hlt => ?_) h]
      exact (hD.prim_lt hlt (.inl (sp.fpos (hsub hx')))).not_ge
        (le_of_mul_le_mul_left htt hn')
  · intro r hr
    obtain ⟨i, hi, -, hyi, -⟩ := hy r hr
    rw [hyi]
    exact ⟨htime (hs (Nat.zero_le i)), htime (hs hi)⟩
  · intro r hr
    obtain ⟨i, hi, hc, hyi, -⟩ := hy r hr
    rw [hyi, hA (hsI i hi), hknot i hi, ← hc, sub_zero]; rfl
  · intro r hr
    obtain ⟨i, -, hc, hyi, -⟩ := hy r hr
    rw [hyi, countLt_scaled hD hpos hn, ← hc]
  · intro r hr
    obtain ⟨i, -, hc, hyi, -⟩ := hy r hr
    rw [hyi, countLe_scaled hD hpos hn, ← hc]
    exact Int.ofNat_le.mpr (Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ h => le_of_lt h))
  · intro t ht hno hcon
    obtain ⟨x, hx, rfl⟩ := honto ⟨ht.1, ht.2.le⟩
    have hxM : x < s M := lt_of_not_ge fun hle => ht.2.not_ge (htime hle)
    obtain ⟨j, hj, hj1, hj2⟩ := step_of_mem ⟨hx.1, hxM⟩
    have hb := hmem hj (hj1.trans_lt hj2)
    have hne (i) : X i ≠ x := fun h => hno i (by simp only [z, scaled, h])
    have heq : countLe X x = countLt X x := by
      unfold countLe countLt
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => lt_of_le_of_ne h (hne i), le_of_lt⟩
    rw [countLe_scaled hD hpos hn, heq, hA (hsub hx)] at hcon
    have hgap : gap X C x = 0 := by linarith
    have hrank : countLt X (s j) = countLt X x := by
      by_cases ho : 0 < sampleMass X (s j) (s (j+1))
      · rcases hj1.eq_or_lt with h | h
        · rw [h]
        · exact absurd (h0 ▸ (⟨_, hb, ho, ⟨h, hj2⟩, hgap⟩ : x ∈ contacts X C)) (notMem_empty x)
      · rw [sampleMass_pos_iff (hj1.trans hj2.le), not_lt] at ho
        exact le_antisymm (countLt_mono X hj1) ((countLt_mono X hj2.le).trans ho)
    have hrS : c j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    refine ⟨c j, hrS, ?_, ?_⟩
    · rw [hA (hsub hx), hgap, sub_zero, ← hrank]; rfl
    · obtain ⟨i, -, -, hyi, hmin⟩ := hy _ hrS
      rw [hyi]; exact htime ((hs (hmin j rfl)).trans hj1)
  · intro k hk
    have hk' : (0:ℝ) ≠ k := by
      have : (0:ℝ) < k := by exact_mod_cast hk
      exact this.ne
    rw [ranks_gaps hcm (by exact_mod_cast (show k ≠ 0 by omega)), sizeCount, Finset.card_filter,
      hbin, seqBins_sum hs (fun e => if (n:ℝ)*sampleMass X e.1 e.2 = k then 1 else 0)
      (fun x => by simp [mul_sampleMass X le_rfl, hk'])]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [mul_sampleMass X (hs (Nat.le_succ i))]
    simp only [c]
    exact_mod_cast Iff.rfl
  · rw [ranks_card hcm, occupied, Finset.card_filter, hbin,
      seqBins_sum hs (fun e => if 0 < sampleMass X e.1 e.2 then 1 else 0)
      (fun x => by simp [sampleMass_pos_iff])]
    congr 1
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [sampleMass_pos_iff (hs (Nat.le_succ i))]
    exact Int.ofNat_lt.symm

/-- **Bin contents inside [l,r], for one sample.** E bounds the loss on [l,r] in units of 1/n
divided by the minimum lo of f, and U the near time of all curves with energy E. -/
theorem inside_deviation (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hn : 0 < n)
    (hT : 0 < T) (hnT : (n:ℝ) = T^3) (sp : Spot f lo hi l r) (hC : FreePartition C)
    (h0 : contacts X C = ∅) (hk : 1 ≤ k) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hq : 2 ≤ q)
    (hgood : times f X ∉ BadSample n q k η) (hE : (n:ℝ)*histLoss f X C/lo ≤ E)
    (hU : ∀ v, HasEnergyOn v 0 1 E → ∀ ρ, 1 ≤ ρ →
      (n:ℝ)*volume.real (nearTimes (times f X) v 0 1 ρ) ≤ U*ρ) :
    |(sizeCount X (inside C l r) k : ℝ) - borelMass k * occupied X (inside C l r)| ≤
      η*occupied X (inside C l r) + 18*(q:ℝ)^8 + 5*(q:ℝ)^32*E + 55*U/(q:ℝ)^2 := by
  have hv := (spotCurve_energy (X := X) sp hD hT hnT hC).mono le_rfl le_rfl hE
  have hE0 := hv.nonneg
  have hU0 : 0 ≤ U := by
    have := hU _ hv 1 le_rfl
    have h1 : 0 ≤ (n:ℝ)*volume.real (nearTimes (times f X) (spotCurve f X C T l r) 0 1 1) := by
      positivity
    linarith
  rcases inside_seq hC (fun i => (hr.mem i).1.le) l r with h | ⟨s, M, hs, hsI, hknot, hbin⟩
  · rw [h]
    simp only [sizeCount, occupied, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      mul_zero, sub_self, abs_zero, zero_add]
    positivity
  obtain ⟨S, y, hS, hsize, hocc⟩ := exists_localFit hD hr hpos hn hT hnT sp hC h0 hs hsI hknot hbin
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF {x : ℝ} (hx : x ∈ Icc l r) : prim f x ∈ Icc (0:ℝ) 1 := by
    rw [← hD.image]; exact mem_image_of_mem _ ⟨sp.left.trans hx.1, hx.2.trans sp.right⟩
  have hd := hS.size_deviation (mul_nonneg hn'.le (hF (hsI 0 (Nat.zero_le _))).1)
    (mul_le_of_le_one_right hn'.le (hF (hsI M le_rfl)).2) hn (fun i => (hr.tmem i).1) hk hη hη1 hq
    hgood hv (hU _ hv)
  have hocc' : (S.card:ℝ) = occupied X (inside C l r) + 1 := by exact_mod_cast hocc.symm
  rw [hsize k hk]
  rw [hocc'] at hd
  have hq8 : 1 ≤ (q:ℝ)^8 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hq2 : (2:ℝ)^8 ≤ (q:ℝ)^8 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) 8
  have hp0 := borelMass_nonneg k
  have hp1 : borelMass k ≤ 1 :=
    (Finset.single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j)
      (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (borel_partial_le k)
  have hd' := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith [hd'.1, hd'.2]

end OracleCount.SharpCount
