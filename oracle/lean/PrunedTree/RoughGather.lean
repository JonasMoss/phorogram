import PrunedTree.RoughCell

/-! # Condition (A) gives a finite roughness of order 2/3

Condition (A) says that the sums of b(g)^(2/3) are small if the intervals are short together. Then they are bounded for
all families of disjoint intervals, if g² has a finite integral. So (A) needs no second condition in
`Survey.rough_rate`. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open RoughRisk (Family rough len NoGather)

variable {g : ℝ → ℝ}

theorem bias_le_square (h1 : IntegrableOn g (Set.Ioc 0 1)) (h2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1))
    {l r : ℝ} (h0 : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) : SharpRisk.bias g l r ≤ ∫ x in (0:ℝ)..1, g x ^ 2 := by
  have hz {u : ℝ → ℝ} (hu : IntegrableOn u (Set.Ioc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable u volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hu.mono_set (Set.Ioc_subset_Ioc ha hb))
  have e := SharpRisk.int_sq_split hlr (hz h1 h0 hlr.le hr) (hz h2 h0 hlr.le hr)
  have e2 : SharpRisk.bias g l r = ∫ x in l..r, (g x - (∫ x in l..r, g x)/(r-l))^2 := by
    rw [← intervalIntegral.integral_interval_sub_left (hz h1 le_rfl (h0.trans hlr.le) hr)
      (hz h1 le_rfl h0 (hlr.le.trans hr))]
    rfl
  have h3 : ∫ x in l..r, g x ^ 2 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_mono_interval h0 hlr.le hr (ae_of_all _ fun _ => sq_nonneg _) (hz h2 le_rfl zero_le_one le_rfl)
  have : 0 ≤ (∫ x in l..r, g x)^2/(r-l) := div_nonneg (sq_nonneg _) (sub_pos.mpr hlr).le
  rw [e2]; linarith

theorem family_subset {S R : Finset (ℝ × ℝ)} (hS : Family S) (h : R ⊆ S) : Family R :=
  ⟨fun I hI => hS.sub I (h hI), hS.disj.subset (by exact_mod_cast h)⟩

/-- Disjoint intervals in [a,b] have together at most its length. -/
theorem len_le {S : Finset (ℝ × ℝ)} (hS : Family S) {a b : ℝ} (hab : a ≤ b) (h : ∀ I ∈ S, a ≤ I.1 ∧ I.2 ≤ b) :
    len S ≤ b - a := by
  have h1 := hS.sum_mono (w := fun x => max a (min x b)) fun x _ y _ hxy => by simp only; gcongr
  have e : len S = ∑ I ∈ S, (max a (min I.2 b) - max a (min I.1 b)) := sum_congr rfl fun I hI => by
    obtain ⟨h2, h3⟩ := h I hI
    have h4 := (hS.sub I hI).2.1
    rw [min_eq_left h3, min_eq_left (h4.le.trans h3), max_eq_right h2, max_eq_right (h2.trans h4.le)]
  rw [e]
  refine h1.trans (sub_le_sub (max_le hab (min_le_right _ _)) (le_max_left _ _))

/-- **Condition (A) bounds all sums.** -/
theorem bounded_of_noGather (h1 : IntegrableOn g (Set.Ioc 0 1)) (h2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1))
    (h : NoGather g) : ∃ V, ∀ S, Family S → rough g S ≤ V := by
  classical
  obtain ⟨η, hη, hA⟩ := h 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2/η)
  have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
  set G := ∫ x in (0:ℝ)..1, g x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  refine ⟨N * G^(1/3:ℝ) + N, fun S hS => ?_⟩
  rw [rough, ← sum_filter_add_sum_filter_not S (fun I => 1/(N:ℝ) < I.2 - I.1)]
  refine add_le_add ?_ ?_
  · set R := {I ∈ S | 1/(N:ℝ) < I.2 - I.1}
    have hR : Family R := family_subset hS (filter_subset _ _)
    have h3 := len_le hR zero_le_one fun I hI => ⟨(hR.sub I hI).1, (hR.sub I hI).2.2⟩
    have h4 : (#R:ℝ) * (1/N) ≤ 1 := by
      calc _ = ∑ I ∈ R, 1/(N:ℝ) := by simp
        _ ≤ len R := sum_le_sum fun I hI => (mem_filter.mp hI).2.le
        _ ≤ _ := by linarith
    have h5 : (#R:ℝ) ≤ N := by rwa [mul_one_div, div_le_one hN0] at h4
    calc _ ≤ ∑ I ∈ R, G^(1/3:ℝ) := sum_le_sum fun I hI => by
          obtain ⟨a, b, c⟩ := hR.sub I hI
          exact Real.rpow_le_rpow (SharpRisk.bias_nonneg b.le) (bias_le_square h1 h2 a b c) (by norm_num)
      _ = #R * G^(1/3:ℝ) := by simp
      _ ≤ _ := by gcongr
  · set R := {I ∈ S | ¬ 1/(N:ℝ) < I.2 - I.1}
    have hR : Family R := family_subset hS (filter_subset _ _)
    have hm : ∀ I ∈ R, ⌊I.1 * N⌋₊ ∈ range N := fun I hI => by
      obtain ⟨a, b, c⟩ := hR.sub I hI
      rw [mem_range, Nat.floor_lt (by positivity)]
      nlinarith
    rw [← sum_fiberwise_of_maps_to hm]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun m _ => ?_).trans (by simp)
    have hF : Family {I ∈ R | ⌊I.1 * N⌋₊ = m} := family_subset hR (filter_subset _ _)
    refine hA _ hF ((len_le hF (a := m/N) (b := (m+2)/N) (by gcongr; linarith) fun I hI => ?_).trans ?_)
    · obtain ⟨hI1, hI2⟩ := mem_filter.mp hI
      obtain ⟨a, b, c⟩ := hR.sub I hI1
      have h3 := (Nat.floor_eq_iff (by positivity)).mp hI2
      have h4 := not_lt.mp (mem_filter.mp hI1).2
      refine ⟨(div_le_iff₀ hN0).mpr h3.1, (le_div_iff₀ hN0).mpr ?_⟩
      have h5 : (I.2 - I.1) * N ≤ 1 := (le_div_iff₀ hN0).mp h4
      nlinarith [h3.2]
    · have : ((m:ℝ)+2)/N - m/N = 2/N := by ring
      rw [this, div_le_iff₀ hN0]
      rw [div_lt_iff₀ hη] at hN; linarith

end OracleCount.PrunedTree.Good
