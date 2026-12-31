import MiddleCut.Uniform
import Information.Achieve

/-! # The sum over the blocks -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MiddleCut
open OracleCount GrownTree OracleCount.Information

variable {f : ℝ → ℝ} {k : ℕ → ℕ} {b : ℕ → ℕ → ℝ}

/-- A pruning is a partition of the outer bin. -/
theorem Pruned.partition {a c : ℕ → ℝ} {K : ℕ} (hb : ∀ i < K, a i < c i ∧ c i < a (i+1)) (h0 : a 0 = 0) (h1 : a K = 1)
    {P : Bins} (hP : Pruned a c 0 K P) : FreePartition P := by
  have key {i j : ℕ} {B : Bins} (h : Pruned a c i j B) (hj : j ≤ K) :
      (∀ e ∈ B, ∀ g ∈ B, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1) ∧ ∀ t ∈ Ico (a i) (a j), ∃ e ∈ B, t ∈ Ico e.1 e.2 := by
    induction h with
    | keep i =>
      refine ⟨fun e he g hg => ?_, fun t ht => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he hg
        rcases he with rfl | rfl <;> rcases hg with rfl | rfl <;> simp
      · rcases lt_or_ge t (c i) with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, ht.1, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h, ht.2⟩
    | merge h =>
      refine ⟨fun e he g hg => ?_, fun t ht => ⟨_, Finset.mem_singleton_self _, ht⟩⟩
      rw [Finset.mem_singleton] at he hg
      exact Or.inl (he.trans hg.symm)
    | @join i m j B C l r hl hr =>
      have ml := r.lt
      obtain ⟨s1, c1⟩ := hl (by omega)
      obtain ⟨s2, c2⟩ := hr hj
      have cross : ∀ e ∈ B, ∀ g ∈ C, e.2 ≤ g.1 := fun e he g hg =>
        (l.inside hb (by omega) e he).2.2.trans (r.inside hb hj g hg).1
      refine ⟨fun e he g hg => ?_, fun t ht => ?_⟩
      · rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hg with hg | hg
        · exact s1 e he g hg
        · exact Or.inr (Or.inl (cross e he g hg))
        · exact Or.inr (Or.inr (cross g hg e he))
        · exact s2 e he g hg
      · rcases lt_or_ge t (a m) with h | h
        · obtain ⟨e, he, h'⟩ := c1 t ⟨ht.1, h⟩; exact ⟨e, Finset.mem_union_left _ he, h'⟩
        · obtain ⟨e, he, h'⟩ := c2 t ⟨h, ht.2⟩; exact ⟨e, Finset.mem_union_right _ he, h'⟩
  obtain ⟨s, cv⟩ := key hP le_rfl
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, s, fun t ht => cv t (by rwa [h0, h1])⟩
  have := hP.inside hb le_rfl e he
  rwa [h0, h1] at this

/-- The integrand of the constant J. -/
def dens (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x*|slope f x|)^(2/3:ℝ)

theorem dens_cont (hf : SmoothDensity f) : ContinuousOn (dens f) (Icc 0 1) :=
  (hf.smooth.continuousOn.mul (hf.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs).rpow_const
    fun _ _ => Or.inr (by norm_num)

theorem J_eq (f : ℝ → ℝ) : J f = ∫ x in (0:ℝ)..1, dens f x := by
  unfold J
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx h
  rw [uIoc_of_le zero_le_one] at h
  unfold dens slope
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds h.1 (h.2.lt_of_ne hx))]

theorem J_pos (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, slope f x ≠ 0) : 0 < J f := by
  rw [J_eq]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((dens_cont hf).intervalIntegrable_of_Icc zero_le_one) (fun x hx => ?_) zero_lt_one
  have hx' := Ioo_subset_Icc_self hx
  exact Real.rpow_pos_of_pos (mul_pos (hf.pos x hx') (abs_pos.mpr (hs x hx'))) _

/-- The sum over the starts of the blocks is close to the integral. -/
theorem Blocks.riemann (H : Blocks f k b) (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, slope f x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, J f - ε ≤ ∑ i ∈ Finset.range (k n), (b n (i+1) - b n i)*dens f (b n i) := by
  have hc := dens_cont hf
  obtain ⟨Δ, hΔ, hu⟩ := Metric.uniformContinuousOn_iff_le.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  filter_upwards [H.short hf hs hΔ] with n hn
  have ii (i : ℕ) (hi : i < k n) : IntervalIntegrable (dens f) volume (b n i) (b n (i+1)) :=
    (hc.mono (Icc_subset_Icc (H.mem n hi.le).1 (H.mem n hi).2)).intervalIntegrable_of_Icc (H.lt n i hi).le
  have e := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := dens f) (a := b n) (n := k n) ii
  rw [H.zero, H.one] at e
  have one : ∑ i ∈ Finset.range (k n), (b n (i+1) - b n i) = 1 := by rw [Finset.sum_range_sub, H.zero, H.one, sub_zero]
  rw [J_eq, ← e, sub_le_iff_le_add]
  calc ∑ i ∈ Finset.range (k n), ∫ x in b n i..b n (i+1), dens f x
      ≤ ∑ i ∈ Finset.range (k n), ((b n (i+1) - b n i)*dens f (b n i) + (b n (i+1) - b n i)*ε) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        have lt := (H.lt n i hi).le
        have := intervalIntegral.integral_mono_on lt (ii i hi) (intervalIntegrable_const (c := dens f (b n i) + ε)) fun x hx => by
          have d := hu x ⟨(H.mem n hi.le).1.trans hx.1, hx.2.trans (H.mem n hi).2⟩ (b n i) (H.mem n hi.le) (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hn i hi, hx.2])
          rw [Real.dist_eq] at d
          linarith [(abs_le.mp d).2]
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_add] at this
        exact this
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, one, one_mul]

/-- The height of a block in terms of its share of J. -/
theorem heavy {n : ℕ} {s₀ η l r L : ℝ} (h : Short (ext f) n s₀ η l r (f l) (slope f l)) (hη : 0 < η) (h1 : η ≤ 1/10)
    (hn : 0 < n) (hL : 0 < L) (h48 : L^3 = 48) (hs : slope f l ≠ 0) :
    (1-η)^2/(L*widthScale n^2)*((r-l)*dens f l) ≤ height (ext f) l r/n := by
  obtain ⟨hlr, hv, _, _, hw, hm⟩ := h
  have w := sub_pos.mpr hlr
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : 0 < widthScale n := by unfold widthScale; positivity
  have cube := scale_cube n
  set m := widthScale n
  set ρ := r-l
  have t0 : 0 < f l*|slope f l| := mul_pos hv (abs_pos.mpr hs)
  have t1 : 0 < dens f l := Real.rpow_pos_of_pos t0 _
  have t3 : dens f l^3 = f l^2*slope f l^2 := by
    unfold dens
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    norm_num
    rw [mul_pow, sq_abs]
  have a1 : m*(ρ*dens f l) ≤ (1+η)*(L*f l) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    have e : (m*(ρ*dens f l))^3 = f l^2*(n*slope f l^2*ρ^3) := by rw [mul_pow, mul_pow, t3, cube]; ring
    have e2 : ((1+η)*(L*f l))^3 = 48*(1+η)^3*(f l^2*f l) := by rw [mul_pow, mul_pow, h48]; ring
    rw [e, e2]
    have h2 : n*slope f l^2*ρ^3 ≤ 48*f l*(1+η) := by linarith [(abs_le.mp hw).2]
    have h3 : f l^2*(n*slope f l^2*ρ^3) ≤ f l^2*(48*f l*(1+η)) := by gcongr
    have h4 : (1+η) ≤ (1+η)^3 := by nlinarith [mul_pos hη hη, mul_pos (mul_pos hη hη) hη]
    have h5 : 48*(f l^2*f l)*(1+η) ≤ 48*(f l^2*f l)*(1+η)^3 := by gcongr
    linarith
  have a2 : (1-η)*f l ≤ height (ext f) l r := by
    unfold height; rw [le_div_iff₀ w]
    change (1-η)*f l*ρ ≤ _
    linarith [(abs_le.mp hm).1]
  calc (1-η)^2/(L*m^2)*(ρ*dens f l) = (1-η)^2/(L*m^3)*(m*(ρ*dens f l)) := by field_simp
    _ ≤ (1-η)^2/(L*m^3)*((1+η)*(L*f l)) := by gcongr
    _ = (1-η)*((1-η)*(1+η))*f l/m^3 := by field_simp
    _ ≤ (1-η)*1*f l/m^3 := by have : 0 ≤ 1-η := by linarith
                              gcongr; nlinarith
    _ = (1-η)*f l/n := by rw [cube, mul_one]
    _ ≤ _ := by gcongr

end MiddleCut
