import Greedy.BlockAny
import GeneralPilot.Interpolate

/-!
# Sums over equal blocks

Facts about the M blocks [i/M, (i+1)/M]: the chord slopes converge to the derivative in L²
(`chords_tendsto`), few blocks carry little of ∫g² (`light`), and the sets of mesh blocks in different
blocks are disjoint (`mesh_sum`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

/-- The left end of block i. -/
def lo (M i : ℕ) : ℝ := (i:ℝ)/M

theorem lo_lt {M : ℕ} (hM : 0 < M) (i : ℕ) : lo M i < lo M (i+1) := by
  have : (0:ℝ) < M := by exact_mod_cast hM
  unfold lo; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) this

theorem lo_width {M : ℕ} (hM : 0 < M) (i : ℕ) : lo M (i+1) - lo M i = 1/M := by
  have : (0:ℝ) < M := by exact_mod_cast hM
  unfold lo; push_cast; field_simp; ring

theorem lo_nonneg (M i : ℕ) : 0 ≤ lo M i := by unfold lo; positivity

theorem lo_le_one {M i : ℕ} (h : i < M) : lo M (i+1) ≤ 1 := by
  have : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le i).trans_lt h
  unfold lo; rw [div_le_one this]; exact_mod_cast h

theorem lo_end {M : ℕ} (hM : 0 < M) : lo M M = 1 := div_self (by exact_mod_cast hM.ne')

theorem lo_zero (M : ℕ) : lo M 0 = 0 := by simp [lo]

theorem sum_blocks {φ : ℝ → ℝ} (h : ∀ a b, IntervalIntegrable φ volume a b) {M : ℕ} (hM : 0 < M) :
    ∑ i ∈ Finset.range M, ∫ x in lo M i..lo M (i+1), φ x = ∫ x in (0:ℝ)..1, φ x := by
  rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => h _ _, lo_end hM, lo_zero]

/-- The squared chord slopes are bounded by the energy. -/
theorem chord_sq {f g : ℝ → ℝ} (hD : Dens f g) {M : ℕ} (hM : 0 < M) :
    ∑ i ∈ Finset.range M, (chord f (lo M i) (lo M (i+1)))^2 ≤ M*∫ x in (0:ℝ)..1, g x^2 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [← sum_blocks (fun a b => hD.sq a b) hM, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := integral_cauchy (lo_lt hM i) (hD.int _ _) (hD.sq _ _)
  rw [← hD.ftc, lo_width hM] at h
  unfold chord
  rw [lo_width hM, div_pow, div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  field_simp

/-- **The chord slopes converge to the derivative.** -/
theorem chords_tendsto {f : ℝ → ℝ} (h : H1Density f) : Tendsto (fun M : ℕ => ∑ i ∈ Finset.range M,
    ∫ x in lo M i..lo M (i+1), ((Ioc (0:ℝ) 1).indicator (deriv f) x - chord (ext f) (lo M i) (lo M (i+1)))^2)
    atTop (𝓝 0) := by
  refine (GeneralPilot.slope_tendsto h.ac h.sq).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hs : ∀ i < M, ∀ᵐ x ∂volume, x ∈ Ι (lo M i) (lo M (i+1)) →
      (deriv (GeneralPilot.nodal M f) x - deriv f x)^2 =
      ((Ioc (0:ℝ) 1).indicator (deriv f) x - chord (ext f) (lo M i) (lo M (i+1)))^2 := by
    intro i hi
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ lo M (i+1) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx hx1
    rw [uIoc_of_le (lo_lt hM i).le] at hx1
    have hd := (GeneralPilot.hatSum_hasDerivAt hi (fun i => f (i/M)) (x := x) ⟨hx1.1, by
      have := lt_of_le_of_ne hx1.2 hx; unfold lo at this; push_cast at this; exact this⟩).deriv
    have h01 : x ∈ Ioc (0:ℝ) 1 := ⟨(lo_nonneg M i).trans_lt hx1.1, hx1.2.trans (lo_le_one hi)⟩
    rw [indicator_of_mem h01, sub_sq_comm]
    congr 2
    unfold GeneralPilot.nodal
    rw [hd, chord, lo_width hM, ext_eq ⟨lo_nonneg _ _, lo_le_one hi⟩,
      ext_eq ⟨lo_nonneg _ _, (lo_lt hM i).le.trans (lo_le_one hi)⟩]
    unfold lo; field_simp
  have hint : ∀ k < M, IntervalIntegrable (fun x => (deriv (GeneralPilot.nodal M f) x - deriv f x)^2) volume
      (lo M k) (lo M (k+1)) := by
    intro k hk
    have hD := h.dens
    refine IntervalIntegrable.congr_ae (f := fun x => ((Ioc (0:ℝ) 1).indicator (deriv f) x -
      chord (ext f) (lo M k) (lo M (k+1)))^2) ?_ ?_
    · have h1 : IntervalIntegrable (fun x => (Ioc (0:ℝ) 1).indicator (deriv f) x^2 -
          2*chord (ext f) (lo M k) (lo M (k+1))*(Ioc (0:ℝ) 1).indicator (deriv f) x +
          chord (ext f) (lo M k) (lo M (k+1))^2) volume (lo M k) (lo M (k+1)) :=
        ((hD.sq _ _).sub ((hD.int _ _).const_mul _)).add intervalIntegrable_const
      exact h1.congr fun x _ => by ring
    · exact (ae_restrict_iff' measurableSet_uIoc).mpr ((hs k hk).mono fun x hx hm => (hx hm).symm)
  have he := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [lo_end hM, lo_zero] at he
  rw [← he]
  exact Finset.sum_congr rfl fun i hi => intervalIntegral.integral_congr_ae (hs i (Finset.mem_range.mp hi))

/-- **Few blocks carry little energy.** -/
theorem light {f g : ℝ → ℝ} (hD : Dens f g) {ρ : ℝ} (hρ : 0 < ρ) : ∃ l > 0, ∀ M : ℕ, 0 < M → ∀ p : ℕ → ℝ,
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) → ∑ i ∈ Finset.range M, p i ≤ l*M →
    ∑ i ∈ Finset.range M, (∫ x in lo M i..lo M (i+1), g x^2)*p i ≤ ρ := by
  have hm : ∀ H : ℝ, ∀ a b, IntervalIntegrable (fun x => max (g x^2-H) 0) volume a b := fun H a b => by
    have h1 := (hD.sq a b).sub (intervalIntegrable_const (c := H) (μ := volume))
    exact ⟨h1.1.pos_part, h1.2.pos_part⟩
  have hl : Tendsto (fun H : ℕ => ∫ x in (0:ℝ)..1, max (g x^2-H) 0) atTop (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
      (F := fun (H : ℕ) x => max (g x^2-H) 0) (f := fun _ => 0) (l := atTop) (fun x => g x^2)
      (Eventually.of_forall fun H => (hm H 0 1).def'.aestronglyMeasurable)
      (Eventually.of_forall fun H => Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) H]) (sq_nonneg _)) (hD.sq 0 1)
      (Eventually.of_forall fun x _ => by
        obtain ⟨H0, hH⟩ := exists_nat_ge (g x^2)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop H0] with H h1
        have : (H0:ℝ) ≤ H := by exact_mod_cast h1
        rw [max_eq_right (by linarith)])
    simpa using this
  obtain ⟨H, hH⟩ := (hl.eventually_le_const (half_pos hρ)).exists
  refine ⟨ρ/(2*(H+1)), by positivity, fun M hM p hp hs => ?_⟩
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : ∀ i, (∫ x in lo M i..lo M (i+1), g x^2)*p i ≤ H/M*p i + ∫ x in lo M i..lo M (i+1), max (g x^2-H) 0 := by
    intro i
    have h2 : (∫ x in lo M i..lo M (i+1), g x^2) ≤ ∫ x in lo M i..lo M (i+1), ((H:ℝ) + max (g x^2-H) 0) :=
      intervalIntegral.integral_mono_on (lo_lt hM i).le (hD.sq _ _) (intervalIntegrable_const.add (hm H _ _))
        fun x _ => by linarith [le_max_left (g x^2-(H:ℝ)) 0]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hm H _ _), intervalIntegral.integral_const, lo_width hM,
      smul_eq_mul] at h2
    have h3 : 0 ≤ ∫ x in lo M i..lo M (i+1), max (g x^2-H) 0 :=
      intervalIntegral.integral_nonneg (lo_lt hM i).le fun x _ => le_max_right _ _
    calc _ ≤ (1/M*H + ∫ x in lo M i..lo M (i+1), max (g x^2-H) 0)*p i := mul_le_mul_of_nonneg_right h2 (hp i).1
      _ = H/M*p i + (∫ x in lo M i..lo M (i+1), max (g x^2-H) 0)*p i := by ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_right h3 (hp i).2) _
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_blocks (hm H) hM]
  have h4 : H/M*∑ i ∈ Finset.range M, p i ≤ ρ/2 := by
    calc _ ≤ H/M*(ρ/(2*(H+1))*M) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ρ/2*(H/(H+1)) := by field_simp
      _ ≤ ρ/2*1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  linarith

/-- The mesh blocks of different blocks are different. -/
theorem mesh_sum {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {Js : ℕ → Finset ℕ} (h : ∀ i < M, ∀ J ∈ Js i, J < N ∧
    lo M i ≤ (J:ℝ)/N ∧ ((J:ℝ)+1)/N ≤ lo M (i+1)) {c : ℕ → ℝ} (hc : ∀ J < N, 0 ≤ c J) :
    ∑ i ∈ Finset.range M, ∑ J ∈ Js i, c J ≤ ∑ J ∈ Finset.range N, c J := by
  classical
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have key : ∀ i < M, ∀ j < M, i < j → Disjoint (Js i) (Js j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun J h1 h2 => ?_
    have h3 := (h i hi J h1).2.2
    have h4 := (h j hj J h2).2.1
    have h5 : lo M (i+1) ≤ lo M j := by
      unfold lo; exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hM'.le
    have h6 : (J:ℝ)/N < ((J:ℝ)+1)/N := div_lt_div_of_pos_right (by linarith) hN'
    linarith
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun J hJ _ => hc J (Finset.mem_range.mp hJ)
    obtain ⟨i, hi, hJ⟩ := Finset.mem_biUnion.mp hJ
    exact Finset.mem_range.mpr (h i (Finset.mem_range.mp hi) J hJ).1
  · intro i hi j hj hne
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact key i hi' j hj' h1
    · exact (key j hj' i hi' h1).symm

end GreedyBlock
