import ShortBins.Trial
import ShortBins.Pairs
import ShortBins.Counts
import Mathlib.Tactic

/-! # Partitions with many close pairs in narrow bins

`good_trial`: for j up to a small multiple of n² w and every a < j there is a partition with j + a
bins. Its squared bias is about the best for j bins, and a of its bins hold close pairs, except for
a few. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot

variable {n : ℕ} {f g : ℝ → ℝ} {F w : ℝ}

/-- 1 if the window has no pair in one cell. -/
def miss (α w : ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ := if count α w m X = 0 then 1 else 0

theorem miss_mem (α w : ℝ) (m : ℕ) (X : Fin n → ℝ) : 0 ≤ miss α w m X ∧ miss α w m X ≤ 1 := by
  unfold miss; split_ifs <;> norm_num

theorem miss_meas (α w : ℝ) (m : ℕ) : Measurable (miss (n := n) α w m) :=
  Measurable.ite (measurableSet_eq_fun count_meas measurable_const) measurable_const measurable_const

theorem miss_int (hD : Dens f g) (α w : ℝ) (m : ℕ) : Integrable (miss (n := n) α w m) (sampleLaw f n) ∧
    ∫ X, miss α w m X ∂sampleLaw f n = (sampleLaw f n).real {X | count α w m X = 0} := by
  have := hD.prob
  refine ⟨Integrable.of_bound (miss_meas α w m).aestronglyMeasurable 1 (ae_of_all _ fun X => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (miss_mem ..).1]; exact (miss_mem ..).2
  · rw [← integral_indicator_one (measurableSet_eq_fun count_meas measurable_const)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    by_cases h : count α w m X = 0 <;> simp [miss, indicator, h]

/-- A narrow bin with a close pair. -/
theorem pair_noise (hD : Dens f g) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hn : 0 < n) (hw : 0 < w)
    {X : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) (h1 : X i ≤ X j) (h2 : X j < X i + w) (h0 : 0 ≤ X i)
    (h3 : X i + w ≤ 1) : 4/(n^2*w) - 4*F/n ≤ noise f X (X i, X i + w) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp := avg_mem hD.cont (show X i < X i + w by linarith) hD.nonneg
    (F := F) fun x hx => hF x ⟨h0.trans hx.1, hx.2.trans h3⟩
  rw [add_sub_cancel_left, div_le_iff₀ hw, le_div_iff₀ hw, zero_mul] at hp
  have hm : 2/(n:ℝ) ≤ sampleMass X (X i) (X i + w) := by
    rw [mass_pts]
    gcongr
    have : 1 < (ClosePair.inside X (X i) (X i + w)).card := Finset.one_lt_card.mpr
      ⟨i, by simp [ClosePair.inside, hw], j, by simp [ClosePair.inside, h1, h2], hij⟩
    exact_mod_cast this
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF 0 (by simp))
  simp only [noise, massErr]
  rw [add_sub_cancel_left, le_div_iff₀ hw]
  set M := sampleMass X (X i) (X i + w)
  set p := prim f (X i + w) - prim f (X i)
  have e : (4/((n:ℝ)^2*w) - 4*F/n)*w = (2/n)^2 - 2*(2/n)*(F*w) := by field_simp; ring
  rw [e]
  have h4 : 0 ≤ 2/(n:ℝ) := by positivity
  rcases le_total p (2/(n:ℝ)) with h | h
  · have h5 := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right hm p) 2
    nlinarith [mul_le_mul_of_nonneg_left hp.2 h4, sq_nonneg p]
  · nlinarith [mul_le_mul_of_nonneg_left (h.trans hp.2) h4, sq_nonneg (M-p), sq_nonneg (2/(n:ℝ))]

theorem good_trial (h : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) {c₀ : ℝ} (hc : 0 < c₀)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, c₀ ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∃ δ > 0, ∀ (n : ℕ) (w : ℝ), 2 ≤ n → 0 < w → n*w ≤ 1 → F*(n*w) ≤ 1 → ∀ j : ℕ, j₀ ≤ j →
      (j:ℝ) ≤ δ*(n^2*w) → ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧ Integrable Z (sampleLaw f n) ∧
        ∫ X, Z X ∂sampleLaw f n ≤ ε*j ∧ ∀ X, ∀ a < j, ∃ l, Chain w 0 1 l ∧ l.length = j + a ∧
          total (bias (ext f)) l ≤ ((FewKnots.slopeI f)^3/12 + ε)/j^2 ∧
          (4/(n^2*w) - 4*F/n)*(a - Z X) ≤ total (noise (ext f) X) l := by
  have hD := h.dens
  set G := (Ioc (0:ℝ) 1).indicator (deriv f) with hG
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx => by rw [ext_eq hx]; exact hF x hx
  have hf' : ∀ x ∈ Icc (0:ℝ) 1, c₀ ≤ ext f x := fun x hx => by rw [ext_eq hx]; exact hf x hx
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF' 0 (by simp))
  have hF1 : 0 < F := hc.trans_le ((hf 0 (by simp)).trans (hF 0 (by simp)))
  obtain ⟨m, M, hm, hM, hmesh⟩ := good_mesh h (half_pos hε)
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp hmesh
  set S := ∫ x in (0:ℝ)..1, G x^2
  have hS : 0 ≤ S := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  -- the length of a window, as a share of m/j
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 8*η*m*M*S ≤ ε/2 := by
    refine ⟨min (1/4) (ε/(16*m*M*(S+1))), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_right (1/4) (ε/(16*m*M*(S+1)))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ min (1/4) (ε/(16*m*M*(S+1)))*m*M := by positivity
    nlinarith
  set P := 32*F^2*(1+2*F)/c₀^4 with hP
  have hP0 : 0 < P := by positivity
  refine ⟨max j₁ 1, by omega, min (η*m) (ε*η*m/(2*P)), by positivity, fun n w hn hw hnw hFn j hj hjδ => ?_⟩
  have := h.prob
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hu : 0 < (n:ℝ)^2*w := by positivity
  obtain ⟨p, hp, hpb⟩ := hj₁ j (by omega)
  -- cells of width w in a window
  have hjw : (j:ℝ)*w ≤ η*m := by
    have h1 := hjδ.trans (mul_le_mul_of_nonneg_right (min_le_left (η*m) (ε*η*m/(2*P))) hu.le)
    have h2 : (n:ℝ)^2*w*w ≤ 1 := by nlinarith [mul_pos hn0 hw]
    calc (j:ℝ)*w ≤ η*m*(n^2*w)*w := by gcongr
      _ = η*m*(n^2*w*w) := by ring
      _ ≤ η*m := mul_le_of_le_one_right (by positivity) h2
  let q := ⌊η*m/(j*w)⌋₊
  have hq1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have hq2 := Nat.floor_le (show 0 ≤ η*m/(j*w) by positivity)
  have hq3 := Nat.lt_floor_add_one (η*m/(j*w))
  change (q:ℝ) ≤ _ at hq2
  change _ < (q:ℝ)+1 at hq3
  have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have e1 : η*m/(j*w)*w = η*(m/j) := by field_simp
  have hv1 : q*w ≤ η*(m/j) := by rw [← e1]; gcongr
  have hv2 : η*(m/j) ≤ 2*(q*w) := by rw [← e1]; nlinarith
  have hwv : w ≤ η*(m/j) := by nlinarith
  have hmj : 0 < m/(j:ℝ) := by positivity
  have hpmem (i : ℕ) (hi : i ≤ j) : 0 ≤ p i ∧ p i ≤ 1 := by
    have mono : ∀ d i, i + d ≤ j → p i ≤ p (i+d) := by
      intro d
      induction d with
      | zero => intro i _; exact le_rfl
      | succ d ih => intro i hi; have := ih i (by omega); have := hp.low (i+d) (by omega); rw [← add_assoc]; linarith
    have h1 := mono i 0 (by omega)
    have h2 := mono (j-i) i (by omega)
    rw [zero_add, hp.first] at h1
    rw [show i+(j-i) = j by omega, hp.last] at h2
    exact ⟨h1, h2⟩
  let Z (X : Fin n → ℝ) : ℝ := ∑ i ∈ Finset.range (j-1), miss (p (i+1)) w q X
  have hprob (i) (hi : i < j-1) : ∫ X, miss (p (i+1)) w q X ∂sampleLaw f n ≤ ε := by
    have h1 := hp.low (i+1) (by omega)
    have h2 := (hpmem (i+1+1) (by omega)).2
    have h3 := no_pair (n := n) hD hF' hw (m := q) (by omega) (hpmem (i+1) (by omega)).1
      (by nlinarith) hc hf' hn hnw
    have e0 : sampleLaw (ext f) n = sampleLaw f n := by unfold sampleLaw; rw [h.law_ext]
    rw [e0] at h3
    have h4 := (miss_int (n := n) hD (p (i+1)) w q).2
    rw [e0] at h4
    rw [h4]
    refine h3.trans ?_
    rw [← hP, div_le_iff₀ (by positivity)]
    have h5 := hjδ.trans (mul_le_mul_of_nonneg_right (min_le_right (η*m) (ε*η*m/(2*P))) hu.le)
    have h6 : P ≤ ε*(n^2*w)*(η*(m/j)/2) := by
      have e2 : ε*((n:ℝ)^2*w)*(η*(m/j)/2) = P*(ε*η*m/(2*P)*(n^2*w))/j := by field_simp
      rw [e2, le_div_iff₀ hj0]; gcongr
    refine h6.trans ?_
    calc _ ≤ ε*(n^2*w)*(q*w) := by gcongr; linarith
      _ = _ := by ring
  have hmi (i) : Integrable (miss (n := n) (p (i+1)) w q) (sampleLaw f n) :=
    Integrable.of_bound (miss_meas _ w q).aestronglyMeasurable 1 (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (miss_mem ..).1]; exact (miss_mem ..).2)
  refine ⟨Z, fun X => Finset.sum_nonneg fun i _ => (miss_mem ..).1, integrable_finsetSum _ fun i _ => hmi i, ?_, ?_⟩
  · simp only [Z]
    rw [integral_finsetSum _ fun i _ => hmi i]
    refine (Finset.sum_le_card_nsmul _ _ ε fun i hi => hprob i (Finset.mem_range.mp hi)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
    gcongr; omega
  intro X a ha
  classical
  -- the place of the narrow bin after p i
  have hplace (i : ℕ) : ∃ u, p i ≤ u ∧ u + w ≤ p i + (q*w+w) ∧ (i < j → 0 ≤ p i →
      (4/(n^2*w) - 4*F/n)*(1 - miss (p i) w q X) ≤ noise (ext f) X (u, u+w)) := by
    have hqw : 0 ≤ (q:ℝ)*w := by positivity
    by_cases hc0 : count (p i) w q X = 0
    · refine ⟨p i, le_rfl, by linarith, fun _ _ => ?_⟩
      have := noise_nonneg (f := ext f) (X := X) (e := (p i, p i + w)) (by simp only; linarith)
      simpa [miss, hc0] using this
    · obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := exists_pair hw hc0
      refine ⟨X s, h4, by linarith, fun hi hp0 => ?_⟩
      have h6 := hp.low i hi
      have h7 := (hpmem (i+1) hi).2
      have := pair_noise hD hF' (by omega) hw h1 h2 h3 (by linarith) (by nlinarith)
      simpa [miss, hc0] using this
  choose u hu1 hu2 hu3 using hplace
  obtain ⟨l, c1, c2, c3, c4⟩ := trial (j := j) (p := p) (u := u) (w := w) (v := q*w+w) (h := M/j) hD X hw
    (by positivity) (fun i hi => by have := hp.low i hi; nlinarith) hp.high (fun i => ⟨hu1 i, hu2 i⟩)
    hp.first hp.last ha
  refine ⟨l, c1, c2, c3.trans ?_, le_trans ?_ c4⟩
  · have h1 : 4*(q*w+w)*(M/j)*S ≤ ε/2/j^2 := by
      have h2 : q*w+w ≤ 2*(η*(m/j)) := by linarith
      calc _ ≤ 4*(2*(η*(m/j)))*(M/j)*S := by gcongr
        _ = 8*η*m*M*S/j^2 := by field_simp; ring
        _ ≤ _ := by gcongr
    calc _ ≤ ((FewKnots.slopeI f)^3/12+ε/2)/j^2 + ε/2/j^2 := add_le_add hpb h1
      _ = _ := by ring
  · have h1 : ∑ i ∈ Finset.range a, (4/((n:ℝ)^2*w) - 4*F/n)*(1 - miss (p (i+1)) w q X) ≤
        ∑ i ∈ Finset.range a, noise (ext f) X (u (i+1), u (i+1)+w) :=
      Finset.sum_le_sum fun i hi => by
        have := Finset.mem_range.mp hi
        exact hu3 (i+1) (by omega) (hpmem _ (by omega)).1
    refine le_trans ?_ h1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Finset.range a, miss (p (i+1)) w q X ≤ Z X :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        fun i _ _ => (miss_mem ..).1
    have h3 : 0 ≤ 4/((n:ℝ)^2*w) - 4*F/n := by
      have e2 : 4/((n:ℝ)^2*w) - 4*F/n = 4/(n^2*w)*(1-F*(n*w)) := by field_simp
      rw [e2]; exact mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) h3

end OracleCount.ShortBins
