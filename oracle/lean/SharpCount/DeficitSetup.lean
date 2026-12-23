module

public import SharpCount.BorelScale
public import SharpCount.SampleScale
public import SharpCount.ThinFlat
import Mathlib.Tactic

/-! # Tools for the deficit and Theorem A

Events with a given failure probability, the excess of near fits, and Lemma 4 in the form that the
deficit needs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-! ### Events with a given failure probability -/

/-- For all large n the event has a failure probability of at most δ. -/
def Mostly (f : ℝ → ℝ) (δ : ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, P n X

theorem WHP.mostly {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : WHP f P) {δ : ℝ} (hδ : 0 < δ) :
    Mostly f δ P := h δ hδ

theorem WHP.of_mostly {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : ∀ δ : ℝ, 0 < δ → Mostly f δ P) :
    WHP f P := h

theorem Mostly.and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} {a b : ℝ} (hP : Mostly f a P)
    (hQ : Mostly f b Q) : Mostly f (a+b) fun n X => P n X ∧ Q n X := by
  filter_upwards [hP, hQ] with n ⟨E, hE, pE, hE'⟩ ⟨F, hF, pF, hF'⟩
  refine ⟨E ∩ F, hE.inter hF, ?_, fun X hX => ⟨hE' X hX.1, hF' X hX.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

theorem Mostly.transfer {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} {a b : ℝ} (hP : Mostly f a P)
    (hab : a ≤ b) (h : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : Mostly f b Q := by
  filter_upwards [hP, h] with n ⟨E, hE, pE, hE'⟩ h2
  exact ⟨E, hE, pE.trans hab, fun X hX => h2 X (hE' X hX)⟩

theorem Mostly.of_bad {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {δ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (sampleLaw f n).real {X | ¬ P n X} ≤ δ) : Mostly f δ P := by
  filter_upwards [h] with n hn
  refine ⟨(toMeasurable (sampleLaw f n) {X | ¬ P n X})ᶜ, (measurableSet_toMeasurable _ _).compl,
    ?_, fun X hX => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable]; exact hn
  · by_contra hP
    exact hX (subset_toMeasurable _ _ hP)

/-- Finitely many events. -/
theorem Mostly.ball {ι : Type*} (s : Finset ι) {P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop} {δ : ℝ}
    (h : ∀ i ∈ s, Mostly f δ (P i)) : Mostly f (s.card*δ) fun n X => ∀ i ∈ s, P i n X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Eventually.of_forall fun n => ⟨univ, .univ, by simp, fun X _ i hi => by simp at hi⟩
  | insert i s hi ih =>
    refine ((h i (by simp)).and (ih fun j hj => h j (by simp [hj]))).transfer
      (le_of_eq ?_) (Eventually.of_forall fun n X hX j hj => ?_)
    · rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hX.1
      · exact hX.2 j hj

/-- Markov's inequality for a bound that may differ from n to n. -/
theorem Mostly.of_mean {P : ∀ n : ℕ, (Fin n → ℝ) → ℝ → Prop} {ε δ : ℝ} (hε : 0 < ε)
    (hmono : ∀ n X a b, a ≤ b → P n X a → P n X b) (h : H1Density f)
    (hV : ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
      Integrable V (sampleLaw f n) ∧ (∫ X, V X ∂sampleLaw f n) ≤ ε*δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, P n X (V X)) :
    Mostly f δ fun n X => P n X (ε*(n:ℝ)^(2/3:ℝ)) := by
  refine Mostly.of_bad ?_
  filter_upwards [hV, eventually_gt_atTop 0] with n ⟨V, h0, hi, hm, hP⟩ hn
  have := sampleLaw_prob h n
  have hT : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h1 := markov_scale (C := ε*δ) (Eventually.of_forall h0) hi hm hT hε
  rw [mul_div_cancel_left₀ _ hε.ne'] at h1
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
  filter_upwards [hP] with X hX hbad
  by_contra hc
  exact hbad (hmono n X _ _ (not_le.mp hc).le hX)

/-! ### The excess of near fits -/

theorem cube_seven (n : ℕ) : (n:ℝ)^(7/3:ℝ) = cube n^7 := by
  rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- All near fits to a pilot with (P') have small excess at once. -/
theorem near_excess (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {e : ℝ} (he : 0 < e) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) → Excess f X B e := by
  refine WHP.of_tight (Q := Budget f) (fun δ hδ => budget_tight h hδ) (fun M hM => ?_) h
  let η := e/(4*(M+1))
  have hη : 0 < η := by positivity
  let K := 2/η+4
  have hK : 0 < K := by positivity
  let ε := min 1 (e/(6*K))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : K*(3*ε) ≤ e/2 := by
    have h1 : ε ≤ e/(6*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine (hg.2 ε hε).transfer ?_
  filter_upwards [cube_atTop.eventually_ge_atTop 1, hτ.eventually_le_const hε] with n hT hτn X hX
    hB B hN
  refine ⟨hN.1, ?_⟩
  change _ ≤ _ + e*cube n
  change cube n * _ ≤ ε at hX
  rw [cube_seven] at hτn
  have hT0 := cube_nonneg n
  have h1 := hN.excess (h0 n) (h1_memLp h) (hg.1 n X) hη
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h3 : (cube n * √(sqDist (g n X) f))^2 ≤ ε := by
    have := pow_le_pow_left₀ (by positivity) hX 2
    nlinarith
  rw [mul_pow, Real.sq_sqrt (sqDist_nonneg _ _)] at h3
  have h4 : cube n^2*τ n ≤ ε := by
    refine le_trans ?_ hτn
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by norm_num)) (h0 n)
  have h5 : n*(2*sqDist (g n X) f + τ n/2) ≤ 3*ε*cube n := by
    calc (n:ℝ)*(2*sqDist (g n X) f + τ n/2)
        = cube n*(2*(cube n^2*sqDist (g n X) f) + cube n^2*τ n/2) := by
          nth_rw 1 [← cube_pow n]; ring
      _ ≤ cube n*(2*ε+ε/2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hT0 hε.le]
  have h6 := mul_le_mul_of_nonneg_left h5 hK.le
  have h7 := mul_le_mul_of_nonneg_right hεK hT0
  have h8 := mul_le_mul_of_nonneg_left hB.1 (by positivity : 0 ≤ 2*η)
  have h9 : 2*η*(M*cube n) ≤ e/2*cube n := by
    have : 2*η*M ≤ e/2 := by
      simp only [η]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 2*η*(M*cube n) = 2*η*M*cube n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hT0
  have e1 : (n:ℝ)*(2*η*oracleLoss f X + (2/η+4)*(2*sqDist (g n X) f + τ n/2)) =
    2*η*(n*oracleLoss f X) + K*(n*(2*sqDist (g n X) f + τ n/2)) := by simp only [K]; ring
  rw [e1] at h2
  linarith

/-! ### Thin and flat regions -/

/-- **Lemma 4 with the regions of section 2.3.** First the closed intervals K where f is positive,
then intervals G inside K with slopes a of size at least c, such that f' is close to the slopes.
Outside G there are few up-crossings. The error ρ c of the slopes is chosen after K. -/
theorem exists_good (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ K : Finset (ℝ × ℝ),
    (∀ q ∈ K, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ ∀ x ∈ Icc q.1 q.2, 0 < f x) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ (G : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
      (∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p| ∧ ∃ q ∈ K, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∧
      ∑ p ∈ G, (∫ x in p.1..p.2, |deriv f x - a p|) ≤ ρ*c ∧
      ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
        Integrable V (sampleLaw f n) ∧ (∫ X, V X ∂sampleLaw f n) ≤ ε*(n:ℝ)^(2/3:ℝ) ∧
        ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
          (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ V X + C*e*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨θ, hθ, h1⟩ := thin_flat h hε
  obtain ⟨K, lo, hlo, hK, -, hf, hKθ, h2⟩ := exists_regions h hθ
  refine ⟨K, fun q hq => ⟨(hK.mem q hq).1, (hK.mem q hq).2.1, (hK.mem q hq).2.2, fun x hx =>
    hlo.trans_le (hf x (mem_cover.mpr ⟨q, hq, hx⟩))⟩, fun ρ hρ => ?_⟩
  obtain ⟨c, ς, C, hc, hς, hC, h3⟩ := h1 K lo hlo hK hf hKθ
  obtain ⟨I, a, hI, hIK, hsub, hsum⟩ := h2 (min ς (ρ*c)) (by positivity)
  refine ⟨steepPieces I a c, a, c, C, hc, hC.le, fun p hp => ?_, ?_,
    h3 c le_rfl I a hI hIK (hsum.trans (min_le_left _ _))⟩
  · obtain ⟨hp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hpq⟩ := hsub p hp
    have hp12 := (hI.mem p hp).2.1
    exact ⟨hp12, hpc, q, hq, (hpq (left_mem_Icc.mpr hp12.le)).1,
      (hpq (right_mem_Icc.mpr hp12.le)).2⟩
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p hp _ => ?_).trans (hsum.trans (min_le_right _ _))
    exact intervalIntegral.integral_nonneg (hI.mem p hp).2.1.le fun _ _ => abs_nonneg _

end OracleCount.SharpCount
