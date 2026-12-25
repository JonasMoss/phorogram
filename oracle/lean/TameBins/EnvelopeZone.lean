module

public import TameBins.EnvelopeKnots
public import TameBins.EnvelopeFill
public import TameBins.NormalGrid
import Mathlib.Tactic

/-!
# The envelope for an interval of the line

`zonePoisson` is the statement in the Poisson model. The envelope depends on the data in `[a,b)` only,
it is a bound for every sample, and it has moments of all orders. `zoneEnvelope` is the statement for
exactly `n` observations, for all best parts and best histograms.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount (Batch Bins draw poissonSample iidLaw countIn)
open OracleCount.CLT
open OracleCount.AlmostSure (PartOn occ binCost)
open Zone.Map (Part)

variable {f g F : ℝ → ℝ} {n n' m : ℕ} {t σ a b a' c' ε ε' φ S : ℝ} {P : Bins} {w : Batch}

/-! ### Near-best partitions -/

theorem exists_ext (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    ∃ F, Continuous F ∧ ∀ x ∈ Icc a b, f x = F x :=
  ⟨IccExtend hab.le (domRestrict (Icc a b) f), hc.domRestrict.Icc_extend', fun x hx => by
    rw [IccExtend_of_mem hab.le _ hx]; rfl⟩

/-- Limiting counts are counts of near-best partitions. -/
theorem NearBest.of_winCounts (h : m ∈ winCounts f n a b w) (hε : 0 < ε) :
    ∃ P, NearBest f n w a b ε P ∧ (occ w P).card = m := by
  obtain ⟨P, h1, h2, h3⟩ := h ε hε
  exact ⟨P, ⟨h1, h2⟩, h3⟩

theorem winCost_eqOn (h : ∀ x ∈ Icc a b, f x = F x) (ha : a ≤ a') (hc : c' ≤ b)
    (hP : PartOn a' c' P) : winCost f n w P = winCost F n w P := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hP.proper e he
  unfold binCost
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le h2.le] at hx
  simp only [h x ⟨ha.trans (h1.trans hx.1), hx.2.trans (h3.trans hc)⟩]

theorem NearBest.eqOn (h : ∀ x ∈ Icc a b, f x = F x) (ha : a ≤ a') (hc : c' ≤ b)
    (hP : NearBest F n w a' c' ε P) : NearBest f n w a' c' ε P :=
  ⟨hP.part, fun Q hQ => by
    rw [winCost_eqOn h ha hc hP.part, winCost_eqOn h ha hc hQ]; exact hP.best Q hQ⟩

/-- A near-best partition in other units. -/
theorem NearBest.zoom (h : Part f g n n' t σ a b) (ha : a ≤ a') (hac : a' < c') (hc : c' ≤ b)
    (hε : ε ≤ σ * n' / n * ε') (hP : NearBest f n w a' c' ε P) :
    ∃ P', NearBest g n' (zoom t σ w) (t + σ * a') (t + σ * c') ε' P' ∧
      (occ (zoom t σ w) P').card = (occ w P).card := by
  have hk := h.mono ha hac hc
  have hac' := zoom_mono (t := t) h.pos hac
  have n0 : (0 : ℝ) < n := by exact_mod_cast h.size
  have n1 : (0 : ℝ) < n' := by exact_mod_cast h.size'
  have hκ : 0 < σ * n' / n := by have := h.pos; positivity
  obtain ⟨C, hC, rfl⟩ := exists_aff hac hP.part
  refine ⟨C.image (affBin (t + σ * a') (t + σ * c')),
    ⟨(partOn_aff hac').2 (PartOn.free.2 hC), fun Q hQ => ?_⟩, occ_zoom h.pos hac C⟩
  obtain ⟨B, hB, rfl⟩ := exists_aff hac' hQ
  have h1 := hP.best _ ((partOn_aff hac).2 (PartOn.free.2 hB))
  rw [hk.cost hC, hk.cost hB] at h1
  refine le_of_mul_le_mul_left (h1.trans ?_) hκ
  rw [mul_add]; gcongr

/-! ### Moments -/

theorem moments_of_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {A : ℕ → ℝ} (hX : Measurable X) (h0 : ∀ w, 0 ≤ X w)
    (hY : Moments Q Y A) (h : P.map X = Q.map Y) : Moments P X A := by
  have hi (k : ℕ) : IdentDistrib (fun w => X w ^ k) (fun w => Y w ^ k) P Q :=
    IdentDistrib.comp ⟨hX.aemeasurable, hY.meas.aemeasurable, h⟩ (measurable_id.pow_const k)
  exact ⟨hX, h0, fun k => (hi k).integrable_iff.2 (hY.int k), fun k =>
    (hi k).integral_eq.trans_le (hY.le k)⟩

/-- The size in terms of the number of observations and the number of units. -/
theorem size_le (hn : 0 < n) (hab : a < b) (hφ : 0 < φ) (hS : 0 < S) {T l : ℝ} (hT : 0 ≤ T)
    (hT' : (n' : ℝ) = T ^ 3) (hl : l = S * (b - a) / (64 * φ)) (h : n' * l ≤ 2 * (n * φ * (b - a))) :
    size T l ≤ 2 * √((1 + Zone.units n φ S a b) * (n * φ * (b - a))) := by
  have hab' := sub_pos.2 hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu := Zone.unit_pos hn hφ hS
  have hu3 : Zone.unit n φ S ^ 3 = φ / (n * S ^ 2) := by
    rw [Zone.unit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set κ := Zone.units n φ S a b with hκ
  set ν := n * φ * (b - a) with hν
  have k0 : 0 < κ := div_pos hab' hu
  have v0 : 0 < ν := by positivity
  have l0 : 0 < l := by rw [hl]; positivity
  have k3 : κ ^ 3 = ν * (64 * l) ^ 2 := by
    rw [hκ, Zone.units, div_pow, hu3, hl, hν]; field_simp
  have h1 : (T ^ 2 * l) ^ 2 ≤ ν * κ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).1 ?_
    calc _ = (n' * l) ^ 4 * l ^ 2 := by rw [hT']; ring
      _ ≤ (2 * ν) ^ 4 * l ^ 2 := by gcongr
      _ ≤ ν ^ 3 * κ ^ 3 := by rw [k3]; nlinarith [show 0 ≤ ν ^ 4 * l ^ 2 by positivity]
      _ = _ := by ring
  have h2 : √(T ^ 3 * l) ^ 2 ≤ 2 * ν := by
    rw [Real.sq_sqrt (by positivity), ← hT']; exact h
  have h3 : size T l ^ 2 ≤ 4 * ((1 + κ) * ν) := by
    unfold size
    nlinarith [sq_nonneg (√(T ^ 3 * l) - T ^ 2 * l), mul_pos k0 v0]
  calc _ ≤ √(4 * ((1 + κ) * ν)) := Real.le_sqrt_of_sq_le h3
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The envelope for an interval in the Poisson model.** All ends in a countable set are treated at
once, for every sample `w`. The tolerance `φ` is the size of the cost of one bin. -/
theorem zonePoisson : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (f : ℝ → ℝ) (φ S a b : ℝ) (n : ℕ) (E : Set ℝ),
    E.Countable → 0 < n → Density f → a < b → 0 < φ → 0 < S → S * (b - a) ≤ 8 * φ →
    (∀ x ∈ Icc a b, φ / 4 ≤ f x ∧ f x ≤ φ) →
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|) →
      ∃ Z : Batch → ℝ, Measurable[countField (Ico a b)] Z ∧
        Moments (poissonSample (law f) n) Z (fun k => M k *
          ((1 + Zone.units n φ S a b) * (n * φ * (b - a)) +
            √((1 + Zone.units n φ S a b) * (n * φ * (b - a))) ^ k)) ∧
        ∀ w, ∀ a' ∈ E, ∀ c' ∈ E, a ≤ a' → a' < c' → c' ≤ b →
          ∀ P, NearBest f n w a' c' φ P → ((occ w P).card : ℝ) ≤ Z w := by
  obtain ⟨M, hM⟩ := envelopeLocal (lo := 1 / 8) 4 67 (by norm_num)
  obtain ⟨A, hA, hcount⟩ := count_moments (μ := 1) zero_le_one
  refine ⟨fun k => |M k| * (2 + 2 ^ k) + (1 + A (k - 1)), fun k => by have := hA (k - 1); positivity,
    fun f φ S a b n E hE hn hf hab hφ hS hL hb hs => ?_⟩
  have hab' := sub_pos.2 hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := hf.prob
  have k0 : 0 < Zone.units n φ S a b := div_pos hab' (Zone.unit_pos hn hφ hS)
  set ν := n * φ * (b - a) with hν
  have v0 : 0 < ν := by positivity
  set B := (1 + Zone.units n φ S a b) * ν with hB
  have hνB : ν ≤ B := by rw [hB]; nlinarith [mul_pos k0 v0]
  have B0 : 0 < B := v0.trans_le hνB
  rcases le_total 1 ν with h1 | h1
  · -- many observations
    obtain ⟨g, n', t, σ, hP, hg, hgb, hgd, e1, e2, h2, h3⟩ := exists_unit hab hφ hS hL hb hs h1
    have n1 : (1 : ℝ) ≤ n' := by exact_mod_cast hP.size'
    set T : ℝ := (n' : ℝ) ^ (1 / 3 : ℝ) with hT
    have T3 : (n' : ℝ) = T ^ 3 := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hlen : t + σ * b - (t + σ * a) = σ * (b - a) := by ring
    obtain ⟨Y, h4, h5, h6⟩ := hM g hgb hg hgd n' T (Real.one_le_rpow n1 (by norm_num)) T3
      (t + σ * a) (t + σ * b) hP.low (zoom_mono (t := t) hP.pos hab).le hP.high
      ((fun x => t + σ * x) '' E) (hE.image _)
    refine ⟨Y ∘ zoom t σ, Normal.zoom_field hP.pos t a b h4, (moments_of_law
      (h5.meas.comp (zoom_meas t σ)) (fun w => h5.nonneg _) h5 (hP.law hf hgd h4)).weaken fun k => ?_,
      fun w a' ha' c' hc' j1 j2 j3 P hN => ?_⟩
    · rw [hlen]
      have h7 := size_le (n' := n') hn hab hφ hS (T := T) (by positivity) T3 e2 h3
      have h8 : 0 ≤ size T (σ * (b - a)) := by
        have := hP.pos
        unfold size; positivity
      have h9 := pow_le_pow_left₀ h8 h7 k
      rw [mul_pow] at h9
      have r0 : 0 ≤ √B ^ k := by positivity
      have h10 := hA (k - 1)
      have p0 : (0 : ℝ) ≤ 2 ^ k := by positivity
      calc _ ≤ |M k| * (n' * (σ * (b - a)) + size T (σ * (b - a)) ^ k) := by
            have := hP.pos
            gcongr; exact le_abs_self _
        _ ≤ |M k| * ((2 + 2 ^ k) * (B + √B ^ k)) := by gcongr; nlinarith
        _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have h7 : φ ≤ σ * n' / n * 1 := by
        rw [mul_one, le_div_iff₀ hn']
        refine le_of_mul_le_mul_right (a := b - a) ?_ hab'
        calc _ = ν := by rw [hν]; ring
          _ ≤ _ := h2
          _ = _ := by ring
      obtain ⟨P', h8, h9⟩ := hN.zoom hP j1 j2 j3 h7
      rw [← h9]
      have hm := zoom_mono (t := t) hP.pos
      exact h6 _ _ ⟨a', ha', rfl⟩ _ ⟨c', hc', rfl⟩ (hm.monotone j1) (hm j2) (hm.monotone j3) P' h8
  · -- few observations
    refine ⟨fun w => (countIn (Ico a b) w : ℝ), ?_, (hcount (law f) (Ico a b) n ν measurableSet_Ico
      ?_ h1).weaken fun k => ?_, fun w a' _ c' _ j1 _ j3 P hN =>
        Nat.cast_le.2 (card_window hN.part j1 j3 subset_rfl w)⟩
    · have h2 := countIn_field (S := Ico a b) (A := Ico a b) measurableSet_Ico subset_rfl
      exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp h2
    · rw [Normal.law_mass hf hab.le, hν, mul_assoc]
      gcongr
      have := intervalIntegral.integral_mono_on hab.le (hf.integrable.intervalIntegrable (a := a)
        (b := b)) (intervalIntegrable_const (c := φ)) fun x hx => (hb x hx).2
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    · have h2 := hA (k - 1)
      have h3 : 0 ≤ |M k| * (2 + 2 ^ k) := by positivity
      rcases k with - | k
      · simp only [ite_true, pow_zero]; simp only [pow_zero] at h3; nlinarith
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        have r0 : 0 ≤ √B ^ (k + 1) := by positivity
        calc _ ≤ B * A (k + 1 - 1) := by gcongr
          _ ≤ (|M (k + 1)| * (2 + 2 ^ (k + 1)) + (1 + A (k + 1 - 1))) * B := by nlinarith
          _ ≤ _ := by gcongr; linarith

/-! ### Exactly `n` observations -/

theorem ae_ne (hf : Density f) (n : ℕ) (a : ℝ) : ∀ᵐ X ∂samples f n, ∀ i, X i ≠ a :=
  ae_samples hf n <| (Measure.ae_ne volume a).mono fun _ h _ => h

/-- **The envelope for an interval.** -/
theorem zoneEnvelope : Zone.ZoneEnvelope := by
  obtain ⟨M, hM, h⟩ := zonePoisson
  obtain ⟨C₀, hC₀, ht⟩ := Normal.transfer_window (δ := 1 / 2) (by norm_num)
  have m2 := hM 2
  have m3 := hM 3
  set C := 1 + 2 * C₀ * (M 2 + M 3) with hC
  have C1 : 1 ≤ C := by rw [hC]; linarith [show 0 ≤ 2 * C₀ * (M 2 + M 3) by positivity]
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [ht, eventually_gt_atTop 0] with n ht hn f φ S a b hf hab hφ hS hL hb hs hm
  have := hf.prob
  have hab' := sub_pos.2 hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Z, h1, h2, h3⟩ := h f φ S a b n _ (ends_countable a b) hn hf hab hφ hS hL hb hs
  have k0 : 0 < Zone.units n φ S a b := div_pos hab' (Zone.unit_pos hn hφ hS)
  set ν := n * φ * (b - a) with hν
  have v0 : 0 < ν := by positivity
  rw [mul_assoc C]
  set B := (1 + Zone.units n φ S a b) * ν with hB
  have B0 : 0 < B := by positivity
  -- the passage from the Poisson model
  have key (k : ℕ) : Integrable (fun X => Z (draw n X) ^ k) (samples f n) ∧
      ∫ X, Z (draw n X) ^ k ∂samples f n ≤ C₀ * (M k * (B + √B ^ k)) := by
    refine ⟨OracleCount.integrable_iid (h2.int k), ?_⟩
    refine (ht (law f) (Ico a b) measurableSet_Ico ?_ (fun w => Z w ^ k) (h1.pow_const k)
      (fun w => pow_nonneg (h2.nonneg w) k) (h2.int k)).trans
      (mul_le_mul_of_nonneg_left (h2.le k) hC₀)
    have h5 : (law f).real (Ico a b) ≤ (law f).real (Icc a b) :=
      measureReal_mono Ico_subset_Icc_self
    linarith
  have hmeas : Measurable fun X : Fin n → ℝ => Z (draw n X) :=
    h2.meas.comp (OracleCount.measurable_draw n)
  refine ⟨fun X => Z (draw n X), fun X => h2.nonneg _, ?_, ?_, fun h4 => ?_, ?_⟩
  · refine (integrable_norm_rpow_iff hmeas.aestronglyMeasurable (by norm_num) (by norm_num)).1 ?_
    refine (key 3).1.congr (.of_forall fun X => ?_)
    simp only [Real.norm_of_nonneg (h2.nonneg _), ENNReal.toReal_ofNat]
    exact (Real.rpow_natCast _ 3).symm
  · refine (key 2).2.trans ?_
    rw [Real.sq_sqrt B0.le, hC]
    nlinarith [show 0 ≤ C₀ * M 3 * B by positivity]
  · have hB1 : 1 ≤ B := by rw [hB]; nlinarith [mul_pos k0 v0]
    have h5 : B ≤ √B ^ 3 := by
      have : 1 ≤ √B := Real.one_le_sqrt.2 hB1
      have h6 := Real.sq_sqrt B0.le
      calc B = √B ^ 2 * 1 := by rw [h6, mul_one]
        _ ≤ √B ^ 2 * √B := by gcongr
        _ = _ := by ring
    have h6 : (C * B) ^ (3 / 2 : ℝ) = C ^ (3 / 2 : ℝ) * √B ^ 3 := by
      rw [Real.mul_rpow (by linarith) B0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul B0.le]
      norm_num
    have h7 : C ≤ C ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one C]
      exact Real.rpow_le_rpow_of_exponent_le C1 (by norm_num)
    rw [h6]
    calc _ ≤ C₀ * (M 3 * (B + √B ^ 3)) := (key 3).2
      _ ≤ C₀ * (M 3 * (√B ^ 3 + √B ^ 3)) := by gcongr
      _ = 2 * C₀ * M 3 * √B ^ 3 := by ring
      _ ≤ C * √B ^ 3 := by
          gcongr
          rw [hC]; nlinarith [show 0 ≤ C₀ * M 2 by positivity]
      _ ≤ _ := by gcongr
  · filter_upwards [ae_injective f n, ae_ne hf n a, ae_ne hf n b] with X hX ha hb'
    have hc : ContinuousOn f (Icc a b) := (LipschitzOnWith.of_dist_le_mul (K := ⟨S, hS.le⟩)
      fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq]; exact hs x hx y hy).continuousOn
    obtain ⟨F, hF, hfF⟩ := exists_ext hab hc
    exact envelops_of hf hn hX ha hb' hF hfF hφ (h2.nonneg _) fun a' ha' c' hc' j1 j2 j3 P hP =>
      h3 _ a' ha' c' hc' j1 j2 j3 P (hP.eqOn hfF j1 j3)

end TameBins.Envelope
