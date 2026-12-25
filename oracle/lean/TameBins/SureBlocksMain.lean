module

public import TameBins.SureChain
import Mathlib.Tactic

/-!
# Many blocks: the theorem

`blk_link`: a zone with at least `n ^ ρ` units is a block for `chain`, off an event with probability at
most `n ^ (-4)`. `blocks`: for a set of disjoint blocks there is a number `c` such that `Central` holds,
off an event with probability at most `n ^ (-2)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot)
open OracleCount (Batch draw poissonSample)
open OracleCount.CLT (countField countField_mono)
open Zone (IsZone Setting Envelops units unit few logs)

variable {f : ℝ → ℝ} {D : Set ℝ} {g : ℕ → ℝ}

/-- The two events of a block, and the envelopes, give the setting for the exchange. -/
theorem setting_of {n : ℕ} {φ s a b h y₁ y₂ : ℝ} {X : Fin n → ℝ} (hf : Density f)
    (hD : IsDomain f D) (hn : 0 < n) (hX : Function.Injective X) (hZ : IsZone f φ s a b) (h0 : 0 < h)
    (h6 : 6 * h ≤ b - a) (v1 : Envelops f X a (a + 3 * h) y₁) (v2 : Envelops f X (b - 3 * h) b y₂)
    (e1 : ∀ D : Set ℝ, D.OrdConnected → Icc a b ⊆ D →
      (∃ τ, Gap.Cuts f D X a b (a + h) (a + 2 * h) τ) ∧ ∀ t, Gap.IsBest f D X t →
        Long.Hits a (a + h) t ∧ Long.Hits (a + 2 * h) (a + 3 * h) t)
    (e2 : ∀ D : Set ℝ, D.OrdConnected → Icc a b ⊆ D →
      (∃ τ, Gap.Cuts f D X a b (b - 3 * h + h) (b - 3 * h + 2 * h) τ) ∧ ∀ t, Gap.IsBest f D X t →
        Long.Hits (b - 3 * h) (b - 3 * h + h) t ∧
          Long.Hits (b - 3 * h + 2 * h) (b - 3 * h + 3 * h) t) :
    Setting f D X a b (a + 3 * h) (b - 3 * h) y₁ y₂ := by
  have hI : Icc a b ⊆ D := (hZ.stretch le_rfl hZ.lt le_rfl).subset hf hD
  obtain ⟨c1, d1⟩ := e1 D hD.interval hI
  obtain ⟨c2, d2⟩ := e2 D hD.interval hI
  refine ⟨hf, hD.closed, hn, hX, hI, hZ.cont, by linarith,
    ⟨_, _, ⟨⟨le_rfl, by linarith, by linarith, by linarith⟩, c1, fun t ht => ?_,
      fun t ht => ?_, v1⟩⟩,
    ⟨_, _, ⟨⟨by linarith, by linarith, by linarith, le_rfl⟩, c2, fun t ht => ?_,
      fun t ht => ?_, v2⟩⟩⟩
  · obtain ⟨p, hp, k1, k2⟩ := (d1 t ht).1
    exact ⟨p, hp, k1, k1.le, k2⟩
  · obtain ⟨p, hp, k1, k2⟩ := (d1 t ht).2
    exact ⟨p, hp, k1, k2.le, by linarith⟩
  · obtain ⟨p, hp, k1, k2⟩ := (d2 t ht).1
    exact ⟨p, hp, by linarith, k1.le, k2⟩
  · obtain ⟨p, hp, k1, k2⟩ := (d2 t ht).2
    exact ⟨p, hp, k1, by linarith, by linarith⟩

theorem pow_small {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ρ) ≤ ε :=
  (((tendsto_rpow_neg_atTop hρ).comp tendsto_natCast_atTop_atTop).eventually_lt_const hε).mono
    fun _ h => h.le

/-- **A zone with many units is a block.** -/
theorem blk_link : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ), Density f →
    IsDomain f D → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop, ∀ φ s a b : ℝ, Blk f n ρ φ s a b →
      ∃ Z Y : Batch → ℝ, ∃ Bad : Set (Fin n → ℝ), Link f D n M a b (esize n φ (8 * s) a b) Z ∧
        Loc f n M a b (8 * (n : ℝ) ^ (-(7 / 8 * ρ)) * esize n φ (8 * s) a b) Y ∧
        (samples f n).real Bad ≤ (n : ℝ) ^ (-4 : ℝ) ∧ ∀ᵐ X ∂samples f n, X ∉ Bad →
          (∀ t, Gap.IsBest f D X t → ∃ z ∈ t, z.1 ∈ Icc a b) ∧
          ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1) → Swap f D g X a b (6 * Y (draw n X)) := by
  obtain ⟨M, hM, hE⟩ := env
  have hM' (k) : M k ≤ 2 ^ k * M k := le_mul_of_one_le_left (hM k) (one_le_pow₀ one_le_two)
  have hM0 (k) : 0 ≤ 2 ^ k * M k := by have := hM k; positivity
  refine ⟨fun k => 2 ^ k * M k, hM0, fun f D hf hD ρ hρ => ?_⟩
  obtain ⟨C₁, κ, K₁, hC₁, hκ, H₁⟩ := Zone.side Long.noLongBin Zone.zoneCuts
  have evK : ∀ᶠ n : ℕ in atTop, max 256 K₁ ≤ (n : ℝ) ^ ρ :=
    ((tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have ev5 := exp_small hκ (show 0 < ρ / 16 by positivity) (2 * C₁) 5 one_pos
  filter_upwards [H₁, evK, ev5, eventually_gt_atTop 0] with n H₁ evK ev5 hn φ s a b hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := hf.prob_samples n
  have hK256 : 256 ≤ (n : ℝ) ^ ρ := (le_max_left _ _).trans evK
  have hK₁ : K₁ ≤ (n : ℝ) ^ ρ := (le_max_right _ _).trans evK
  set h : ℝ := few n φ s a b * unit n φ s with hh
  obtain ⟨⟨E1, E2⟩, E3, E4, E5, E6⟩ := hB.ends hn hK256
  set σ : ℝ := esize n φ (8 * s) a b with hσ
  have hσ0 : 0 < σ := by linarith
  obtain ⟨Z, hZ, mZ⟩ := zone_env hE hf hn hB.zone le_rfl hB.zone.lt le_rfl E4
  obtain ⟨Y₁, hY₁, mY₁⟩ := zone_env hE hf hn hB.zone le_rfl (β := a + 3 * h) (by linarith)
    (by linarith) (E3 a).1
  obtain ⟨Y₂, hY₂, mY₂⟩ := zone_env hE hf hn hB.zone (α := b - 3 * h) (β := b - 3 * h + 3 * h)
    (by linarith) (by linarith) (by linarith) (E3 (b - 3 * h)).1
  set q := (n : ℝ) ^ (-(7 / 8 * ρ)) with hq
  have eq : ((n : ℝ) ^ ρ) ^ (-(7 / 8) : ℝ) = q := by
    rw [← Real.rpow_mul hn'.le, hq]; congr 1; ring
  have pos {α β S φ : ℝ} (h1 : 1 ≤ (1 + units n φ S α β) * (n * φ * (β - α))) :
      0 < esize n φ S α β := Real.sqrt_pos.2 (by linarith)
  have L₁ : Loc f n M a b (4 * q * σ) Y₁ := by
    refine Loc.mono ⟨hY₁.meas, hY₁.nonneg, pos (E3 a).1, mY₁⟩ (fun _ => le_rfl) hM le_rfl
      (by linarith) ?_
    rw [← eq]; exact (E3 a).2
  have L₂ : Loc f n M a b (4 * q * σ) Y₂ := by
    refine Loc.mono ⟨hY₂.meas, hY₂.nonneg, pos (E3 (b - 3 * h)).1, mY₂⟩ (fun _ => le_rfl) hM
      (by linarith) (by linarith) ?_
    rw [← eq]; exact (E3 (b - 3 * h)).2
  obtain ⟨B₁, -, a2, a3⟩ := H₁ f _ _ _ _ hf hB.zone hB.mass (hK₁.trans hB.many) a h
    rfl le_rfl (by linarith)
  obtain ⟨B₂, -, b2, b3⟩ := H₁ f _ _ _ _ hf hB.zone hB.mass (hK₁.trans hB.many)
    (b - 3 * h) h rfl (by linarith) (by linarith)
  have hI : Icc a b ⊆ D := (hB.zone.stretch le_rfl hB.zone.lt le_rfl).subset hf hD
  refine ⟨Z, fun w => Y₁ w + Y₂ w, B₁ ∪ B₂, ⟨hB.zone.lt, hI, hB.zone.cont,
    Loc.mono ⟨hZ.meas, hZ.nonneg, hσ0, mZ⟩ hM' hM0 le_rfl le_rfl le_rfl, hZ.dom⟩, ?_, ?_, ?_⟩
  · have := L₁.add hM L₂
    rwa [show 4 * q * σ + 4 * q * σ = 8 * q * σ by ring] at this
  · refine (measureReal_union_le _ _).trans ((add_le_add a2 b2).trans ?_)
    have h2 : (n : ℝ) ^ (ρ / 16) ≤ √(few n φ s a b) := by
      rw [← Real.rpow_mul hn'.le] at E6
      rw [Real.sqrt_eq_rpow]
      calc _ = ((n : ℝ) ^ (ρ * (1 / 8))) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hn'.le]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow (by positivity) E6 (by norm_num)
    have h4 : Real.exp (-(κ * √(few n φ s a b))) ≤ Real.exp (-(κ * (n : ℝ) ^ (ρ / 16))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2 hκ.le))
    have h5 : (n : ℝ) = (n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hn']; norm_num
    have h6 : 0 < (n : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hn' _
    calc _ = 2 * C₁ * logs n φ s * Real.exp (-(κ * √(few n φ s a b))) := by ring
      _ ≤ 2 * C₁ * n * Real.exp (-(κ * (n : ℝ) ^ (ρ / 16))) := by
          gcongr
          exact hB.log
      _ = 2 * C₁ * (n : ℝ) ^ (5 : ℝ) * Real.exp (-(κ * (n : ℝ) ^ (ρ / 16))) *
          (n : ℝ) ^ (-4 : ℝ) := by
        linear_combination (2 * C₁ * Real.exp (-(κ * (n : ℝ) ^ (ρ / 16)))) * h5
      _ ≤ 1 * (n : ℝ) ^ (-4 : ℝ) := by gcongr
      _ = _ := one_mul _
  · filter_upwards [Envelope.ae_ne hf n a, Envelope.ae_ne hf n b, Envelope.ae_ne hf n (a + 3 * h),
      Envelope.ae_ne hf n (b - 3 * h), ae_injective f n] with X h1 h2 h3 h4 hX hXB
    simp only [mem_union, not_or] at hXB
    refine ⟨fun t ht => ?_, fun g hg => ?_⟩
    · obtain ⟨p, hp, k1, k2⟩ := ((a3 X hXB.1 D hD.interval hI).2 t ht).1
      exact ⟨p, hp, by linarith, by linarith⟩
    have v2 := hY₂.sample X hX h4 (fun k => by rw [sub_add_cancel]; exact h2 k)
    rw [sub_add_cancel] at v2
    refine (block_swap hg (setting_of hf hD hn hX hB.zone E1 E2 (hY₁.sample X hX h1 h3) v2
      (fun D hD hI => a3 X hXB.1 D hD hI) fun D hD hI => b3 X hXB.2 D hD hI)).mono ?_
    have := hY₁.nonneg (draw n X)
    have := hY₂.nonneg (draw n X)
    linarith

/-- **Many blocks.** -/
theorem blocks (hf : Density f) (hD : IsDomain f D) (hg : ∀ k, |g k| ≤ 1) {ρ A θ : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) (I : Finset ι) (φ s a b : ι → ℝ),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
      (∀ i ∈ I, Blk f n ρ (φ i) (s i) (a i) (b i)) →
      (∀ i ∈ I, esize n (φ i) (8 * s i) (a i) (b i) ≤ (n : ℝ) ^ (-ρ) * scal n) →
      ∑ i ∈ I, esize n (φ i) (8 * s i) (a i) (b i) ≤ A * scal n →
      ∃ c, (samples f n).real
        {X | ¬Central f D g (⋃ i ∈ I, Ico (a i) (b i)) c (θ * scal n) X} ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
  classical
  obtain ⟨M, hM, hL⟩ := blk_link
  have hM2 := hM 2
  have ev3 := pow_small hρ (show 0 < min (θ / 17) 1 / A by positivity)
  have ev4 := pow_small (show 0 < 7 / 8 * ρ by positivity)
    (show 0 < min (1 / 8) (θ / 17 / (8 * A * (1 + M 2))) by positivity)
  have evK : ∀ᶠ n : ℕ in atTop, max 256 A ≤ (n : ℝ) ^ (ρ / 2) :=
    ((tendsto_rpow_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hL f D hf hD ρ hρ, chain hf hD hg hM (half_pos hρ) hθ, ev3, ev4, evK,
    eventually_gt_atTop 0] with n hL hchain ev3 ev4 evK hn ι I φ s a b hd hB hpart hsum
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := hf.prob_samples n
  have hT := scal_pos hn
  have hTn : scal n ≤ n := by
    calc scal n ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have K2 : (n : ℝ) ^ (ρ / 2) ≤ (n : ℝ) ^ ρ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hK256 : 256 ≤ (n : ℝ) ^ ρ := ((le_max_left _ _).trans evK).trans K2
  set σ : ι → ℝ := fun i => esize n (φ i) (8 * s i) (a i) (b i) with hσ
  set q := (n : ℝ) ^ (-(7 / 8 * ρ)) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos hn' _
  have E (i) (hi : i ∈ I) := (hB i hi).ends hn hK256
  have hσ0 (i) (hi : i ∈ I) : 0 < σ i := by linarith [(E i hi).2.2.2.1]
  have q1 : 8 * q ≤ 1 := by linarith [ev4.trans (min_le_left _ _)]
  have q2 : (1 + M 2) * (8 * q * A) ≤ θ / 17 := by
    have := ev4.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have card : (I.card : ℝ) ≤ min (θ / 17) 1 * scal n := by
    have h1 : (I.card : ℝ) * (n : ℝ) ^ ρ ≤ A * scal n := by
      refine le_trans ?_ hsum
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => (E i hi).2.2.2.1
    have p : 0 < (n : ℝ) ^ ρ := by linarith
    rw [Real.rpow_neg hn'.le, inv_le_iff_one_le_mul₀ p, div_mul_eq_mul_div, le_div_iff₀ hA] at ev3
    refine le_of_mul_le_mul_right ?_ p
    calc _ ≤ A * scal n := h1
      _ ≤ (min (θ / 17) 1 * (n : ℝ) ^ ρ) * scal n := by gcongr; linarith
      _ = _ := by ring
  have cardn : I.card ≤ n := by
    have : (I.card : ℝ) ≤ n := by
      refine card.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le).trans ?_)
      rwa [one_mul]
    exact_mod_cast this
  -- the sums of the squares
  have sq {σ' : ι → ℝ} (h0 : ∀ i ∈ I, 0 < σ' i) (h : ∀ i ∈ I, σ' i ≤ σ i) :
      ∑ i ∈ I, σ' i ^ 2 ≤ (n : ℝ) ^ (-(ρ / 2)) * scal n ^ 2 := by
    refine (sq_sum_le (q := (n : ℝ) ^ (-ρ)) h0 (fun i hi => (h i hi).trans (hpart i hi))
      (by positivity) ((Finset.sum_le_sum h).trans hsum)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc _ ≤ (n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-ρ) := by
          gcongr; exact (le_max_right _ _).trans evK
      _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
  have hex (i) : ∃ Z Y : Batch → ℝ, ∃ Bad : Set (Fin n → ℝ), i ∈ I →
      Link f D n M (a i) (b i) (σ i) Z ∧ Loc f n M (a i) (b i) (8 * q * σ i) Y ∧
        (samples f n).real Bad ≤ (n : ℝ) ^ (-4 : ℝ) ∧ ∀ᵐ X ∂samples f n, X ∉ Bad →
          (∀ t, Gap.IsBest f D X t → ∃ z ∈ t, z.1 ∈ Icc (a i) (b i)) ∧
          ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1) → Swap f D g X (a i) (b i) (6 * Y (draw n X)) := by
    by_cases hi : i ∈ I
    · obtain ⟨Z, Y, Bad, h⟩ := hL _ _ _ _ (hB i hi)
      exact ⟨Z, Y, Bad, fun _ => h⟩
    · exact ⟨0, 0, ∅, fun h => absurd h hi⟩
  choose Z Y Bad hZ using hex
  have hBad : (samples f n).real (⋃ i ∈ I, Bad i) ≤ (n : ℝ) ^ (-3 : ℝ) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i hi =>
      (hZ i hi).2.2.1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_one_add' hn'.le (by norm_num)]; norm_num
  have h32 : (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  refine (hchain _ hT ι I a b σ (fun i => 8 * q * σ i) Z Y (⋃ i ∈ I, Bad i) hd (fun i hi => (hZ i hi).1)
    (fun i hi => (hZ i hi).2.1) cardn (card.trans (by gcongr; exact min_le_left _ _))
    (sq hσ0 fun i _ => le_rfl) (sq (fun i hi => (hZ i hi).2.1.pos) fun i hi =>
      mul_le_of_le_one_left (hσ0 i hi).le q1) ?_ ?_).imp fun c hc => hc.trans (by linarith)
  · rw [← Finset.mul_sum]
    calc _ ≤ (1 + M 2) * (8 * q * (A * scal n)) := by gcongr
      _ = (1 + M 2) * (8 * q * A) * scal n := by ring
      _ ≤ _ := by gcongr
  · have : ∀ᵐ X ∂samples f n, ∀ i ∈ I, X ∉ Bad i →
        Swap f D g X (a i) (b i) (6 * Y i (draw n X)) := by
      rw [Finset.eventually_all]
      exact fun i hi => (hZ i hi).2.2.2.mono fun X h h' => (h h').2 g hg
    filter_upwards [this] with X h hX i hi
    simp only [mem_iUnion, not_exists] at hX
    exact h i hi (hX i hi)

end TameBins.Sure
