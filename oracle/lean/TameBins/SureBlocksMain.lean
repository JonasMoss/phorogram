module

public import TameBins.SureBlocks
import Mathlib.Tactic

/-!
# Many blocks: the theorem

`blocks`: for a set of disjoint blocks there is a number `c` such that `Central` holds, off an event
with probability at most `n ^ (-2)`. The number `c` depends on the blocks, on `n` and on the weight.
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

/-- **Many blocks.** -/
theorem blocks (hf : Density f) (hD : IsDomain f D) (hg : ∀ k, |g k| ≤ 1) {ρ A θ : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) (I : Finset ι) (φ s a b : ι → ℝ),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
      (∀ i ∈ I, Blk f n ρ (φ i) (s i) (a i) (b i)) →
      ∑ i ∈ I, esize n (φ i) (8 * s i) (a i) (b i) ≤ A * scal n →
      ∃ c, (samples f n).real
        {X | ¬Central f D g (⋃ i ∈ I, Ico (a i) (b i)) c (θ * scal n) X} ≤ (n : ℝ) ^ (-2 : ℝ) := by
  classical
  obtain ⟨M, hM, hE⟩ := env
  obtain ⟨C₁, κ, K₁, hC₁, hκ, H₁⟩ := Zone.side Long.noLongBin Zone.zoneCuts
  set θ₁ := θ / 21 with hθ₁
  have hθ1 : 0 < θ₁ := by positivity
  have ev1 := sum_dev hf (a := fun k => 2 ^ k * M k) (fun k => by have := hM k; positivity) hρ hA hθ1
  have ev2 := sum_dev hf hM hρ hA hθ1
  have evK : ∀ᶠ n : ℕ in atTop, max 256 K₁ ≤ (n : ℝ) ^ ρ :=
    ((tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have ev3 := pow_small hρ (show 0 < min θ₁ 1 / A by positivity)
  have hM2 := hM 2
  have ev4 := pow_small (show 0 < 7 / 8 * ρ by positivity)
    (show 0 < min (1 / 4) (θ₁ / (4 * A * (1 + M 2))) by positivity)
  have ev5 := exp_small hκ (show 0 < ρ / 16 by positivity) (2 * C₁) 5 one_pos
  filter_upwards [H₁, ev1, ev2, evK, ev3, ev4, ev5, eventually_ge_atTop 5] with n H₁ ev1 ev2 evK ev3
    ev4 ev5 hn5 ι I φ s a b hd hB hsum
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have := hf.prob_samples n
  have hT := scal_pos hn
  have hTn : scal n ≤ n := by
    calc scal n ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hK256 : 256 ≤ (n : ℝ) ^ ρ := (le_max_left _ _).trans evK
  have hK₁ : K₁ ≤ (n : ℝ) ^ ρ := (le_max_right _ _).trans evK
  set h : ι → ℝ := fun i => few n (φ i) (s i) (a i) (b i) * unit n (φ i) (s i) with hh
  have E (i) (hi : i ∈ I) := (hB i hi).ends hn hK256
  set σ : ι → ℝ := fun i => esize n (φ i) (8 * s i) (a i) (b i) with hσ
  have hσ0 (i) (hi : i ∈ I) : 0 < σ i := by linarith [(E i hi).2.2.2.1]
  -- the target and the envelopes
  have hFex (i) : ∃ F : ℝ → ℝ, i ∈ I → Continuous F ∧ ∀ x ∈ Icc (a i) (b i), f x = F x := by
    by_cases hi : i ∈ I
    · obtain ⟨F, hF⟩ := Envelope.exists_ext (hB i hi).zone.lt (hB i hi).zone.cont
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose F hF using hFex
  have hZex (i) : ∃ Z : Batch → ℝ, i ∈ I → IsEnv f n (a i) (b i) Z ∧ Mom f n Z M (σ i) := by
    by_cases hi : i ∈ I
    · obtain ⟨Z, hZ⟩ := zone_env hE hf hn (hB i hi).zone le_rfl (hB i hi).zone.lt le_rfl (E i hi).2.2.1
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Z hZ using hZex
  set σ₁ : ι → ℝ := fun i => esize n (φ i) (8 * s i) (a i) (a i + 3 * h i) with hσ₁
  set σ₂ : ι → ℝ := fun i => esize n (φ i) (8 * s i) (b i - 3 * h i) (b i - 3 * h i + 3 * h i)
    with hσ₂
  have hY1ex (i) : ∃ Z : Batch → ℝ, i ∈ I → IsEnv f n (a i) (a i + 3 * h i) Z ∧
      Mom f n Z M (σ₁ i) := by
    by_cases hi : i ∈ I
    · have h1 := (E i hi).1
      obtain ⟨Z, hZ⟩ := zone_env hE hf hn (hB i hi).zone le_rfl (β := a i + 3 * h i)
        (by simp only [hh]; linarith) (by simp only [hh]; linarith) ((E i hi).2.1 (a i)).1
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Y₁ hY₁ using hY1ex
  have hY2ex (i) : ∃ Z : Batch → ℝ, i ∈ I → IsEnv f n (b i - 3 * h i) (b i - 3 * h i + 3 * h i) Z ∧
      Mom f n Z M (σ₂ i) := by
    by_cases hi : i ∈ I
    · have h1 := (E i hi).1
      obtain ⟨Z, hZ⟩ := zone_env hE hf hn (hB i hi).zone (α := b i - 3 * h i)
        (β := b i - 3 * h i + 3 * h i) (by simp only [hh]; linarith) (by simp only [hh]; linarith)
        (by linarith) ((E i hi).2.1 (b i - 3 * h i)).1
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Y₂ hY₂ using hY2ex
  -- the sizes of the ends
  set q := (n : ℝ) ^ (-(7 / 8 * ρ)) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos hn' _
  have eq : ((n : ℝ) ^ ρ) ^ (-(7 / 8) : ℝ) = q := by
    rw [← Real.rpow_mul hn'.le, hq]; congr 1; ring
  have q1 : 4 * q ≤ 1 := by linarith [ev4.trans (min_le_left _ _)]
  have q2 : (1 + M 2) * (4 * q * A) ≤ θ₁ := by
    have := ev4.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have small (σ' : ι → ℝ) (h' : ∀ i ∈ I, σ' i ≤ 4 * q * σ i) :
      (∀ i ∈ I, σ' i ≤ (n : ℝ) ^ (-ρ) * scal n) ∧ ∑ i ∈ I, σ' i ≤ 4 * q * A * scal n ∧
        ∑ i ∈ I, σ' i ≤ A * scal n := by
    have h1 : ∑ i ∈ I, σ' i ≤ 4 * q * A * scal n := by
      refine (Finset.sum_le_sum h').trans ?_
      rw [← Finset.mul_sum, mul_assoc (4 * q)]
      gcongr
    refine ⟨fun i hi => (h' i hi).trans ?_, h1, h1.trans ?_⟩
    · refine le_trans ?_ (hB i hi).part
      exact mul_le_of_le_one_left (hσ0 i hi).le q1
    · have : 0 ≤ A * scal n := by positivity
      nlinarith
  have hs1 := small σ₁ fun i hi => by rw [← eq]; exact ((E i hi).2.1 (a i)).2
  have hs2 := small σ₂ fun i hi => by rw [← eq]; exact ((E i hi).2.1 (b i - 3 * h i)).2
  have pos {α β S φ : ℝ} (h1 : 1 ≤ (1 + units n φ S α β) * (n * φ * (β - α))) :
      0 < esize n φ S α β := Real.sqrt_pos.2 (by linarith)
  -- the number of blocks
  have card : (I.card : ℝ) ≤ min θ₁ 1 * scal n := by
    have h1 : (I.card : ℝ) * (n : ℝ) ^ ρ ≤ A * scal n := by
      refine le_trans ?_ hsum
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => (E i hi).2.2.2.1
    have p : 0 < (n : ℝ) ^ ρ := by linarith
    rw [Real.rpow_neg hn'.le, inv_le_iff_one_le_mul₀ p, div_mul_eq_mul_div, le_div_iff₀ hA] at ev3
    refine le_of_mul_le_mul_right ?_ p
    calc _ ≤ A * scal n := h1
      _ ≤ (min θ₁ 1 * (n : ℝ) ^ ρ) * scal n := by gcongr; linarith
      _ = _ := by ring
  have cardn : I.card ≤ n := by
    have : (I.card : ℝ) ≤ n := by
      refine card.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le).trans ?_)
      rwa [one_mul]
    exact_mod_cast this
  -- the four sums
  have T (i) (hi : i ∈ I) := top_mom (g := g) hg hn (hB i hi).zone.lt (hF i hi).1 (hF i hi).2
    (hZ i hi).1 (hZ i hi).2
  obtain ⟨c₁, -, p1⟩ := ev1 _ hT ι I (fun i => Ico (a i) (b i))
    (fun i w => top g (F i) n (a i) (b i) (Z i) w + Z i w) σ hd (fun i hi => (T i hi).1)
    (fun i hi => (T i hi).2.1) hσ0 (fun i hi => (T i hi).2.2) cardn (fun i hi => (hB i hi).part) hsum
  obtain ⟨c₂, -, p2⟩ := ev2 _ hT ι I (fun i => Ico (a i) (b i)) Z σ hd (fun i hi => (hZ i hi).1.meas)
    (fun i hi => (hZ i hi).1.nonneg) hσ0 (fun i hi => (hZ i hi).2) cardn (fun i hi => (hB i hi).part)
    hsum
  have sub1 (i) (hi : i ∈ I) : Ico (a i) (a i + 3 * h i) ⊆ Ico (a i) (b i) :=
    Ico_subset_Ico_right (by have := (E i hi).1; simp only [hh]; linarith)
  have sub2 (i) (hi : i ∈ I) : Ico (b i - 3 * h i) (b i - 3 * h i + 3 * h i) ⊆ Ico (a i) (b i) :=
    Ico_subset_Ico (by have := (E i hi).1; simp only [hh]; linarith) (by linarith)
  obtain ⟨c₃, d3, p3⟩ := ev2 _ hT ι I (fun i => Ico (a i) (a i + 3 * h i)) Y₁ σ₁
    (fun i hi j hj hij => (hd i hi j hj hij).mono (sub1 i hi) (sub1 j hj))
    (fun i hi => (hY₁ i hi).1.meas) (fun i hi => (hY₁ i hi).1.nonneg)
    (fun i hi => pos ((E i hi).2.1 (a i)).1) (fun i hi => (hY₁ i hi).2) cardn hs1.1 hs1.2.2
  obtain ⟨c₄, d4, p4⟩ := ev2 _ hT ι I (fun i => Ico (b i - 3 * h i) (b i - 3 * h i + 3 * h i)) Y₂ σ₂
    (fun i hi j hj hij => (hd i hi j hj hij).mono (sub2 i hi) (sub2 j hj))
    (fun i hi => (hY₂ i hi).1.meas) (fun i hi => (hY₂ i hi).1.nonneg)
    (fun i hi => pos ((E i hi).2.1 (b i - 3 * h i)).1) (fun i hi => (hY₂ i hi).2) cardn hs2.1 hs2.2.2
  have cs {c : ℝ} {σ' : ι → ℝ} (h1 : c ≤ (1 + M 2) * ∑ i ∈ I, σ' i)
      (h2 : ∑ i ∈ I, σ' i ≤ 4 * q * A * scal n) : c ≤ θ₁ * scal n := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    calc _ = (1 + M 2) * (4 * q * A) * scal n := by ring
      _ ≤ _ := by gcongr
  have d3' := cs d3 hs1.2.1
  have d4' := cs d4 hs2.2.1
  -- the events at the ends of the blocks
  have hBad (i) : ∃ Bad : Set (Fin n → ℝ), i ∈ I →
      (samples f n).real Bad ≤ (n : ℝ) ^ (-4 : ℝ) ∧ ∀ X ∉ Bad, ∀ D : Set ℝ, D.OrdConnected →
        Icc (a i) (b i) ⊆ D →
        ((∃ τ, Gap.Cuts f D X (a i) (b i) (a i + h i) (a i + 2 * h i) τ) ∧
          ∀ t, Gap.IsBest f D X t →
            Long.Hits (a i) (a i + h i) t ∧ Long.Hits (a i + 2 * h i) (a i + 3 * h i) t) ∧
        (∃ τ, Gap.Cuts f D X (a i) (b i) (b i - 3 * h i + h i) (b i - 3 * h i + 2 * h i) τ) ∧
          ∀ t, Gap.IsBest f D X t → Long.Hits (b i - 3 * h i) (b i - 3 * h i + h i) t ∧
            Long.Hits (b i - 3 * h i + 2 * h i) (b i - 3 * h i + 3 * h i) t := by
    by_cases hi : i ∈ I
    swap; · exact ⟨∅, fun h => absurd h hi⟩
    have h1 := (E i hi).1
    have hB' := hB i hi
    obtain ⟨B₁, -, a2, a3⟩ := H₁ f _ _ _ _ hf hB'.zone hB'.mass (hK₁.trans hB'.many) (a i) (h i)
      rfl le_rfl (by simp only [hh]; linarith)
    obtain ⟨B₂, -, b2, b3⟩ := H₁ f _ _ _ _ hf hB'.zone hB'.mass (hK₁.trans hB'.many)
      (b i - 3 * h i) (h i) rfl (by simp only [hh]; linarith) (by linarith)
    refine ⟨B₁ ∪ B₂, fun _ => ⟨?_, fun X hX D hD hI => ?_⟩⟩
    · refine (measureReal_union_le _ _).trans ((add_le_add a2 b2).trans ?_)
      have h2 : (n : ℝ) ^ (ρ / 16) ≤ √(few n (φ i) (s i) (a i) (b i)) := by
        have h3 := (E i hi).2.2.2.2
        rw [← Real.rpow_mul hn'.le] at h3
        rw [Real.sqrt_eq_rpow]
        calc _ = ((n : ℝ) ^ (ρ * (1 / 8))) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hn'.le]; congr 1; ring
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      have h4 : Real.exp (-(κ * √(few n (φ i) (s i) (a i) (b i)))) ≤
          Real.exp (-(κ * (n : ℝ) ^ (ρ / 16))) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2 hκ.le))
      have h5 : (n : ℝ) = (n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hn']; norm_num
      have h6 : 0 < (n : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hn' _
      calc _ = 2 * C₁ * logs n (φ i) (s i) * Real.exp (-(κ * √(few n (φ i) (s i) (a i) (b i)))) := by
            ring
        _ ≤ 2 * C₁ * n * Real.exp (-(κ * (n : ℝ) ^ (ρ / 16))) := by
            gcongr
            exact hB'.log
        _ = 2 * C₁ * (n : ℝ) ^ (5 : ℝ) * Real.exp (-(κ * (n : ℝ) ^ (ρ / 16))) *
            (n : ℝ) ^ (-4 : ℝ) := by
          linear_combination (2 * C₁ * Real.exp (-(κ * (n : ℝ) ^ (ρ / 16)))) * h5
        _ ≤ 1 * (n : ℝ) ^ (-4 : ℝ) := by gcongr
        _ = _ := one_mul _
    · simp only [mem_union, not_or] at hX
      exact ⟨a3 X hX.1 D hD hI, b3 X hX.2 D hD hI⟩
  choose Bad hBad using hBad
  refine ⟨c₁ - c₂, ?_⟩
  set S₁ := {X : Fin n → ℝ | θ₁ * scal n ≤
    |∑ i ∈ I, (top g (F i) n (a i) (b i) (Z i) (draw n X) + Z i (draw n X)) - c₁|}
  set S₂ := {X : Fin n → ℝ | θ₁ * scal n ≤ |∑ i ∈ I, Z i (draw n X) - c₂|}
  set S₃ := {X : Fin n → ℝ | θ₁ * scal n ≤ |∑ i ∈ I, Y₁ i (draw n X) - c₃|}
  set S₄ := {X : Fin n → ℝ | θ₁ * scal n ≤ |∑ i ∈ I, Y₂ i (draw n X) - c₄|}
  have hsub : ∀ᵐ X ∂samples f n,
      X ∈ {X | ¬Central f D g (⋃ i ∈ I, Ico (a i) (b i)) (c₁ - c₂) (θ * scal n) X} →
        X ∈ (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) ∪ ⋃ i ∈ I, Bad i := by
    have hne : ∀ᵐ X ∂samples f n, ∀ i ∈ I, ∀ k, X k ≠ a i ∧ X k ≠ b i ∧ X k ≠ a i + 3 * h i ∧
        X k ≠ b i - 3 * h i := by
      rw [Finset.eventually_all]
      intro i _
      filter_upwards [Envelope.ae_ne hf n (a i), Envelope.ae_ne hf n (b i),
        Envelope.ae_ne hf n (a i + 3 * h i), Envelope.ae_ne hf n (b i - 3 * h i)] with X h1 h2 h3 h4 k
      exact ⟨h1 k, h2 k, h3 k, h4 k⟩
    filter_upwards [hne, ae_injective f n] with X hne hX hXc
    by_contra hXB
    refine hXc fun y hy => ?_
    simp only [mem_union, mem_iUnion, not_or, not_exists, S₁, S₂, S₃, S₄, mem_ofPred_eq, not_le,
      abs_lt] at hXB
    obtain ⟨⟨⟨u1, u2⟩, u3, u4⟩, u5⟩ := hXB
    have key := glue (I := I) (a := a) (b := b) (R := (⋃ i ∈ I, Ico (a i) (b i))ᶜ) (F := F) (Z := Z)
      (E := fun i => 4 * (Y₁ i (draw n X) + Y₂ i (draw n X)) + 1) (y := y) hg hf hD.closed hn hX hd
      (fun k => by
        by_cases hk : X k ∈ ⋃ i ∈ I, Ico (a i) (b i)
        · simp only [mem_iUnion, exists_prop] at hk; exact .inr hk
        · exact .inl hk) (fun i hi => ⟨(hB i hi).zone.lt, ⟨_, _, _, _, setting_of hf hD hn hX
          (hB i hi).zone (h := h i) (E i hi).1.1 (E i hi).1.2 ((hY₁ i hi).1.sample X hX
            (fun k => (hne i hi k).1) fun k => (hne i hi k).2.2.1) ?_
          (fun D hD hI => ((hBad i hi).2 X (u5 i hi) D hD hI).1)
          fun D hD hI => ((hBad i hi).2 X (u5 i hi) D hD hI).2, le_rfl⟩, (hF i hi).1, (hF i hi).2,
          (hZ i hi).1.dom _ (hF i hi).1 (hF i hi).2 _⟩)
      (fun i hi k => ⟨(hne i hi k).1, (hne i hi k).2.1⟩) hy
    · have es : ∑ i ∈ I, (4 * (Y₁ i (draw n X) + Y₂ i (draw n X)) + 1) =
          4 * (∑ i ∈ I, Y₁ i (draw n X) + ∑ i ∈ I, Y₂ i (draw n X)) + I.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; simp
      rw [es] at key
      rw [Finset.sum_add_distrib] at u1
      have hc2 := card.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le)
      have e : θ * scal n = 21 * (θ₁ * scal n) := by rw [hθ₁]; ring
      refine ⟨fun c' hc' => ?_, fun hb => ?_⟩
      · have := key.1 c' hc'
        rw [e]; linarith [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2]
      · obtain ⟨c', hc', h1⟩ := key.2 hb
        refine ⟨c', hc', ?_⟩
        rw [e]; linarith [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2]
    · have := (hY₂ i hi).1.sample X hX (fun k => (hne i hi k).2.2.2)
        (fun k => by rw [sub_add_cancel]; exact (hne i hi k).2.1)
      rwa [sub_add_cancel] at this
  refine (real_mono_ae hsub).trans ((measureReal_union_le _ _).trans ?_)
  have r1 : (samples f n).real (⋃ i ∈ I, Bad i) ≤ (n : ℝ) ^ (-3 : ℝ) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i hi =>
      (hBad i hi).1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_one_add' hn'.le (by norm_num)]; norm_num
  have r2 : 5 * (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := by
    have : (n : ℝ) ^ (-2 : ℝ) = n * (n : ℝ) ^ (-3 : ℝ) := by
      rw [← Real.rpow_one_add' hn'.le (by norm_num)]; norm_num
    rw [this]
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    gcongr
  have r3 := measureReal_union_le (μ := samples f n) (S₁ ∪ S₂) (S₃ ∪ S₄)
  have r4 := measureReal_union_le (μ := samples f n) S₁ S₂
  have r5 := measureReal_union_le (μ := samples f n) S₃ S₄
  linarith

end TameBins.Sure
