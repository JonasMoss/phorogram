module

public import TameBins.SureBlocks
import Mathlib.Tactic

/-!
# Many blocks of any kind

`chain`: blocks with local bounds `Z i` for the number of bins and local errors `Y i`. If all blocks have
the exchange property `Swap` off a rare event, and the sizes are small against `T`, then the sums over
the blocks have a centre. Neither the scale `T` nor the kind of the blocks matters.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw poissonSample)
open OracleCount.CLT (countField countField_mono)

variable {f : ℝ → ℝ} {D : Set ℝ} {g : ℕ → ℝ}

/-- A local variable of the size `s` for the data in `[a,b)`. -/
structure Loc (f : ℝ → ℝ) (n : ℕ) (M : ℕ → ℝ) (a b s : ℝ) (Z : Batch → ℝ) : Prop where
  meas : Measurable[countField (Ico a b)] Z
  nonneg : ∀ w, 0 ≤ Z w
  pos : 0 < s
  mom : Mom f n Z M s

/-- A block with a bound `Z` for the numbers of bins of its best parts. -/
structure Link (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (M : ℕ → ℝ) (a b s : ℝ) (Z : Batch → ℝ) : Prop where
  lt : a < b
  sub : Icc a b ⊆ D
  cont : ContinuousOn f (Icc a b)
  loc : Loc f n M a b s Z
  dom : ∀ F, Continuous F → (∀ x ∈ Icc a b, f x = F x) → ∀ w, Dominates Z F n a b w

theorem Loc.mono {n : ℕ} {M M' : ℕ → ℝ} {a b a' b' s s' : ℝ} {Z : Batch → ℝ} (h : Loc f n M a b s Z)
    (hM : ∀ k, M k ≤ M' k) (hM0 : ∀ k, 0 ≤ M' k) (ha : a' ≤ a) (hb : b ≤ b') (hs : s ≤ s') :
    Loc f n M' a' b' s' Z :=
  ⟨h.meas.mono (countField_mono (Ico_subset_Ico ha hb)) le_rfl, h.nonneg, h.pos.trans_le hs,
    fun k hk => ⟨(h.mom k hk).1, (h.mom k hk).2.trans (by
      have := h.pos; have := hM0 k; have := hM k; gcongr)⟩⟩

/-- **Two local variables together.** -/
theorem Loc.add {n : ℕ} {M : ℕ → ℝ} {a b s s' : ℝ} {Y Y' : Batch → ℝ} (hM : ∀ k, 0 ≤ M k)
    (h : Loc f n M a b s Y) (h' : Loc f n M a b s' Y') :
    Loc f n (fun k => 2 ^ k * M k) a b (s + s') (fun w => Y w + Y' w) := by
  have hm : Measurable[countField (Ico a b)] (fun w => Y w + Y' w) := h.meas.add h'.meas
  refine ⟨hm, fun w => add_nonneg (h.nonneg w) (h'.nonneg w), add_pos h.pos h'.pos, fun k hk => ?_⟩
  obtain ⟨i1, l1⟩ := h.mom k hk
  obtain ⟨i2, l2⟩ := h'.mom k hk
  have p1 := h.pos
  have p2 := h'.pos
  have h3 (w) : (Y w + Y' w) ^ k ≤ 2 ^ (k - 1) * (Y w ^ k + Y' w ^ k) :=
    add_pow_le (h.nonneg w) (h'.nonneg w) k
  have i3 := (i1.add i2).const_mul ((2 : ℝ) ^ (k - 1))
  have h4 : Integrable (fun w => (Y w + Y' w) ^ k) (poissonSample (law f) n) := by
    refine i3.mono' ((field_meas hm).pow_const k).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (h.nonneg w) (h'.nonneg w)) k)]
    exact h3 w
  refine ⟨h4, (integral_mono h4 i3 h3).trans ?_⟩
  have e : ∫ w, 2 ^ (k - 1) * (Y w ^ k + Y' w ^ k) ∂poissonSample (law f) n =
      2 ^ (k - 1) * (∫ w, Y w ^ k ∂poissonSample (law f) n +
        ∫ w, Y' w ^ k ∂poissonSample (law f) n) := by
    rw [integral_const_mul]
    congr 1
    exact integral_add i1 i2
  refine e.trans_le ?_
  have := hM k
  have h5 : s ^ k + s' ^ k ≤ (s + s') ^ k := pow_add_pow_le p1.le p2.le (by omega)
  have h6 : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (by omega)
  have h7 : 0 ≤ ∫ w, Y w ^ k ∂poissonSample (law f) n + ∫ w, Y' w ^ k ∂poissonSample (law f) n :=
    add_nonneg (integral_nonneg fun w => pow_nonneg (h.nonneg w) k)
      (integral_nonneg fun w => pow_nonneg (h'.nonneg w) k)
  calc _ ≤ 2 ^ k * (M k * s ^ k + M k * s' ^ k) := by gcongr
    _ = 2 ^ k * M k * (s ^ k + s' ^ k) := by ring
    _ ≤ _ := by gcongr

/-- **Many blocks of any kind.** -/
theorem chain (hf : Density f) (hD : IsDomain f D) (hg : ∀ k, |g k| ≤ 1) {M : ℕ → ℝ}
    (hM : ∀ k, 0 ≤ M k) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      ∀ (ι : Type) (I : Finset ι) (a b s s' : ι → ℝ) (Z Y : ι → Batch → ℝ) (Bad : Set (Fin n → ℝ)),
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
        (∀ i ∈ I, Link f D n M (a i) (b i) (s i) (Z i)) →
        (∀ i ∈ I, Loc f n M (a i) (b i) (s' i) (Y i)) → I.card ≤ n → (I.card : ℝ) ≤ θ / 17 * T →
        ∑ i ∈ I, s i ^ 2 ≤ (n : ℝ) ^ (-ρ) * T ^ 2 → ∑ i ∈ I, s' i ^ 2 ≤ (n : ℝ) ^ (-ρ) * T ^ 2 →
        (1 + M 2) * ∑ i ∈ I, s' i ≤ θ / 17 * T →
        (∀ᵐ X ∂samples f n, X ∉ Bad →
          ∀ i ∈ I, Swap f D g X (a i) (b i) (6 * Y i (draw n X))) →
        ∃ c, (samples f n).real {X | ¬Central f D g (⋃ i ∈ I, Ico (a i) (b i)) c (θ * T) X} ≤
          (samples f n).real Bad + (n : ℝ) ^ (-2 : ℝ) := by
  classical
  set θ₁ := θ / 17 with hθ₁
  have hθ1 : 0 < θ₁ := by positivity
  have ev1 := sum_dev_sq hf (a := fun k => 2 ^ k * M k) (fun k => by have := hM k; positivity) hρ
    one_pos hθ1
  have ev2 := sum_dev_sq hf hM hρ one_pos hθ1
  filter_upwards [ev1, ev2, eventually_ge_atTop 3] with n ev1 ev2 hn5 T hT ι I a b s s' Z Y Bad hd hL
    hY cardn card hs hs' hsum hswap
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := hf.prob_samples n
  have hFex (i) : ∃ F : ℝ → ℝ, i ∈ I → Continuous F ∧ ∀ x ∈ Icc (a i) (b i), f x = F x := by
    by_cases hi : i ∈ I
    · obtain ⟨F, hF⟩ := Envelope.exists_ext (hL i hi).lt (hL i hi).cont
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose F hF using hFex
  have tm (i) (hi : i ∈ I) : Measurable[countField (Ico (a i) (b i))]
        (fun w => top g (F i) n (a i) (b i) (Z i) w + Z i w) ∧
      (∀ w, 0 ≤ top g (F i) n (a i) (b i) (Z i) w + Z i w) ∧
      Mom f n (fun w => top g (F i) n (a i) (b i) (Z i) w + Z i w) (fun k => 2 ^ k * M k) (s i) :=
    top_mom hg hn (hL i hi).lt (hF i hi).1 (hL i hi).loc.meas
      ((hL i hi).dom _ (hF i hi).1 (hF i hi).2) (hL i hi).loc.mom
  rw [← one_mul ((n : ℝ) ^ (-ρ))] at hs hs'
  obtain ⟨c₁, -, p1⟩ := ev1 _ hT ι I (fun i => Ico (a i) (b i))
    (fun i w => top g (F i) n (a i) (b i) (Z i) w + Z i w) s hd (fun i hi => (tm i hi).1)
    (fun i hi => (tm i hi).2.1) (fun i hi => (hL i hi).loc.pos) (fun i hi => (tm i hi).2.2) cardn hs
  obtain ⟨c₂, -, p2⟩ := ev2 _ hT ι I (fun i => Ico (a i) (b i)) Z s hd (fun i hi => (hL i hi).loc.meas)
    (fun i hi => (hL i hi).loc.nonneg) (fun i hi => (hL i hi).loc.pos)
    (fun i hi => (hL i hi).loc.mom) cardn hs
  obtain ⟨c₃, d3, p3⟩ := ev2 _ hT ι I (fun i => Ico (a i) (b i)) Y s' hd (fun i hi => (hY i hi).meas)
    (fun i hi => (hY i hi).nonneg) (fun i hi => (hY i hi).pos) (fun i hi => (hY i hi).mom) cardn hs'
  have d3' := d3.trans hsum
  refine ⟨c₁ - c₂, ?_⟩
  set S₁ := {X : Fin n → ℝ | θ₁ * T ≤
    |∑ i ∈ I, (top g (F i) n (a i) (b i) (Z i) (draw n X) + Z i (draw n X)) - c₁|}
  set S₂ := {X : Fin n → ℝ | θ₁ * T ≤ |∑ i ∈ I, Z i (draw n X) - c₂|}
  set S₃ := {X : Fin n → ℝ | θ₁ * T ≤ |∑ i ∈ I, Y i (draw n X) - c₃|}
  have hsub : ∀ᵐ X ∂samples f n,
      X ∈ {X | ¬Central f D g (⋃ i ∈ I, Ico (a i) (b i)) (c₁ - c₂) (θ * T) X} →
        X ∈ (S₁ ∪ S₂) ∪ (S₃ ∪ Bad) := by
    have hne : ∀ᵐ X ∂samples f n, ∀ i ∈ I, ∀ k, X k ≠ a i ∧ X k ≠ b i := by
      rw [Finset.eventually_all]
      intro i _
      filter_upwards [Envelope.ae_ne hf n (a i), Envelope.ae_ne hf n (b i)] with X h1 h2 k
      exact ⟨h1 k, h2 k⟩
    filter_upwards [hne, ae_injective f n, hswap] with X hne hX hsw hXc
    by_contra hXB
    refine hXc fun y hy => ?_
    simp only [mem_union, not_or, S₁, S₂, S₃, mem_ofPred_eq, not_le, abs_lt] at hXB
    obtain ⟨⟨⟨u1, u2⟩, u3, u4⟩, ⟨u5, u6⟩, u7⟩ := hXB
    have key := glue (I := I) (a := a) (b := b) (R := (⋃ i ∈ I, Ico (a i) (b i))ᶜ) (F := F) (Z := Z)
      (E := fun i => 6 * Y i (draw n X) + 1) (y := y) hg hf hD.closed hn hX hd
      (fun k => by
        by_cases hk : X k ∈ ⋃ i ∈ I, Ico (a i) (b i)
        · simp only [mem_iUnion, exists_prop] at hk; exact .inr hk
        · exact .inl hk) (fun i hi => ⟨(hL i hi).lt, (hL i hi).sub, ⟨_, hsw u7 i hi, le_rfl⟩,
          (hF i hi).1, (hF i hi).2, (hL i hi).dom _ (hF i hi).1 (hF i hi).2 _⟩)
      (fun i hi k => hne i hi k) hy
    have es : ∑ i ∈ I, (6 * Y i (draw n X) + 1) = 6 * ∑ i ∈ I, Y i (draw n X) + I.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    rw [es] at key
    rw [Finset.sum_add_distrib] at u1 u2
    have e : θ * T = 17 * (θ₁ * T) := by rw [hθ₁]; ring
    refine ⟨fun c' hc' => ?_, fun hb => ?_⟩
    · have := key.1 c' hc'
      rw [e]; linarith
    · obtain ⟨c', hc', h1⟩ := key.2 hb
      exact ⟨c', hc', by rw [e]; linarith⟩
  refine (real_mono_ae hsub).trans ((measureReal_union_le _ _).trans ?_)
  have r2 : 3 * (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := by
    have : (n : ℝ) ^ (-2 : ℝ) = n * (n : ℝ) ^ (-3 : ℝ) := by
      rw [← Real.rpow_one_add' hn'.le (by norm_num)]; norm_num
    rw [this]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn5
    gcongr
  have r4 := measureReal_union_le (μ := samples f n) S₁ S₂
  have r5 := measureReal_union_le (μ := samples f n) S₃ Bad
  linarith

end TameBins.Sure
