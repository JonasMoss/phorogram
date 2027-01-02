module

public import RegularSecond.Gap.Rare

/-! # Gaps of maxima of quadratic Gaussian forms

Lemma 1 of `oracle/notes/regular-exact.md`, with discrete times in place of Fubini. The means are
arbitrary and dependence is allowed, as long as no two forms are close in variance. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Maxima

variable {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ} {q : ℝ}

/-- If the flow takes E into S at the times Δ,...,KΔ and never back into E, then E has at most
$e^8/K$ times the probability of S. -/
theorem push_count {T : ℝ → (κ → ℝ) → κ → ℝ} (hT : IsFlow A q T) {E S : Set (κ → ℝ)}
    (hE : MeasurableSet E) (_hS : MeasurableSet S) {x Δ : ℝ} (hΔ : 0 ≤ Δ) (hx : 0 ≤ x) {K : ℕ}
    (h1 : K * Δ ≤ 1) (h4 : K * Δ * x ≤ 4) (hb : ∀ w ∈ E, gForm A 0 w ≤ x ∧ nrm (A *ᵥ w) ^ 2 ≤ 2)
    (hin : ∀ k ∈ Finset.Icc 1 K, ∀ w ∈ E, T (k * Δ) w ∈ S)
    (hout : ∀ k ∈ Finset.Icc 1 K, ∀ w ∈ E, T (k * Δ) w ∉ E) :
    K * (normalLaw κ).real E ≤ exp 8 * (normalLaw κ).real S := by
  let D (k : ℕ) : Set (κ → ℝ) := {w | T (-(k * Δ)) w ∈ E}
  have hD (k : ℕ) : MeasurableSet (D k) := (hT.cont _).measurable hE
  have hk {k : ℕ} (hk : k ∈ Finset.Icc 1 K) : (k:ℝ) * Δ ≤ K * Δ := by
    gcongr; exact (Finset.mem_Icc.1 hk).2
  have hsub : (⋃ k ∈ Finset.Icc 1 K, D k) ⊆ S := by
    intro w hw
    simp only [mem_iUnion] at hw
    obtain ⟨k, hk, hw⟩ := hw
    have := hin k hk _ hw
    rwa [hT.add, add_neg_cancel, hT.zero] at this
  have hdis : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint D := by
    have key {k l : ℕ} (hl : l ≤ K) (hkl : k < l) : Disjoint (D k) (D l) := by
      refine Set.disjoint_left.2 fun w h h' => ?_
      refine hout (l - k) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) _ h' ?_
      rw [hT.add, Nat.cast_sub hkl.le, show ((l:ℝ) - k) * Δ + -(l * Δ) = -(k * Δ) by ring]
      exact h
    intro k hk l hl hne
    have hk := (Finset.mem_Icc.1 hk).2
    have hl := (Finset.mem_Icc.1 hl).2
    rcases lt_or_gt_of_ne hne with h | h
    · exact key hl h
    · exact (key hk h).symm
  have hone (k : ℕ) (h : k ∈ Finset.Icc 1 K) :
      exp (-8) * (normalLaw κ).real E ≤ (normalLaw κ).real (D k) := by
    have a0 : 0 ≤ (k:ℝ) * Δ := by positivity
    have a1 := hk h
    have := hT.push (k * Δ) ⟨a0, a1.trans h1⟩ E hE x 2 hb
    have a2 : exp (-8) ≤ exp (-(k * Δ * x + 2 * (k * Δ) ^ 2 * 2)) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      have a3 := mul_le_mul_of_nonneg_right a1 hx
      nlinarith
    have h5 := (mul_le_mul_left (ENNReal.ofReal_le_ofReal a2) (normalLaw κ E)).trans this
    have h6 := ENNReal.toReal_mono (measure_ne_top _ _) h5
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h6
  have h7 := measureReal_mono (μ := normalLaw κ) hsub
  rw [measureReal_biUnion_finset hdis fun k _ => hD k] at h7
  have h8 := (Finset.sum_le_sum hone).trans h7
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h8
  have h9 : exp 8 * exp (-8) = 1 := by rw [← exp_add]; norm_num
  calc K * (normalLaw κ).real E = exp 8 * (K * (exp (-8) * (normalLaw κ).real E)) := by
        linear_combination (-(K * (normalLaw κ).real E)) * h9
    _ ≤ _ := by gcongr

variable {ι : Type*} [Fintype ι]

/-- Two different values are within θ of the largest one. -/
def TwoNear (θ : ℝ) (X : ι → ℝ) : Prop := ∃ i j, i ≠ j ∧ ∀ k, X k ≤ X i + θ ∧ X k ≤ X j + θ

/-- The i-th value is the largest, and another one is within θ. -/
def NearAt (θ : ℝ) (i : ι) (X : ι → ℝ) : Prop := (∀ k, X k ≤ X i) ∧ ∃ j ≠ i, X i ≤ X j + θ

theorem TwoNear.nearAt {θ : ℝ} {X : ι → ℝ} (h : TwoNear θ X) : ∃ i, NearAt θ i X := by
  obtain ⟨i, j, hij, h⟩ := h
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max X
  by_cases hi : i = m
  · exact ⟨m, hm, j, fun e => hij (hi.trans e.symm), (h m).2⟩
  · exact ⟨m, hm, i, hi, (h m).1⟩

omit [Fintype ι] in
/-- Changing all values by at most e changes θ by 2e. -/
theorem TwoNear.perturb {θ e : ℝ} {X Y : ι → ℝ} (h : TwoNear θ X) (he : ∀ i, |X i - Y i| ≤ e) :
    TwoNear (θ + 2 * e) Y := by
  obtain ⟨i, j, hij, h⟩ := h
  refine ⟨i, j, hij, fun k => ?_⟩
  have a (i) := abs_le.1 (he i)
  constructor <;> linarith [(h k).1, (h k).2, (a i).1, (a i).2, (a j).1, (a j).2, (a k).1, (a k).2]

/-- **The gap lemma.** The means ν are arbitrary. -/
theorem gap_forms (B : ι → Matrix κ κ ℝ) (ν : ι → ℝ) {N c ε : ℝ} (hN : 1 ≤ log N)
    (hc : Fintype.card ι ≤ N) (hs : ∀ i, (B i).IsSymm) (hq : ∀ i, OpBound (B i) q) (hq0 : 0 < q)
    (hv : ∀ i, gVar (B i) 0 ≤ 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hsep : ∀ i j, i ≠ j → c ≤ gVar (B i) 0 - gCov (B i) 0 (B j) 0)
    (hqN : 400 * (q * log N) ≤ c) (hε : 0 < ε) :
    (normalLaw κ).real {w | TwoNear (ε / √(log N)) fun i => ν i + gForm (B i) 0 w} ≤
      8 * exp 8 / c * ε + 7 / N := by
  have hN0 : 0 < N := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · linarith [hc, (Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card ι)]
    · rw [h, log_zero] at hN; linarith
  have hN1 : 1 ≤ N := by
    by_contra h
    linarith [log_neg hN0 (not_le.1 h)]
  set r := √(log N) with hr
  have hr1 : 1 ≤ r := one_le_sqrt.2 hN
  have hr2 : r ^ 2 = log N := sq_sqrt (by linarith)
  have hqr : 400 * (r * q) ≤ c := by nlinarith [mul_nonneg hq0.le (sub_nonneg.2 hr1)]
  have hqs : 400 * q ≤ c := by nlinarith [mul_nonneg hq0.le (sub_nonneg.2 hr1)]
  have hB1 (i) : ∑ j, ∑ k, B i j k ^ 2 ≤ 1 := by
    have := hv i
    simp only [gVar, gCov, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
    simp only [pow_two]; linarith
  have hsep' (i j) (h : i ≠ j) : c ≤ 2 * dotM (B i) (B i) - 2 * dotM (B i) (B j) := by
    have := hsep i j h
    simp only [gVar, gCov, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
    exact this
  have hP (S : Set (κ → ℝ)) : (normalLaw κ).real S ≤ 1 := measureReal_le_one
  have hP0 (S : Set (κ → ℝ)) : 0 ≤ (normalLaw κ).real S := measureReal_nonneg
  have h7 : 0 ≤ 7 / N := by positivity
  rcases lt_or_ge (c / 4) ε with hbig | hsmall
  · refine (hP _).trans ?_
    have : 1 ≤ 8 * exp 8 / c * ε := by
      calc (1:ℝ) = 8 * 1 / c * (c / 8) := by field_simp
        _ ≤ _ := by gcongr; exacts [one_le_exp (by norm_num), by linarith]
    linarith
  set θ := ε / r
  have hθ : 0 < θ := by positivity
  let X (i : ι) (w : κ → ℝ) : ℝ := ν i + gForm (B i) 0 w
  have hX (i) : Continuous (X i) := by unfold X gForm; fun_prop
  let G : Set (κ → ℝ) := {w | Good B (c / 16) r w}
  have hG : MeasurableSet G := by
    have e : G = (⋂ i, {w | gForm (B i) 0 w ≤ 4 * r}) ∩
        ⋂ i, ⋂ j, {w | |B i *ᵥ w ⬝ᵥ B j *ᵥ w - dotM (B i) (B j)| ≤ c / 16} := by
      ext w; simp [G, Good]
    rw [e]
    refine (MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const).inter
      (.iInter fun i => .iInter fun j => measurableSet_le ?_ measurable_const)
    · exact (by unfold gForm; fun_prop : Continuous fun w => gForm (B i) 0 w).measurable
    · have h (i) : Continuous fun w : κ → ℝ => B i *ᵥ w :=
        Continuous.matrix_mulVec continuous_const continuous_id
      exact (((h i).dotProduct (h j)).sub continuous_const).abs.measurable
  let E (i : ι) : Set (κ → ℝ) := G ∩ {w | NearAt θ i fun i => X i w}
  let S (i : ι) : Set (κ → ℝ) := {w | ∀ j, j ≠ i → X j w < X i w}
  have hS (i) : MeasurableSet (S i) := by
    have : S i = ⋂ j, ⋂ (_ : j ≠ i), {w | X j w < X i w} := by ext w; simp [S]
    rw [this]
    exact .iInter fun j => .iInter fun _ => measurableSet_lt (hX j).measurable (hX i).measurable
  have hE (i) : MeasurableSet (E i) := by
    refine hG.inter ?_
    have : {w | NearAt θ i fun i => X i w} = (⋂ k, {w | X k w ≤ X i w}) ∩
        ⋃ j, ⋃ (_ : j ≠ i), {w | X i w ≤ X j w + θ} := by ext w; simp [NearAt]
    rw [this]
    exact (MeasurableSet.iInter fun k => measurableSet_le (hX k).measurable (hX i).measurable).inter
      (.iUnion fun j => .iUnion fun _ =>
        measurableSet_le (hX i).measurable ((hX j).measurable.add_const _))
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
    Set.disjoint_left.2 fun w h h' => lt_asymm (h j hij.symm) (h' i hij)
  have hSsum : ∑ i, (normalLaw κ).real (S i) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdisj hS]; exact hP _
  have hnrm {w : κ → ℝ} (hw : w ∈ G) (i) : nrm (B i *ᵥ w) ^ 2 ≤ 2 := by
    have h1 := (abs_le.1 (hw.2 i i)).2
    have h2 : dotM (B i) (B i) ≤ 1 := by simpa only [dotM, ← pow_two] using hB1 i
    rw [nrm_sq]; linarith
  set Δ := 4 * θ / c with hΔ
  set K := ⌊c / (4 * ε)⌋₊ with hK
  have hKle : (K:ℝ) ≤ c / (4 * ε) := Nat.floor_le (by positivity)
  have hKΔ : K * Δ * r ≤ 1 := by
    calc _ ≤ c / (4 * ε) * Δ * r := by gcongr
      _ = 1 := by simp only [hΔ, θ]; field_simp
  have hΔ0 : 0 < Δ := by positivity
  have hKΔ1 : K * Δ ≤ 1 := by
    have : 0 ≤ K * Δ := by positivity
    nlinarith
  have hKge : c / (8 * ε) ≤ K := by
    have h1 := Nat.lt_floor_add_one (c / (4 * ε))
    have h2 : 1 ≤ c / (4 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (1:ℝ) ≤ K := by exact_mod_cast (Nat.one_le_floor_iff _).2 h2
    have h4 : c / (8 * ε) = c / (4 * ε) / 2 := by field_simp; norm_num
    rw [h4]; linarith
  have hEi (i) : (normalLaw κ).real (E i) ≤ 8 * exp 8 / c * ε * (normalLaw κ).real (S i) := by
    obtain ⟨T, hT⟩ := exists_flow (hs i) (hq i) (by linarith)
    have grow {k : ℕ} (hk : k ∈ Finset.Icc 1 K) {w : κ → ℝ} (hw : w ∈ E i) {j : ι} (hj : j ≠ i) :
        2 * θ ≤ X i (T (k * Δ) w) - X j (T (k * Δ) w) := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
      have h1' : (1:ℝ) ≤ k := by exact_mod_cast h1
      have s0 : 0 ≤ (k:ℝ) * Δ := by positivity
      have s1 : (k:ℝ) * Δ ≤ 1 := le_trans (by gcongr) hKΔ1
      have b1 := flow_step (hs i) (hq i) hT ⟨s0, s1⟩ (hnrm hw.1 i) (hnrm hw.1 i)
      have b2 := flow_step (hs j) (hq j) hT ⟨s0, s1⟩ (hnrm hw.1 i) (hnrm hw.1 j)
      have b3 := hw.1.2 i i
      have b4 := hw.1.2 i j
      have b5 := hsep' i j hj.symm
      have b6 := hw.2.1 j
      rw [abs_le] at b1 b2 b3 b4
      set s := (k:ℝ) * Δ
      have b7 : s * (c - c / 4) ≤ s * (2 * (B i *ᵥ w ⬝ᵥ B i *ᵥ w) - 2 * (B i *ᵥ w ⬝ᵥ B j *ᵥ w)) :=
        mul_le_mul_of_nonneg_left (by linarith) s0
      have b8 : 24 * s * q ≤ s * (c / 4) := by nlinarith
      have b9 : 2 * θ ≤ s * (c / 2) := by
        have h3 : Δ ≤ s := le_mul_of_one_le_left hΔ0.le h1'
        calc 2 * θ = Δ * (c / 2) := by rw [hΔ]; field_simp; norm_num
          _ ≤ _ := by gcongr
      simp only [X] at b6 ⊢
      linarith [b1.1, b2.2]
    have h := push_count hT (hE i) (hS i) hΔ0.le (x := 4 * r) (by positivity) hKΔ1 (by linarith)
      (fun w hw => ⟨hw.1.1 i, hnrm hw.1 i⟩)
      (fun k hk w hw j hj => by linarith [grow hk hw hj])
      (fun k hk w hw hw' => by
        obtain ⟨j, hj, h⟩ := hw'.2.2
        have := grow hk hw hj
        simp only at h
        linarith)
    have h2 : c / (8 * ε) * (normalLaw κ).real (E i) ≤ exp 8 * (normalLaw κ).real (S i) :=
      (mul_le_mul_of_nonneg_right hKge (hP0 _)).trans h
    calc _ = 8 * ε / c * (c / (8 * ε) * (normalLaw κ).real (E i)) := by field_simp
      _ ≤ 8 * ε / c * (exp 8 * (normalLaw κ).real (S i)) := by gcongr
      _ = _ := by ring
  have hbad := good_likely B hN1 hc hs hq hq0 (by linarith) hB1 (by linarith)
    (c := c / 16) (by linarith)
  have hsub : {w | TwoNear θ fun i => ν i + gForm (B i) 0 w} ⊆
      (⋃ i, E i) ∪ {w | ¬ Good B (c / 16) r w} := by
    intro w hw
    by_cases h : Good B (c / 16) r w
    · obtain ⟨i, hi⟩ := TwoNear.nearAt hw.out
      exact Or.inl (mem_iUnion.2 ⟨i, h, hi⟩)
    · exact Or.inr h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ hbad))
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => hEi i).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) hSsum

end OracleCount.RegularSecond.Gap
