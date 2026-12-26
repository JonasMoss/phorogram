module

public import RegularSecond.Gap.Main

/-! # Near ties of quadratic Gaussian forms are neighbours

Lemma 1 of `oracle/notes/regular-exact-line.md`. The indices are divided into cells, each with a
matrix C α close to those of its members. The events into which we push overlap at most K fold. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Maxima Gap

variable {κ : Type*} [Fintype κ] {q : ℝ} {ι Γ : Type*} [Fintype ι] [Fintype Γ]

/-- i has the largest value, and some j far from the cell of i is within θ. -/
def FarTie (cell : ι → Γ) (far : Γ → ι → Prop) (θ : ℝ) (X : ι → ℝ) : Prop :=
  ∃ i j, (∀ k, X k ≤ X i) ∧ far (cell i) j ∧ X i ≤ X j + θ

theorem measurable_gForm (B : Matrix κ κ ℝ) : Continuous fun w => gForm B 0 w := by
  unfold gForm; fun_prop

theorem dot_facts {A B : Matrix κ κ ℝ} : gVar A 0 - gCov A 0 B 0 = 2 * dotM A A - 2 * dotM A B := by
  simp only [gVar, gCov, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]; rfl

/-- **The gap lemma with cells.** -/
theorem cluster_forms (B : ι → Matrix κ κ ℝ) (C : Γ → Matrix κ κ ℝ) (cell : ι → Γ)
    (far : Γ → ι → Prop) (ν : ι → ℝ) {N c ε : ℝ} {K : ℕ} (hN : 1 ≤ log N)
    (hc : (Fintype.card ι + Fintype.card Γ : ℝ) ≤ N) (hs : ∀ i, (B i).IsSymm) (hs' : ∀ α, (C α).IsSymm)
    (hq : ∀ i, OpBound (B i) q) (hq' : ∀ α, OpBound (C α) q) (hq0 : 0 < q)
    (hv : ∀ i, gVar (B i) 0 ≤ 2) (hv' : ∀ α, gVar (C α) 0 ≤ 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hnear : ∀ i, gVar (C (cell i)) 0 - gCov (C (cell i)) 0 (B i) 0 ≤ c / 8)
    (hfar : ∀ α j, far α j → c ≤ gVar (C α) 0 - gCov (C α) 0 (B j) 0)
    (hK : ∀ i, Nat.card {α // ¬ far α i} ≤ K)
    (hqN : 400 * (q * log N) ≤ c) (hε : 0 < ε) :
    (normalLaw κ).real {w | FarTie cell far (ε / √(log N)) fun i => ν i + gForm (B i) 0 w} ≤
      K * (8 * exp 8 / c * ε) + 7 / N := by
  classical
  have hcard : (0:ℝ) ≤ Fintype.card ι + Fintype.card Γ := by positivity
  have hN0 : 0 < N := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · linarith
    · rw [h, log_zero] at hN; linarith
  have hN1 : 1 ≤ N := by
    by_contra h
    linarith [log_neg hN0 (not_le.1 h)]
  set r := √(log N) with hr
  have hr1 : 1 ≤ r := one_le_sqrt.2 hN
  have hr2 : r ^ 2 = log N := sq_sqrt (by linarith)
  have hqr : 400 * (r * q) ≤ c := by nlinarith [mul_nonneg hq0.le (sub_nonneg.2 hr1)]
  have hqs : 400 * q ≤ c := by nlinarith [mul_nonneg hq0.le (sub_nonneg.2 hr1)]
  have hP0 (S : Set (κ → ℝ)) : 0 ≤ (normalLaw κ).real S := measureReal_nonneg
  have h7 : 0 ≤ 7 / N := by positivity
  let A : ι ⊕ Γ → Matrix κ κ ℝ := Sum.elim B C
  have hA1 (a) : ∑ j, ∑ k, A a j k ^ 2 ≤ 1 := by
    have : gVar (A a) 0 ≤ 2 := by rcases a with i | α; exacts [hv i, hv' α]
    simp only [gVar, gCov, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
    simp only [pow_two]; linarith
  have hAs (a) : (A a).IsSymm := by rcases a with i | α; exacts [hs i, hs' α]
  have hAq (a) : OpBound (A a) q := by rcases a with i | α; exacts [hq i, hq' α]
  set θ := ε / r
  have hθ : 0 < θ := by positivity
  let X (i : ι) (w : κ → ℝ) : ℝ := ν i + gForm (B i) 0 w
  have hX (i) : Measurable (X i) := ((measurable_gForm (B i)).measurable.const_add _)
  let G : Set (κ → ℝ) := {w | Good A (c / 16) r w}
  have hG : MeasurableSet G := by
    have e : G = (⋂ i, {w | gForm (A i) 0 w ≤ 4 * r}) ∩
        ⋂ i, ⋂ j, {w | |A i *ᵥ w ⬝ᵥ A j *ᵥ w - dotM (A i) (A j)| ≤ c / 16} := by
      ext w; simp only [G, Good, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [e]
    refine (MeasurableSet.iInter fun i => measurableSet_le (measurable_gForm _).measurable
      measurable_const).inter (.iInter fun i => .iInter fun j => measurableSet_le ?_ measurable_const)
    have h (i) : Continuous fun w : κ → ℝ => A i *ᵥ w :=
      Continuous.matrix_mulVec continuous_const continuous_id
    exact (((h i).dotProduct (h j)).sub continuous_const).abs.measurable
  let E (α : Γ) : Set (κ → ℝ) := G ∩
    {w | ∃ i j, cell i = α ∧ far α j ∧ (∀ k, X k w ≤ X i w) ∧ X i w ≤ X j w + θ}
  let S (α : Γ) : Set (κ → ℝ) := {w | ∃ i, cell i = α ∧ ∀ j, far α j → X j w < X i w}
  have hS (α) : MeasurableSet (S α) := by
    have : S α = ⋃ i, ⋃ (_ : cell i = α), ⋂ j, ⋂ (_ : far α j), {w | X j w < X i w} := by
      ext w; simp [S]
    rw [this]
    exact .iUnion fun i => .iUnion fun _ => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (hX j) (hX i)
  have hE (α) : MeasurableSet (E α) := by
    refine hG.inter ?_
    have : {w | ∃ i j, cell i = α ∧ far α j ∧ (∀ k, X k w ≤ X i w) ∧ X i w ≤ X j w + θ} =
        ⋃ i, ⋃ j, ⋃ (_ : cell i = α), ⋃ (_ : far α j), (⋂ k, {w | X k w ≤ X i w}) ∩
          {w | X i w ≤ X j w + θ} := by
      ext w; simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, exists_prop]
    rw [this]
    exact .iUnion fun i => .iUnion fun j => .iUnion fun _ => .iUnion fun _ =>
      (MeasurableSet.iInter fun k => measurableSet_le (hX k) (hX i)).inter
        (measurableSet_le (hX i) ((hX j).add_const _))
  -- at most K of the events S α occur together
  have hSsum : ∑ α, (normalLaw κ).real (S α) ≤ K := by
    have hpt (w : κ → ℝ) : ∑ α, (S α).indicator (fun _ => (1:ℝ)) w ≤ K := by
      rcases isEmpty_or_nonempty ι with h0 | h0
      · have : ∀ α, w ∉ S α := fun α ⟨i, _⟩ => h0.elim i
        rw [Finset.sum_eq_zero fun α _ => indicator_of_notMem (this α) _]
        positivity
      · obtain ⟨m, hm⟩ := Finite.exists_max fun i => X i w
        have h1 (α) : (S α).indicator (fun _ => (1:ℝ)) w ≤ if ¬ far α m then 1 else 0 := by
          by_cases h : w ∈ S α
          · obtain ⟨i, hi, h2⟩ := h
            have h3 : ¬ far α m := fun h4 => absurd (h2 m h4) (not_lt.2 (hm i))
            rw [ite_eq_left h3]
            exact indicator_le_self' (fun _ _ => zero_le_one) w
          · rw [indicator_of_notMem h]; split_ifs <;> norm_num
        refine (Finset.sum_le_sum fun α _ => h1 α).trans ?_
        rw [Finset.sum_boole]
        have h2 := hK m
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
        exact_mod_cast h2
    have h1 (α) : (normalLaw κ).real (S α) =
        ∫ w, (S α).indicator (fun _ => (1:ℝ)) w ∂normalLaw κ := by
      rw [integral_indicator (hS α)]; simp
    simp only [h1]
    rw [← integral_finsetSum _ fun α _ => (integrable_const _).indicator (hS α)]
    calc _ ≤ ∫ _, (K:ℝ) ∂normalLaw κ := by
          refine integral_mono (integrable_finsetSum _ fun α _ =>
            (integrable_const _).indicator (hS α)) (integrable_const _) hpt
      _ = K := by simp
  rcases lt_or_ge (c / 4) ε with hbig | hsmall
  · rcases K.eq_zero_or_pos with hK0 | hK0
    · -- no cell at all
      have : {w | FarTie cell far θ fun i => X i w} = ∅ := by
        refine eq_empty_of_forall_notMem fun w ⟨i, j, h1, h2, h3⟩ => ?_
        have h4 := hK i
        rw [hK0, Nat.le_zero, Nat.card_eq_zero] at h4
        rcases h4 with h4 | h4
        · by_cases h5 : far (cell i) i
          · have := hfar _ _ h5
            linarith [hnear i]
          · exact h4.elim ⟨_, h5⟩
        · exact not_infinite_iff_finite.2 inferInstance h4
      change (normalLaw κ).real {w | FarTie cell far θ fun i => X i w} ≤ _
      rw [this, measureReal_empty]; positivity
    · refine measureReal_le_one.trans ?_
      have h1 : 1 ≤ 8 * exp 8 / c * ε := by
        calc (1:ℝ) = 8 * 1 / c * (c / 8) := by field_simp
          _ ≤ _ := by gcongr; exacts [one_le_exp (by norm_num), by linarith]
      have h2 : (1:ℝ) ≤ K := by exact_mod_cast hK0
      nlinarith
  have hnrm {w : κ → ℝ} (hw : w ∈ G) (i) : nrm (A i *ᵥ w) ^ 2 ≤ 2 := by
    have h1 := (abs_le.1 (hw.2 i i)).2
    have h2 : dotM (A i) (A i) ≤ 1 := by simpa only [dotM, ← pow_two] using hA1 i
    rw [nrm_sq]; linarith
  set Δ := 4 * θ / c with hΔ
  set L := ⌊c / (4 * ε)⌋₊ with hL
  have hLle : (L:ℝ) ≤ c / (4 * ε) := Nat.floor_le (by positivity)
  have hLΔ : L * Δ * r ≤ 1 := by
    calc _ ≤ c / (4 * ε) * Δ * r := by gcongr
      _ = 1 := by simp only [hΔ, θ]; field_simp
  have hΔ0 : 0 < Δ := by positivity
  have hLΔ1 : L * Δ ≤ 1 := by
    have : 0 ≤ L * Δ := by positivity
    nlinarith
  have hLge : c / (8 * ε) ≤ L := by
    have h1 := Nat.lt_floor_add_one (c / (4 * ε))
    have h2 : 1 ≤ c / (4 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (1:ℝ) ≤ L := by exact_mod_cast (Nat.one_le_floor_iff _).2 h2
    have h4 : c / (8 * ε) = c / (4 * ε) / 2 := by field_simp; norm_num
    rw [h4]; linarith
  have hEi (α) : (normalLaw κ).real (E α) ≤ 8 * exp 8 / c * ε * (normalLaw κ).real (S α) := by
    obtain ⟨T, hT⟩ := exists_flow (hs' α) (hq' α) (by linarith)
    have grow {k : ℕ} (hk : k ∈ Finset.Icc 1 L) {w : κ → ℝ} (hw : w ∈ G) {i j : ι} (hi : cell i = α)
        (hj : far α j) (hij : X j w ≤ X i w) :
        2 * θ ≤ X i (T (k * Δ) w) - X j (T (k * Δ) w) := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
      have h1' : (1:ℝ) ≤ k := by exact_mod_cast h1
      have s0 : 0 ≤ (k:ℝ) * Δ := by positivity
      have s1 : (k:ℝ) * Δ ≤ 1 := le_trans (by gcongr) hLΔ1
      have b1 := flow_step (hs i) (hq i) hT ⟨s0, s1⟩ (hnrm hw (.inr α)) (hnrm hw (.inl i))
      have b2 := flow_step (hs j) (hq j) hT ⟨s0, s1⟩ (hnrm hw (.inr α)) (hnrm hw (.inl j))
      have b3 : |C α *ᵥ w ⬝ᵥ B i *ᵥ w - dotM (C α) (B i)| ≤ c / 16 := hw.2 (.inr α) (.inl i)
      have b4 : |C α *ᵥ w ⬝ᵥ B j *ᵥ w - dotM (C α) (B j)| ≤ c / 16 := hw.2 (.inr α) (.inl j)
      have b5 := hfar α j hj
      have b6 := hnear i
      rw [hi] at b6
      rw [dot_facts] at b5 b6
      rw [abs_le] at b1 b2 b3 b4
      set s := (k:ℝ) * Δ
      have b7 : s * (c - 3 * c / 8) ≤
          s * (2 * (C α *ᵥ w ⬝ᵥ B i *ᵥ w) - 2 * (C α *ᵥ w ⬝ᵥ B j *ᵥ w)) :=
        mul_le_mul_of_nonneg_left (by linarith) s0
      have b8 : 24 * s * q ≤ s * (c / 8) := by nlinarith
      have b9 : 2 * θ ≤ s * (c / 2) := by
        have h3 : Δ ≤ s := le_mul_of_one_le_left hΔ0.le h1'
        calc 2 * θ = Δ * (c / 2) := by rw [hΔ]; field_simp; norm_num
          _ ≤ _ := by gcongr
      simp only [X] at hij ⊢
      linarith [b1.1, b2.2]
    have h := push_count hT (hE α) (hS α) hΔ0.le (x := 4 * r) (by positivity) hLΔ1 (by linarith)
      (fun w hw => ⟨hw.1.1 (.inr α), hnrm hw.1 (.inr α)⟩)
      (fun k hk w hw => by
        obtain ⟨i, j, h1, h2, h3, h4⟩ := hw.2
        exact ⟨i, h1, fun l hl => by linarith [grow hk hw.1 h1 hl (h3 l)]⟩)
      (fun k hk w hw hw' => by
        obtain ⟨i, j, h1, h2, h3, h4⟩ := hw.2
        obtain ⟨i', j', h1', h2', h3', h4'⟩ := hw'.2
        linarith [grow hk hw.1 h1 h2' (h3 j'), h3' i])
    have h2 : c / (8 * ε) * (normalLaw κ).real (E α) ≤ exp 8 * (normalLaw κ).real (S α) :=
      (mul_le_mul_of_nonneg_right hLge (hP0 _)).trans h
    calc _ = 8 * ε / c * (c / (8 * ε) * (normalLaw κ).real (E α)) := by field_simp
      _ ≤ 8 * ε / c * (exp 8 * (normalLaw κ).real (S α)) := by gcongr
      _ = _ := by ring
  have hbad := good_likely A hN1 (by simpa using hc) hAs hAq hq0 (by linarith) hA1 (by linarith)
    (c := c / 16) (by linarith)
  have hsub : {w | FarTie cell far θ fun i => ν i + gForm (B i) 0 w} ⊆
      (⋃ α, E α) ∪ {w | ¬ Good A (c / 16) r w} := by
    intro w hw
    by_cases h : Good A (c / 16) r w
    · obtain ⟨i, j, h1, h2, h3⟩ := hw
      exact Or.inl (mem_iUnion.2 ⟨cell i, h, i, j, rfl, h2, h1, h3⟩)
    · exact Or.inr h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ hbad))
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => hEi i).trans ?_)
  rw [← Finset.mul_sum, mul_comm]
  gcongr

end OracleCount.RegularSecond.LineGap
