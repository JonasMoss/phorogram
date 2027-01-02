import PricedTree.Path
import Mathlib.Tactic

/-! # The critical price for pruning pure noise

Below the price with t - 1 - log t = 2 log 2 the paths with a large gain form a branching process
that survives with positive probability, so the expected gain grows without bound. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace OracleCount.PricedTree

/-- Some path of length i from the root has energy at least y and ends at a node whose field is
in A. -/
def Reach (A : Set Field) : ℕ → ℝ → Set Field
  | 0, y => {Z | y ≤ 0 ∧ Z ∈ A}
  | i+1, y => {Z | child false Z ∈ Reach A i (y - Z [] ^ 2) ∨ child true Z ∈ Reach A i (y - Z [] ^ 2)}

theorem reach_joint {A : Set Field} (hA : MeasurableSet A) (i : ℕ) :
    MeasurableSet {p : ℝ × Field | p.2 ∈ Reach A i p.1} := by
  induction i with
  | zero =>
    exact (measurableSet_le measurable_fst measurable_const).inter (measurable_snd hA)
  | succ i ih =>
    have h (b : Bool) : Measurable fun p : ℝ × Field => (p.1 - p.2 [] ^ 2, child b p.2) :=
      (measurable_fst.sub (((measurable_pi_apply []).comp measurable_snd).pow_const 2)).prodMk
        ((child_meas b).comp measurable_snd)
    exact (h false ih).union (h true ih)

theorem reach_meas {A : Set Field} (hA : MeasurableSet A) (i : ℕ) (y : ℝ) :
    MeasurableSet (Reach A i y) := measurable_prodMk_left (reach_joint hA i)

/-- Condition on the root. -/
theorem real_split {E : Set Field} (hE : MeasurableSet E) :
    Integrable (fun z => (noise.prod noise).real {p | join (z, p) ∈ E}) (gaussianReal 0 1) ∧
    noise.real E = ∫ z, (noise.prod noise).real {p | join (z, p) ∈ E} ∂gaussianReal 0 1 := by
  have hj := join_meas hE
  refine ⟨Measure.integrable_measure_prodMk_left hj (measure_ne_top _ _), ?_⟩
  have h1 : noise.real E = ((gaussianReal 0 1).prod (noise.prod noise)).real (join ⁻¹' E) := by
    rw [measureReal_def, measureReal_def, split.measure_preimage hE.nullMeasurableSet]
  have h2 := integral_prod (μ := gaussianReal 0 1) (ν := noise.prod noise)
    ((join ⁻¹' E).indicator (1 : ℝ × Field × Field → ℝ)) ((integrable_const (1:ℝ)).indicator hj)
  rw [h1, ← integral_indicator_one hj]
  refine h2.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have := integral_indicator_one (μ := noise.prod noise) (measurable_prodMk_left (x := z) hj)
  exact this

theorem either (R : Set Field) (hR : MeasurableSet R) :
    (noise.prod noise).real {p | p.1 ∈ R ∨ p.2 ∈ R} = 2*noise.real R - noise.real R^2 := by
  have e : {p : Field × Field | p.1 ∈ R ∨ p.2 ∈ R} = (Rᶜ ×ˢ Rᶜ)ᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_compl_iff, mem_prod]; tauto
  rw [e, probReal_compl_eq_one_sub (hR.compl.prod hR.compl), measureReal_prod_prod,
    probReal_compl_eq_one_sub hR]
  ring

/-- The first two terms of the union bound, for every σ ≤ P(A). -/
theorem reach_lower {A : Set Field} (hA : MeasurableSet A) {σ : ℝ} (h0 : 0 ≤ σ)
    (hσ : σ ≤ noise.real A) (i : ℕ) (y : ℝ) :
    2^i*σ*noise.real {Z | y ≤ path i Z} - 4^i*σ^2 ≤ noise.real (Reach A i y) := by
  induction i generalizing y with
  | zero =>
    by_cases hy : y ≤ 0
    · have e1 : Reach A 0 y = A := by ext Z; simp [Reach, hy]
      have e2 : {Z : Field | y ≤ path 0 Z} = univ := by ext Z; simp [path, hy]
      rw [e1, e2, probReal_univ]; nlinarith [sq_nonneg σ]
    · have e2 : {Z : Field | y ≤ path 0 Z} = ∅ := by ext Z; simpa [path] using hy
      rw [e2, measureReal_empty]
      have : 0 ≤ noise.real (Reach A 0 y) := measureReal_nonneg
      nlinarith [sq_nonneg σ]
  | succ i ih =>
    have hS : MeasurableSet {Z : Field | y ≤ path (i+1) Z} :=
      measurableSet_le measurable_const (path_meas _)
    obtain ⟨i1, e1⟩ := real_split hS
    obtain ⟨i2, e2⟩ := real_split (reach_meas hA (i+1) y)
    have p1 (z : ℝ) : (noise.prod noise).real {p | join (z, p) ∈ {Z : Field | y ≤ path (i+1) Z}} =
        noise.real {Z | y - z^2 ≤ path i Z} := by
      have : {p : Field × Field | join (z, p) ∈ {Z : Field | y ≤ path (i+1) Z}} =
          {Z | y - z^2 ≤ path i Z} ×ˢ univ := by
        ext p
        simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, path, join_root, join_false]
        constructor <;> intro h <;> linarith
      rw [this, measureReal_prod_prod, probReal_univ, mul_one]
    have p2 (z : ℝ) : (noise.prod noise).real {p | join (z, p) ∈ Reach A (i+1) y} =
        2*noise.real (Reach A i (y-z^2)) - noise.real (Reach A i (y-z^2))^2 :=
      either _ (reach_meas hA i _)
    simp only [p1] at i1 e1
    simp only [p2] at i2 e2
    rw [e1, e2, ← integral_const_mul]
    have hm := integral_mono ((i1.const_mul (2^(i+1)*σ)).sub (integrable_const (4^(i+1)*σ^2))) i2
      fun z => ?_
    · refine le_of_eq_of_le ?_ hm
      refine Eq.symm ((integral_sub (i1.const_mul _) (integrable_const _)).trans ?_)
      simp
    · set F := noise.real {Z | y - z^2 ≤ path i Z}
      set R := noise.real (Reach A i (y-z^2))
      have a := ih (y - z^2)
      change 2^i*σ*F - 4^i*σ^2 ≤ R at a
      have hF : F ≤ 1 := measureReal_le_one
      have hR : R ≤ 1 := measureReal_le_one
      have hR0 : 0 ≤ R := measureReal_nonneg
      have hF0 : 0 ≤ F := measureReal_nonneg
      set B := 2^i*σ
      have hB : 0 ≤ B := by positivity
      have hB2 : (4:ℝ)^i*σ^2 = B^2 := by
        unfold B; rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
      have h4 : (4:ℝ)^(i+1)*σ^2 = 4*B^2 := by rw [pow_succ, ← hB2]; ring
      change 2^(i+1)*σ*F - 4^(i+1)*σ^2 ≤ 2*R - R^2
      rw [h4, show (2:ℝ)^(i+1)*σ*F = 2*(B*F) by unfold B; ring]
      rw [hB2] at a
      have hBF : B*F ≤ B := mul_le_of_le_one_right hB hF
      rcases le_or_gt (B*F - B^2) 0 with c | c
      · nlinarith [mul_nonneg hR0 (sub_nonneg.mpr hR), sq_nonneg B]
      · have d : B*F - B^2 ≤ B := by linarith [sq_nonneg B]
        nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 2 - R - (B*F-B^2) by linarith),
          mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ B + (B*F-B^2) by linarith)]

/-- A path that reaches energy y earns y minus its price, and then what its end earns. -/
theorem reach_gain {A : Set Field} {t x : ℝ} {j : ℕ} (hA : ∀ Z ∈ A, x ≤ gain t j Z) (i : ℕ)
    (y : ℝ) (Z : Field) (hZ : Z ∈ Reach A i y) : y - t*i + x ≤ gain t (j+i) Z := by
  induction i generalizing y Z with
  | zero =>
    have := hA Z hZ.2
    have h := hZ.1
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]; linarith
  | succ i ih =>
    have h : Z [] ^ 2 - t + gain t (j+i) (child false Z) + gain t (j+i) (child true Z) ≤
        gain t (j+(i+1)) Z := le_max_right _ _
    have a := gain_nonneg t (j+i) (child false Z)
    have b := gain_nonneg t (j+i) (child true Z)
    push_cast
    rcases hZ with h' | h'
    · have := ih _ _ h'; linarith
    · have := ih _ _ h'; linarith

/-- Fields in which L blocks of m cuts can be chained, each with energy at least e. -/
def Chain (m : ℕ) (e : ℝ) : ℕ → Set Field
  | 0 => univ
  | L+1 => Reach (Chain m e L) m e

theorem chain_meas (m : ℕ) (e : ℝ) (L : ℕ) : MeasurableSet (Chain m e L) := by
  induction L with
  | zero => exact MeasurableSet.univ
  | succ L ih => exact reach_meas ih m e

theorem unbounded_below {t : ℝ} (ht : 1 < t) (h : t - 1 - log t < 2*log 2) : ¬Bounded t := by
  obtain ⟨u, m, htu, hm, hK⟩ := many_paths ht h
  set p := noise.real {Z | u*m ≤ path m Z}
  let δ := min 1 ((2^m*p-1)/4^m)
  have h4 : (0:ℝ) < 4^m := by positivity
  have hδ : 0 < δ := lt_min one_pos (div_pos (by linarith) h4)
  have hs (L : ℕ) : δ ≤ noise.real (Chain m (u*m) L) := by
    induction L with
    | zero => exact (min_le_left _ _).trans_eq probReal_univ.symm
    | succ L ih =>
      refine le_trans ?_ (reach_lower (chain_meas _ _ L) hδ.le ih m (u*m))
      have : 4^m*δ ≤ 2^m*p-1 := by
        have := min_le_right 1 ((2^m*p-1)/4^m)
        rwa [le_div_iff₀' h4] at this
      change δ ≤ 2^m*δ*p - 4^m*δ^2
      nlinarith
  have hg (L : ℕ) : ∀ Z ∈ Chain m (u*m) L, L*(m*(u-t)) ≤ gain t (L*m) Z := by
    induction L with
    | zero => intro Z _; simp [gain]
    | succ L ih =>
      intro Z hZ
      have := reach_gain ih m _ Z hZ
      rw [Nat.succ_mul]
      push_cast
      linarith
  rintro ⟨M, hM⟩
  have hc : 0 < δ*(m*(u-t)) := by
    have : (0:ℝ) < m := by exact_mod_cast hm
    have := sub_pos.mpr htu
    positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (M/(δ*(m*(u-t))))
  rw [div_lt_iff₀ hc] at hL
  have h1 := integral_mono (μ := noise)
    ((integrable_const (L*(m*(u-t)))).indicator (chain_meas m (u*m) L)) (gain_int t (L*m)) fun Z => by
      by_cases hZ : Z ∈ Chain m (u*m) L
      · rw [indicator_of_mem hZ]; exact hg L Z hZ
      · rw [indicator_of_notMem hZ]; exact gain_nonneg _ _ _
  rw [integral_indicator (chain_meas m (u*m) L), setIntegral_const, smul_eq_mul] at h1
  have h2 : meanGain t (L*m) ≤ M := hM ⟨_, rfl⟩
  have h3 : δ*(L*(m*(u-t))) ≤ noise.real (Chain m (u*m) L)*(L*(m*(u-t))) := by
    have : 0 ≤ (m:ℝ)*(u-t) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr htu.le)
    gcongr
    exact hs L
  unfold meanGain at h2
  linarith

theorem rate_strict {s t : ℝ} (hs : 1 ≤ s) (h : s < t) : s - 1 - log s < t - 1 - log t := by
  have h0 : 0 < s := by linarith
  have := log_lt_sub_one_of_pos (div_pos (h0.trans h) h0) (fun e => h.ne' ((div_eq_one_iff_eq h0.ne').mp e))
  rw [log_div (h0.trans h).ne' h0.ne'] at this
  have h2 : t/s - 1 ≤ t - s := by
    rw [div_sub_one h0.ne', div_le_iff₀ h0]; nlinarith
  linarith

/-- For every c > 0 there is exactly one price t > 1 with t - 1 - log t = c. -/
theorem exists_price {c : ℝ} (hc : 0 < c) : ∃! t : ℝ, 1 < t ∧ t - 1 - log t = c := by
  have hcont : ContinuousOn (fun x : ℝ => x - 1 - log x) (Icc 1 (2*(c+2))) := by
    refine ContinuousOn.sub (continuous_id.sub continuous_const).continuousOn (continuousOn_log.mono fun x hx => ?_)
    exact fun h => by have := hx.1; rw [h] at this; norm_num at this
  have hb : c ≤ 2*(c+2) - 1 - log (2*(c+2)) := by
    have h1 := log_le_sub_one_of_pos (show 0 < c+2 by linarith)
    have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    rw [log_mul two_ne_zero (by linarith)]; linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2*(c+2) by linarith) hcont
    ⟨by simpa using hc.le, hb⟩
  have h1 : 1 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h] at he; simp at he; linarith
  refine ⟨t, ⟨h1, he⟩, fun s hs => ?_⟩
  rcases lt_trichotomy s t with h | h | h
  · have := rate_strict hs.1.le h; have : t - 1 - log t = c := he; linarith [hs.2]
  · exact h
  · have := rate_strict h1.le h; have : t - 1 - log t = c := he; linarith [hs.2]

/-- **The critical price for pure noise.** The expected best gain of a pruned tree stays bounded
as the depth grows exactly when the price is at least `critical`. If t₂ and t₄ are the solutions
of t - 1 - log t = 2 log k for k = 2 and k = 4, then t₂ ≤ critical ≤ t₄. -/
theorem critical_price {a b : ℝ} (ha : 1 < a) (ha' : a - 1 - log a = 2*log 2)
    (hb : 1 < b) (hb' : b - 1 - log b = 2*log 4) :
    a ≤ critical ∧ critical ≤ b ∧ ∀ t, Bounded t ↔ critical ≤ t := by
  have hB : Bounded b := bounded_above hb hb'.ge
  have h := bounded_critical ⟨b, hB⟩
  refine ⟨?_, (h b).mp hB, h⟩
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  by_contra! hc
  have hm : max t ((1+a)/2) < a := max_lt ht (by linarith)
  have h1 : 1 < max t ((1+a)/2) := lt_max_of_lt_right (by linarith)
  exact unbounded_below h1 (by linarith [rate_strict h1.le hm])
    ((h _).mpr (hc.le.trans (le_max_left _ _)))

end OracleCount.PricedTree
