import MenuOrder.Calm

/-! # After a new draw the knot is not flagged with probability 1/2 -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {a b c d k m R : ℕ} {A : ℝ}

/-- Markov's inequality for an even moment. -/
theorem even_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} {p : ℕ} {x B : ℝ} (hi : Integrable (fun ω => S ω ^ (2*p)) P) (hx : 0 < x)
    (hB : ∫ ω, S ω ^ (2*p) ∂P ≤ B) : P.real {ω | x ≤ |S ω|} ≤ B / x^(2*p) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ hB
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (even_two_mul p).pow_nonneg (S ω)) hi (x^(2*p)))
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (by positivity)
  have := pow_le_pow_left₀ hx.le (mem_ofPred.1 hω) (2*p)
  rwa [Even.pow_abs (even_two_mul p)] at this

theorem ae_inside (w : Window f f' σ n N k R) : ∀ᵐ Y ∂freshLaw f n N k R, Inside N k R Y := by
  have := w.dens.prob
  have := w.new_prob
  have p1 := cond_isProbabilityMeasure w.lne
  have p2 := cond_isProbabilityMeasure w.rne
  refine ae_all_iff.2 fun i => ?_
  have h3 : ∀ᵐ y ∂newLaw (densLaw f) (lset N k R) (rset N k R), y ∈ lset N k R ×ˢ rset N k R := by
    unfold newLaw
    have a := ae_cond_mem (μ := densLaw f) (s := lset N k R) measurableSet_Ico
    have b := ae_cond_mem (μ := densLaw f) (s := rset N k R) measurableSet_Ico
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
      Measure.quasiMeasurePreserving_snd.ae b] with y ha hb using ⟨ha, hb⟩
  exact (measurePreserving_eval (fun _ : Fin n =>
    newLaw (densLaw f) (lset N k R) (rset N k R)) i).quasiMeasurePreserving.ae h3

theorem dev_meas (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) : Measurable fun X : Fin n → ℝ => dev f X l r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact measurable_of_countable _
  · simp only [dev_eq hn]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_const.indicator measurableSet_Ico).comp (measurable_pi_apply i)).sub_const _

theorem noi_meas (f : ℝ → ℝ) (n N : ℕ) : Measurable fun X : Fin n → ℝ => noi f X N :=
  measurable_pi_iff.2 fun _ => (dev_meas f n _ _).div_const _

theorem fresh_meas (N k R : ℕ) (X : Fin n → ℝ) : Measurable (fresh (n := n) N k R X) :=
  (redraw_measurable (n := n) measurableSet_Ico measurableSet_Ico).comp measurable_prodMk_left

/-- Constant for the moments of one new cell. -/
def cfr (f' : ℝ → ℝ) (σ : ℝ) (A : ℝ) (p : ℕ) : ℝ := 2^(2*p) * ((2*p).factorial * 3 * (wid σ * (top f' + A))^p + A^(2*p))

theorem cfr_nonneg (f' : ℝ → ℝ) (σ : ℝ) (hA : 0 ≤ A) (p : ℕ) : 0 ≤ cfr f' σ A p := by
  have := top_ge f'; have := wid_ge σ; unfold cfr; positivity

variable (w : Window f f' σ n N k (16^m)) (hA : 0 ≤ A) (hm : 1 ≤ m) {X : Fin n → ℝ}
  (hX : noi f X N ∈ calmL A k m)
include w hA hm hX

theorem fresh_pow {l : ℕ} (hl : l ∈ Finset.Ico (k-16^m) (k+16^m)) {p : ℕ} (hp : p ≠ 0) :
    Integrable (fun Y => noi f (fresh N k (16^m) X Y) N l ^ (2*p)) (freshLaw f n N k (16^m)) ∧
      ∫ Y, noi f (fresh N k (16^m) X Y) N l ^ (2*p) ∂freshLaw f n N k (16^m) ≤ cfr f' σ A p := by
  have hprob := w.fresh_prob
  obtain ⟨S, δ, -, h2, h3, h4, h5⟩ := fresh_cell w hA hm hX hl
  have e : (fun Y => (S Y + δ)^(2*p)) =ᵐ[freshLaw f n N k (16^m)]
      fun Y => noi f (fresh N k (16^m) X Y) N l ^ (2*p) := by
    filter_upwards [ae_inside w] with Y hY
    rw [h5 Y hY]
  have i1 := h2 (fun y => (y+δ)^(2*p)) (by fun_prop)
  refine ⟨i1.congr e, ?_⟩
  rw [← integral_congr_ae e]
  have hδ : δ^(2*p) ≤ A^(2*p) := by
    rw [← Even.pow_abs (even_two_mul p) δ]
    exact pow_le_pow_left₀ (abs_nonneg _) (h3.trans (by linarith)) _
  have i2 := h2 (fun y => y^(2*p)) (by fun_prop)
  have h6 : ∀ Y, (S Y + δ)^(2*p) ≤ 2^(2*p) * (S Y ^ (2*p) + A^(2*p)) := fun Y => by
    have a1 : |S Y + δ| ≤ 2 * max |S Y| |δ| := by
      have := abs_add_le (S Y) δ
      have := le_max_left |S Y| |δ|
      have := le_max_right |S Y| |δ|
      linarith
    have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 (2*p)
    rw [Even.pow_abs (even_two_mul p), mul_pow] at a2
    refine a2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have b1 := (even_two_mul p).pow_nonneg (S Y)
    have b2 : 0 ≤ A^(2*p) := by positivity
    rcases max_cases |S Y| |δ| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, Even.pow_abs (even_two_mul p)] <;> linarith
  refine (integral_mono i1 ((i2.add (integrable_const _)).const_mul _) h6).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_add' i2 (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [h4 p hp]

theorem fresh_flag {l : ℕ} (hl : l ∈ Finset.Ico (k-16^m) (k+16^m)) (h400 : A = 400 * (wid σ * top f')) :
    (freshLaw f n N k (16^m)).real {Y | A < |noi f (fresh N k (16^m) X Y) N l|} ≤ 1/8 := by
  have hprob := w.fresh_prob
  obtain ⟨S, δ, -, h2, h3, h4, h5⟩ := fresh_cell w hA hm hX hl
  have ht := top_ge f'
  have hq := wid_ge σ
  have hqt : 2 ≤ wid σ * top f' := by nlinarith
  have hA0 : 0 < A := by rw [h400]; linarith
  have h6 := even_tail (S := S) (p := 1) (x := 3/8*A) (h2 (fun y => y^(2*1)) (by fun_prop))
    (by positivity) (h4 1 one_ne_zero)
  have h7 : (freshLaw f n N k (16^m)).real {Y | A < |noi f (fresh N k (16^m) X Y) N l|} ≤
      (freshLaw f n N k (16^m)).real {Y | 3/8*A ≤ |S Y|} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_inside w] with Y hY h
    have h : A < |noi f (fresh N k (16^m) X Y) N l| := h
    rw [h5 Y hY] at h
    have := abs_add_le (S Y) δ
    change 3/8*A ≤ |S Y|
    linarith
  refine h7.trans (h6.trans ?_)
  rw [div_le_iff₀ (by positivity)]
  norm_num [Nat.factorial]
  have k1 : wid σ * A ≤ A^2/800 := by
    have : 800 * wid σ ≤ A := by rw [h400]; nlinarith
    have := mul_le_mul_of_nonneg_right this hA0.le
    linarith [sq A]
  have k2 : wid σ * top f' = A/400 := by rw [h400]; ring
  rw [mul_add, k2]
  have : 800 ≤ A := by rw [h400]; linarith
  nlinarith

theorem fresh_wsq : Integrable (fun Y => wsq k (16^m) (noi f (fresh N k (16^m) X Y) N))
      (freshLaw f n N k (16^m)) ∧
    ∫ Y, wsq k (16^m) (noi f (fresh N k (16^m) X Y) N) ∂freshLaw f n N k (16^m) ≤
      2*((16^m:ℕ):ℝ) * cfr f' σ A 1 := by
  have h := fun l (hl : l ∈ Finset.Ico (k-16^m) (k+16^m)) =>
    fresh_pow w hA hm hX hl one_ne_zero
  simp only [mul_one] at h
  simp only [wsq_eq]
  refine ⟨integrable_finsetSum _ fun l hl => (h l hl).1, ?_⟩
  rw [integral_finsetSum _ fun l hl => (h l hl).1]
  refine (Finset.sum_le_sum fun l hl => (h l hl).2).trans (le_of_eq ?_)
  have := w.left
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show k + 16^m - (k - 16^m) = 2*16^m by omega]
  push_cast; ring

/-- Constant for the size of the new noise. -/
def csz (f' : ℝ → ℝ) (σ : ℝ) (A : ℝ) : ℝ := 8 * (cfr f' σ A 1 + 1)

omit w hA hm hX in
/-- Not flagged, and no large noise. -/
def tameSet (f f' : ℝ → ℝ) (σ : ℝ) (n N : ℕ) (A : ℝ) (k m : ℕ) : Set (Fin n → ℝ) :=
  {Z | mark A (noi f Z N) k = 0 ∧ wsq k (16^m) (noi f Z N) ≤ csz f' σ A * ((16^m:ℕ):ℝ)}

omit w hA hm hX in
theorem mark_meas (f : ℝ → ℝ) (n N : ℕ) (A : ℝ) (k : ℕ) :
    Measurable fun Z : Fin n → ℝ => mark A (noi f Z N) k := by
  have hz' (l : ℕ) : Measurable fun Z : Fin n → ℝ => noi f Z N l :=
    (measurable_pi_apply l).comp (noi_meas f n N)
  unfold mark
  exact Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite
    ((measurableSet_lt measurable_const (continuous_abs.measurable.comp (hz' _))).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hz' _)))) measurable_const measurable_const)

omit w hA hm hX in
theorem tameSet_meas (f f' : ℝ → ℝ) (σ : ℝ) (n N : ℕ) (A : ℝ) (k m : ℕ) :
    MeasurableSet (tameSet f f' σ n N A k m) :=
  MeasurableSet.inter (s₁ := {Z : Fin n → ℝ | mark A (noi f Z N) k = 0})
    (s₂ := {Z : Fin n → ℝ | wsq k (16^m) (noi f Z N) ≤ csz f' σ A * ((16^m:ℕ):ℝ)})
    (measurableSet_eq_fun (mark_meas f n N A k) measurable_const)
    (measurableSet_le ((wsq_measurable _ _).comp (noi_meas f n N)) measurable_const)

theorem good_half (h400 : A = 400 * (wid σ * top f')) :
    1/2 ≤ (freshLaw f n N k (16^m)).real {Y | fresh N k (16^m) X Y ∈ tameSet f f' σ n N A k m} := by
  have hprob := w.fresh_prob
  have h1 := w.left
  have h2 := w.pos
  set ρ := freshLaw f n N k (16^m)
  set Zn : (Fin n → ℝ × ℝ) → ℕ → ℝ := fun Y => noi f (fresh N k (16^m) X Y) N
  have hR0 : (0:ℝ) < ((16^m:ℕ):ℝ) := by exact_mod_cast h2
  have hc := cfr_nonneg f' σ hA 1
  obtain ⟨i1, m1⟩ := fresh_wsq w hA hm hX
  have t1 := fresh_flag w hA hm hX (l := k-1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h400
  have t2 := fresh_flag w hA hm hX (l := k) (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h400
  have t3 : ρ.real {Y | csz f' σ A * ((16^m:ℕ):ℝ) ≤ wsq k (16^m) (Zn Y)} ≤ 1/4 := by
    have hpos : 0 < csz f' σ A * ((16^m:ℕ):ℝ) := by unfold csz; positivity
    have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all ρ fun Y => wsq_nonneg k (16^m) (Zn Y)) i1
      (csz f' σ A * ((16^m:ℕ):ℝ))
    refine le_of_mul_le_mul_left ((h3.trans m1).trans ?_) hpos
    unfold csz; nlinarith
  have hsub : {Y | fresh N k (16^m) X Y ∈ tameSet f f' σ n N A k m}ᶜ ⊆
      ({Y | A < |Zn Y (k-1)|} ∪ {Y | A < |Zn Y k|}) ∪
        {Y | csz f' σ A * ((16^m:ℕ):ℝ) ≤ wsq k (16^m) (Zn Y)} := by
    intro Y hY
    simp only [tameSet, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hY
    rcases hY with hY | hY
    · left
      unfold mark at hY
      split_ifs at hY with h3 h4
      · exact absurd rfl hY
      · exact h4
      · exact absurd rfl hY
    · exact Or.inr hY.le
  have hmeas : MeasurableSet {Y | fresh N k (16^m) X Y ∈ tameSet f f' σ n N A k m} :=
    (fresh_meas N k (16^m) X) (tameSet_meas f f' σ n N A k m)
  have h4 := (measureReal_mono (μ := ρ) hsub).trans (measureReal_union_le _ _)
  have h5 := measureReal_union_le (μ := ρ) {Y | A < |Zn Y (k-1)|} {Y | A < |Zn Y k|}
  rw [probReal_compl_eq_one_sub hmeas] at h4
  linarith

end OracleCount.MenuOrder
