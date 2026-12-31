import LocalMinimax.Block

/-! # The risk over all blocks

`many_blocks`: if every block satisfies the conditions of `Base.block_risk`, then each estimator has a risk
of at least ∑ V² l (1/10 - δ) at one of the alternatives. -/

open Set MeasureTheory Function
open scoped ENNReal NNReal
noncomputable section
namespace OracleCount.LocalMinimax
open GeneralPilot

/-- The mean integrated squared error of an estimator on [0,1] under the density g, finite or not. -/
def risk {n : ℕ} (est : (Fin n → ℝ) → ℝ → ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, (∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal ((est X x - g x)^2)) ∂sampleLaw g n

/-- Choosing one coordinate again does not change the mean. -/
theorem sum_update {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (g : (ι → Fin 5) → ℝ≥0∞) :
    ∑ θ, ∑ k, g (update θ i k) = 5 * ∑ θ, g θ := by
  have h1 : ∑ z : (ι → Fin 5) × Fin 5, g (update z.1 i z.2) = ∑ z : (ι → Fin 5) × Fin 5, g z.1 := by
    let e : (ι → Fin 5) × Fin 5 → (ι → Fin 5) × Fin 5 := fun z => (update z.1 i z.2, z.1 i)
    have he : Involutive e := fun z => by simp [e]
    exact Fintype.sum_equiv he.toPerm _ _ fun z => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  rw [h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by simp

theorem Base.many_blocks : ∃ η : ℝ, 0 < η ∧ η ≤ 1/1000 ∧ ∀ {ι : Type} [Fintype ι]
    {F : ℝ → ℝ} {lo hi lam δ h : ℝ} {B : Blocks ι} {n : ℕ}, Base F lo hi lam →
    0 < δ → δ ≤ η → 0 ≤ h → (∀ i, B.l i ≤ h) → lam*h ≤ η → hi*h ≤ η → 1 ≤ η*n →
    (∀ i, StrictMonoOn F (Icc (B.a i) (B.a i + B.l i)) ∨
      StrictAntiOn F (Icc (B.a i) (B.a i + B.l i))) →
    (∀ i, n * (rise F B i * B.l i)^2 ≤ η) → (∀ i, |n * (rootRise F B i ^ 2 * B.l i) - 8/5| ≤ η) →
    ∀ (est : (Fin n → ℝ) → ℝ → ℝ), Measurable (uncurry est) →
      ∃ θ, ENNReal.ofReal (∑ i, rise F B i ^ 2 * B.l i * (1/2 - 4*δ)/5) ≤ risk est (alt F B δ θ) := by
  classical
  obtain ⟨η, h1, h2, main⟩ := Base.block_risk
  refine ⟨η, h1, h2, ?_⟩
  intro ι _ F lo hi lam δ h B n H h0 hδ hh hB hlam hhi hn hF hV hR est hest
  let g (i : ι) (θ : ι → Fin 5) : ℝ≥0∞ := ∫⁻ X, (∫⁻ x in Ioc (B.a i) (B.a i + B.l i),
    ENNReal.ofReal ((est X x - alt F B δ θ x)^2)) ∂sampleLaw (alt F B δ θ) n
  let β (i : ι) : ℝ := rise F B i ^ 2 * B.l i * (1/2 - 4*δ)/5
  have hβ (i : ι) : 0 ≤ β i := by
    have := (B.pos i).le
    have : 0 ≤ 1/2 - 4*δ := by linarith
    positivity
  have hone (i : ι) : ∑ _θ : ι → Fin 5, ENNReal.ofReal (β i) ≤ ∑ θ, g i θ := by
    have a1 : ∑ _θ : ι → Fin 5, 5 * ENNReal.ofReal (β i) ≤ 5 * ∑ θ, g i θ := by
      rw [← sum_update i (g i)]
      refine Finset.sum_le_sum fun θ _ => le_trans (le_of_eq ?_)
        (main H h0 hδ hh hB hlam hhi hn (hF i) (hV i) (hR i) θ est hest)
      rw [show (5:ℝ≥0∞) = ENNReal.ofReal 5 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [β]; ring
    rw [← Finset.mul_sum] at a1
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp a1
  have hrisk (θ : ι → Fin 5) : ∑ i, g i θ ≤ risk est (alt F B δ θ) := by
    have hm : Measurable (alt F B δ θ) := (H.alt_cont h0 θ).measurable
    have : IsProbabilityMeasure (densLaw (alt F B δ θ)) := (H.alt_h1 h0 _).prob
    have hm2 : Measurable fun z : (Fin n → ℝ) × ℝ =>
        ENNReal.ofReal ((est z.1 z.2 - alt F B δ θ z.2)^2) :=
      ((hest.sub (hm.comp measurable_snd)).pow_const 2).ennreal_ofReal
    simp only [g]
    rw [← lintegral_finsetSum _ fun i _ => hm2.lintegral_prod_right', risk]
    refine lintegral_mono fun X => ?_
    have e (r : ι → ℝ≥0∞) : ∑ c, r c = ∑' c, r c := (tsum_fintype r).symm
    beta_reduce
    rw [e]
    refine (lintegral_iUnion (s := fun i => Ioc (B.a i) (B.a i + B.l i)) (fun i => measurableSet_Ioc)
      (fun i j hij => ?_) _).symm.trans_le (lintegral_mono_set (iUnion_subset fun i x hx =>
        ⟨(B.lo i).trans_lt hx.1, hx.2.trans (B.hi i)⟩))
    change Disjoint (Ioc _ _) (Ioc _ _)
    rw [Set.disjoint_left]
    intro x hx hy
    rcases B.disj i j hij with h | h <;> linarith [hx.1, hx.2, hy.1, hy.2]
  by_contra hcon
  push Not at hcon
  have h3 : ∑ θ, risk est (alt F B δ θ) < ∑ _θ : ι → Fin 5, ENNReal.ofReal (∑ i, β i) :=
    ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ _ => hcon θ
  refine absurd h3 (not_lt.mpr ?_)
  calc _ = ∑ i, ∑ _θ : ι → Fin 5, ENNReal.ofReal (β i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun θ _ => ENNReal.ofReal_sum_of_nonneg fun i _ => hβ i
    _ ≤ ∑ i, ∑ θ, g i θ := Finset.sum_le_sum fun i _ => hone i
    _ = ∑ θ, ∑ i, g i θ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun θ _ => hrisk θ

end OracleCount.LocalMinimax
