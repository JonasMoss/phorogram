module
public import Penalised.FastMarkedMeas
public import Penalised.FastSmooth
public import Penalised.FastShapeHeight
import Mathlib.Tactic

/-! Polynomial control of the selected loss, including exceptional samples. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedCrude
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {γ w d : ℝ} {J : Set ℝ} {X : Fin n → ℝ} {D : Bins}

theorem nonneg (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) (hg : 0 ≤ γ)
    (hn : 2 ≤ n) {e : ℝ × ℝ} (he : Bias.Inside e) : 0 ≤ MarkedBase.cell γ f X e := by
  apply intervalIntegral.integral_nonneg he.2.1.le
  intro t ht
  have hx := hp t (Icc_subset_Icc he.1 he.2.2 ht)
  have hy : 0 ≤ sampleHeight X e.1 e.2 :=
    div_nonneg (mass_bounds X e.1 e.2).1 (sub_nonneg.mpr he.2.1.le)
  rcases hg.eq_or_lt with h|h
  · subst γ
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [mix,↓reduceIte]
    exact dev_nn hx ((by positivity : 0 < 1/(n:ℝ)).trans_le (blend_floor hn hy))
  · exact power_nonneg h hx (by simpa [mix,h.ne',mixHeight] using hy)

theorem subset (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) (hg : 0 ≤ γ)
    (hn : 2 ≤ n) (hv : Valid w D) :
    0 ≤ loss γ f X D d J ∧ loss γ f X D d J ≤ powerLoss γ (mix γ n) f X D := by
  have hm (e) (he : e ∈ D) := nonneg (X := X) hp hg hn (e := e) (hv.1.proper e he)
  exact ⟨Finset.sum_nonneg fun e he => hm e (Finset.mem_filter.mp he).1,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ => hm e he⟩

theorem polynomial {ι : Type*} {l : Filter ι} {N : ι → ℕ} {L h W : ι → ℝ}
    (r : Regime l N L h W) (hf : Dens f g) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hg : 0 ≤ γ) :
    ∃ C > (0:ℝ), ∃ k : ℕ, ∀ᶠ i in l, ∀ (X : Fin (N i) → ℝ) (D : Bins) (d : ℝ) (J : Set ℝ),
      Valid (W i) D → |loss γ f X D d J| ≤ C * (N i:ℝ)^k := by
  have hn := r.size.eventually (eventually_ge_atTop 2)
  have hw := ShapeHeight.eventually_size r zero_lt_one 0
  rcases hg.eq_or_lt with hγ|hγ
  · subst γ
    let C := 2*(∫ t in (0:ℝ)..1, f t^2)+2
    refine ⟨|C|+1, by positivity, 1, ?_⟩
    filter_upwards [hn,hw] with i hN hW X D d J hv
    have hs := subset (X := X) (d := d) (J := J) hp (le_refl 0) hN hv
    rw [abs_of_nonneg hs.1,pow_one]
    refine hs.2.trans ?_
    simp only [mix,↓reduceIte]
    exact (smooth_crude (X := X) hf hp hN hW.1 hv).2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (Nat.cast_nonneg _))
  obtain ⟨k,hk⟩ := exists_nat_ge γ
  obtain ⟨y,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hf.cont.continuousOn
  refine ⟨2/(γ*(1+γ))*(1+γ), by positivity, k+1, ?_⟩
  filter_upwards [hn,hw,(tendsto_natCast_atTop_atTop.comp r.size).eventually
    (eventually_ge_atTop (f y))] with i hN hW hu X D d J hv
  have hs := subset (X := X) (d := d) (J := J) hp hg hN hv
  rw [abs_of_nonneg hs.1]
  exact hs.2.trans (power_loss_crude hf.cont hγ hp (fun t ht => (hmax ht).trans hu)
    (by exact_mod_cast (show 1 ≤ N i by omega)) hW.1 (by simp [mix,hγ.ne']) hv hk).2

theorem integrable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {fit : (Fin n → ℝ) → Bins} {M : ℝ} (hf : Continuous f) (hg : 0 ≤ γ)
    (hJ : MeasurableSet J) (obs : EventMeas.Observable fit μ)
    (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hm : ∀ (X : Fin n → ℝ) D, Valid w D → |loss γ f X D d J| ≤ M) :
    Integrable (fun X => loss γ f X (fit X) d J) μ := by
  refine (integrable_const M).mono'
    (MarkedMeas.selected hf hg hJ obs hv).aestronglyMeasurable ?_
  filter_upwards [hv] with X hX
  rw [Real.norm_eq_abs]
  exact hm X _ hX

end OracleCount.Penalised.Extreme.Fast.MarkedCrude
