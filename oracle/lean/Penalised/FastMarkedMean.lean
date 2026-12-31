module
public import Penalised.FastMarkedSum
public import Penalised.FastEndpointPrice
import Mathlib.Tactic

/-! Expectation bounds for the short loss and its weighted-count approximation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedMean
open Real MeasureTheory Set Filter Topology MarkedBase MarkedSum
open scoped Classical

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {fit : (Fin n → ℝ) → Bins} {f v : ℝ → ℝ}
    {I J : Set ℝ} {M H C ε K L w h d γ : ℝ}

theorem average {Y A R : (Fin n → ℝ) → ℝ} {S : Finset ℤ} {F : ℤ → Set (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} (hm : MeasurableSet E) (hL : 0 < L)
    (hk : 0 ≤ K) (hy : Integrable Y μ) (ha : Integrable A μ)
    (hr : Integrable R μ) (hn : ∀ X, 0 ≤ R X)
    (hbound : ∀ᵐ X ∂μ, 0 ≤ A X ∧ |Y X| ≤ C ∧
      (X ∉ E → |Y X| ≤ A X + K*(((RawSparse.failed S F X).card:ℝ)+R X/L))) :
    (∫ X, |Y X| ∂μ) ≤ (∫ X, A X ∂μ) + K*((∑ i ∈ S, μ.real (F i)) + (∫ X, R X ∂μ)/L)
      + C*μ.real E := by
  have hs : ∀ᵐ X ∂μ, RawSparse.failed S F X ⊆ S ∧
      ∀ k ∈ RawSparse.failed S F X, X ∈ F k :=
    Eventually.of_forall fun _ => ⟨fun _ hi => (RawSparse.mem_failed.mp hi).1,
      fun _ hi => (RawSparse.mem_failed.mp hi).2⟩
  obtain ⟨N,hN,hcard,hmean⟩ := ShapeAbsorb.card_envelope S F hs
  have hi : Integrable (fun X => K*(N X+R X/L)) μ := (hN.add (hr.div_const L)).const_mul K
  have hj : Integrable (fun X => C*E.indicator (1 : (Fin n → ℝ) → ℝ) X) μ :=
    ((integrable_const (1:ℝ) (μ := μ)).indicator hm).const_mul C
  have hh : ∀ᵐ X ∂μ, |Y X| ≤ A X + K*(N X+R X/L) +
      C*E.indicator (1 : (Fin n → ℝ) → ℝ) X := by
    filter_upwards [hbound,hcard] with X hx hX
    by_cases he : X ∈ E
    · rw [indicator_of_mem he,Pi.one_apply,mul_one]
      have hp := (Nat.cast_nonneg _).trans hX
      have := hn X
      exact hx.2.1.trans (le_add_of_nonneg_left (add_nonneg hx.1 (by positivity)))
    rw [indicator_of_notMem he,mul_zero,add_zero]
    exact (hx.2.2 he).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hX le_rfl) hk))
  have hu := integral_mono_ae hy.abs ((ha.add hi).add hj) hh
  simp only [Pi.add_apply] at hu
  have ha' : Integrable (fun X => A X + K*(N X+R X/L)) μ := ha.add hi
  rw [integral_add ha' hj,integral_add ha hi,integral_const_mul,
    integral_add hN (hr.div_const L),integral_div,integral_const_mul,integral_indicator_one hm,
    hmean] at hu
  exact hu

theorem total_int (obs : EventMeas.Observable fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hw : 0 < w) (hI : MeasurableSet I) (hmeas : Measurable v) (hM : 0 ≤ M)
    (hb : ∀ x ∈ I, |v x| ≤ M) (d : ℝ) :
    Integrable (fun X => MarkedSum.total v (fit X) d I) μ := by
  simp_rw [total_eq]
  refine RawWeight.total_int (RawMeas.single obs) hv hw (hmeas.indicator hI) (M := M) ?_ true d
  intro x _
  by_cases hx : x ∈ I
  · rw [indicator_of_mem hx]
    exact hb _ hx
  rw [indicator_of_notMem hx,abs_zero]
  exact hM

theorem rough (hL : 1 ≤ L) (hw : 0 < w) (hN : 1 ≤ (n:ℝ)*w) (hM : 0 ≤ M)
    (hv : ∀ x ∈ I, |v x| ≤ M) {D : Bins} (hd : Valid w D)
    {X : Fin n → ℝ} (hX : |loss γ f X D d J| ≤ H) :
    |(n:ℝ)/L * loss γ f X D d J - MarkedSum.total v D d I| ≤ (n:ℝ)*H + n*M := by
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hL))]
    exact mul_le_mul (div_le_self (Nat.cast_nonneg _) hL) hX (abs_nonneg _) (Nat.cast_nonneg _)
  have hc : ((bins D d I).card:ℝ) ≤ n :=
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans
      ((mul_le_mul_iff_left₀ hw).mp (hd.card_mul_le.trans hN))
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  exact (Finset.sum_le_sum (g := fun _ => M) (fun _ hi =>
    hv _ (Finset.mem_filter.mp hi).2.2)).trans (by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hM)

def countMean (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (h L : ℝ) (I : Set ℝ) (v : ℝ → ℝ) :=
  ∫ X, MarkedSum.total v (fit X) (h/L^6) I ∂μ

theorem mean_eq (f : ℝ → ℝ) (fit : (Fin n → ℝ) → Bins) (h L p q : ℝ) (v : ℝ → ℝ) :
    countMean (ScanPooled.data f n) fit h L (Icc p q) v =
      EndpointShort.starts f fit h L p q v := by
  unfold countMean
  simp_rw [total_eq]
  rfl

/-- The mean distance of the scaled short loss from the scaled weighted count. -/
def spread (γ : ℝ) (f : ℝ → ℝ) (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (h L : ℝ) (I J : Set ℝ) (v : ℝ → ℝ) :=
  h * ∫ X, |(n:ℝ)/L*loss γ f X (fit X) (h/L^6) J - MarkedSum.total v (fit X) (h/L^6) I| ∂μ

theorem compare {R : (Fin n → ℝ) → ℝ} {E : Set (Fin n → ℝ)}
    {S : Finset ℤ} {F : ℤ → Set (Fin n → ℝ)}
    (hf : Continuous f) (hg : 0 ≤ γ) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hmeas : Measurable v) (hM : 0 ≤ M) (hv : ∀ x ∈ I, |v x| ≤ M)
    (obs : EventMeas.Observable fit μ) (hd : ∀ᵐ X ∂μ, Valid w (fit X))
    (hh : 0 < h) (hL : 1 ≤ L) (hw : 0 < w) (hN : 1 ≤ (n:ℝ)*w)
    (hH : ∀ (X : Fin n → ℝ) D, Valid w D → |loss γ f X D (h/L^6) J| ≤ H)
    (hm : MeasurableSet E) (hr : Integrable R μ) (hn : ∀ X, 0 ≤ R X)
    (hk : 0 ≤ K) (he : 0 ≤ ε)
    (hb : ∀ᵐ X ∂μ, X ∉ E →
      |(n:ℝ)/L*loss γ f X (fit X) (h/L^6) J - MarkedSum.total v (fit X) (h/L^6) I| ≤
        ε*MarkedSum.total (fun _ => 1) (fit X) (h/L^6) I +
          K*(((RawSparse.failed S F X).card:ℝ)+R X/L)) :
    |expected γ f μ fit h L J - h*countMean μ fit h L I v| ≤ spread γ f μ fit h L I J v ∧
    spread γ f μ fit h L I J v ≤ ε*(h*countMean μ fit h L I (fun _ => 1)) + h*(K*((∑ i ∈ S, μ.real (F i)) +
        (∫ X, R X ∂μ)/L) + ((n:ℝ)*H+n*M)*μ.real E) := by
  have hl := (MarkedCrude.integrable hf hg hJ obs hd hH).const_mul ((n:ℝ)/L)
  have ht := total_int obs hd hw hI hmeas hM hv (h/L^6)
  have ho := total_int (v := fun _ => 1) obs hd hw hI measurable_const zero_le_one
    (fun _ _ => by simp) (h/L^6)
  have hi : Integrable (fun X => (n:ℝ)/L*loss γ f X (fit X) (h/L^6) J -
      MarkedSum.total v (fit X) (h/L^6) I) μ := hl.sub ht
  have hresult := average (S := S) (F := F) hm (zero_lt_one.trans_le hL) hk hi
    (ho.const_mul ε) hr hn (by
      filter_upwards [hd,hb] with X hX hx
      exact ⟨by rw [MarkedSum.one]; positivity,rough hL hw hN hM hv hX (hH X _ hX),hx⟩)
  rw [integral_const_mul] at hresult
  refine ⟨?_,(mul_le_mul_of_nonneg_left hresult hh.le).trans_eq (by unfold countMean; ring)⟩
  have habs := abs_integral_le_integral_abs (μ := μ) (f := fun X =>
    (n:ℝ)/L*loss γ f X (fit X) (h/L^6) J - MarkedSum.total v (fit X) (h/L^6) I)
  rw [integral_sub hl ht,integral_const_mul] at habs
  unfold expected countMean spread
  rw [integral_const_mul, mul_assoc,← mul_sub,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left habs hh.le

end OracleCount.Penalised.Extreme.Fast.MarkedMean
