module

public import PseudoRegular.GridControl
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real SharpRisk PriceLimit SharpCount.Mesh
open scoped Topology
local notation "Path" => C(unitInterval, ℝ)
open AlmostSure
variable {K j : ℕ} {d A δ τ t B ε : ℝ} {f : ℤ → (blockTimes j → ℝ) → ℝ}
    {X : ℝ → Path → ℝ} {Y : ℕ → Path} {W : ℝ → ℝ} {g : ℕ → ℝ}

/-- Error in the centered grid score, simultaneously at all offsets. -/
theorem ScoreFit.center (hf : ScoreFit X δ τ B f) (h : BlockScore X B)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ lgt τ) (hd : 0 < d) {y : Path}
    (hy : sampledValues j d g = blockValues j y) (z : ℝ) :
    let x := scoreLevel δ (z/√τ)
    |√τ * (X x y - scoreMean X x) -
      (gridScore δ τ d f g z - ∫ g', gridScore δ τ d f g' z ∂gaussLaw)| ≤
      √τ * (scoreErr X δ τ B f y + 3*B*exp (-(8*lgt τ))) := by
  dsimp only [scoreMean]
  rw [hf.mean_grid hd,gridScore,hy,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg τ)
  have h2 := abs_le.mp (scoreErr_all h hδ h1 hl f (z/√τ) y)
  have h3 := abs_le.mp (hf.mean_err h hδ h1 hl (z/√τ))
  rw [abs_le]
  constructor <;> linarith

theorem ScoreFit.total (hf : ScoreFit X δ τ B f) (h : BlockScore X B)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ lgt τ) (hd : 0 < d)
    (hy : ∀ k : ℕ, sampledValues j d (shft (k*4^j) g) = blockValues j (Y k))
    {G : Finset ℕ} (hg : G ⊆ Finset.range K) (z : ℕ → ℝ)
    (hE : (∑ k ∈ Finset.range K, scoreErr X δ τ B f (Y k)) ≤ 4*B*τ*K)
    (hτ : 0 < τ) :
    |(∑ k ∈ G, √τ * (X (scoreLevel δ (z k/√τ)) (Y k) - scoreMean X (scoreLevel δ (z k/√τ)))) -
      ∑ k ∈ G, (gridScore δ τ d f (shft (k*4^j) g) (z k) -
        ∫ g', gridScore δ τ d f g' (z k) ∂gaussLaw)| ≤ 7*B*√τ*(K*τ) := by
  have hb := zero_le_one.trans h.pos
  have hp : exp (-(8*lgt τ)) ≤ τ := by
    rw [← le_log_iff_exp_le hτ]
    unfold lgt at *
    linarith
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun k (_ : k ∈ G) =>
    hf.center h hδ h1 hl hd (hy k) (z k)).trans
  have h0 (k : ℕ) : 0 ≤ scoreErr X δ τ B f (Y k) :=
    (abs_nonneg _).trans (scoreErr_all h hδ h1 hl f 0 (Y k))
  apply (Finset.sum_le_sum_of_subset_of_nonneg hg
    (fun k _ _ => mul_nonneg (sqrt_nonneg _) (add_nonneg (h0 k) (by positivity)))).trans

  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left hp (show 0 ≤ (K:ℝ)*(3*B) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hE (sqrt_nonneg τ)
  linarith only [h3,mul_le_mul_of_nonneg_left h2 (sqrt_nonneg τ)]

theorem ScoreFit.control (hf : ScoreFit X δ τ B f) (h : BlockScore X B)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ lgt τ) (hd : 0 < d) (ht : 0 < τ)
    (hlen : ((4^j:ℕ):ℝ)*d = τ) (he : t + 7*B*√τ ≤ ε)
    (hy : ∀ k : ℕ, sampledValues j d (shft (k*4^j) g) = blockValues j (Y k))
    (hW : ∀ k : ℕ, path d g k = W (k*d))
    (hE : (∑ k ∈ Finset.range K, scoreErr X δ τ B f (Y k)) ≤ 4*B*τ*K)
    (hg : GridControl (gridScore δ τ d f) d A δ τ t (4^j) K g)
    {D : Bins} (hb : PartOn 0 (K*τ) D) (hc : mergeEnergy D W 0 (K*τ) ≤ 5*(K*τ)) :
    ScoreControl X A δ τ ε K W Y (mergeCurve D W) := by
  have hmul (k : ℕ) : ((k*4^j:ℕ):ℝ)*d = k*τ := by rw [Nat.cast_mul,mul_assoc,hlen]
  obtain ⟨hw,G,v,hG,hbad,hk,htot⟩ := hg _ (mergeCurve_curve hb hd hlen hc)
  let z := fun k => path d g (k*4^j) - v k
  refine ⟨?_,G,fun k => scoreLevel δ (z k/√τ),hG,hbad,?_,?_⟩

  · simpa only [startOffset,hW,hmul] using hw
  · intro k hkg
    have h2 := hk k hkg
    rw [hmul] at h2
    have h3 : |startOffset τ W (mergeCurve D W) k - z k/√τ| ≤ 2*δ := by
      rw [startOffset,← sub_div,abs_div,abs_of_pos (sqrt_pos.mpr ht),div_le_iff₀ (sqrt_pos.mpr ht)]
      unfold z
      rw [hW,hmul,sub_sub_sub_cancel_left,abs_sub_comm]
      exact h2
    linarith [abs_sub_le (startOffset τ W (mergeCurve D W) k) (z k/√τ) (scoreLevel δ (z k/√τ)),
      scoreLevel_close hδ (z k/√τ)]
  · have h2 := hf.total h hδ h1 hl hd hy hG z hE ht
    unfold z at h2 ⊢
    rw [abs_le] at h2 htot ⊢
    constructor <;> linarith only [h2,htot,
      mul_le_mul_of_nonneg_right he (show 0 ≤ K*τ by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℝ≥0 → Ω → ℝ}

def UniformScore (h : IsBrownianReal U P) (X : ℝ → Path → ℝ) (A δ τ ε : ℝ) :=
  PathSure P fun K ω => ∀ D : Bins, PartOn 0 (K*τ) D →
    mergeEnergy D (fun t => U t.toNNReal ω) 0 (K*τ) ≤ 5*(K*τ) →
    ScoreControl X A δ τ ε K (fun t => U t.toNNReal ω)
      (fun k => normWindow h (k*τ) τ ω) (mergeCurve D (fun t => U t.toNNReal ω))

theorem ScoreFit.uniform (hf : ScoreFit X δ τ B f) (h : BlockScore X B)
    (hu : IsBrownianReal U P) (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ lgt τ)
    (hd : 0 < d) (ht : 0 < τ) (hlen : ((4^j:ℕ):ℝ)*d = τ) (he : t + 7*B*√τ ≤ ε)
    (hg : Sure fun m g => GridControl (gridScore δ τ d f) d A δ τ t (4^j) (m/(4^j)) g) :
    UniformScore hu X A δ τ ε := by
  have := (hu.hasLaw_eval 0).isProbabilityMeasure
  have hb : 0 < B := one_pos.trans_le h.pos
  have hE : (∫ w, scoreErr X δ τ B f w ∂unitBrownianLaw) < 4*B*τ := by
    apply hf.mean.trans_lt
    have hp : exp (-(8*lgt τ)) ≤ τ := by
      rw [← le_log_iff_exp_le ht]
      unfold lgt at *
      linarith
    nlinarith

  have hlen' : (4:ℝ)^j*d = τ := by exact_mod_cast hlen
  have hs := pathSure_walk hu hd hg (show 0 < 4^j by positivity)
  have hs' := pathSure_windows hu ht hf.integrable hE
  apply (hs.and hs').mono
  filter_upwards with K
  filter_upwards [walkSample_path hu hd,ae_all_iff.mpr fun k : ℕ =>
    sampledValues_ae hu hd j (k*4^j)] with ω hw hy hh D hD hc
  obtain ⟨hg,hf'⟩ := hh
  rw [Nat.mul_div_cancel _ (by positivity)] at hg
  refine hf.control h hδ h1 hl hd ht hlen he ?_ hw hf' hg hD hc
  intro k
  simpa only [Nat.cast_mul,mul_assoc,hlen,hlen'] using hy k

/-- One constant controls the weighted occupation sum. For each fixed
score and tolerance the centered sum is small simultaneously for all
admissible curves, on an event of arbitrarily high probability. -/
theorem score_uniform (h : IsBrownianReal U P) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X : ℝ → Path → ℝ} {B δ ε : ℝ},
      BlockScore X B → 0 < δ → δ ≤ 1/2 → 0 < ε →
        ∀ᶠ τ : ℝ in 𝓝[>] 0, UniformScore h X A δ τ ε := by
  obtain ⟨A,hA,hh⟩ := grid_uniform
  refine ⟨A,hA,?_⟩
  intro X B δ ε hx hd hd' he
  have h1 := hh _ _ _ (hx.pos.trans (gridCap_le hx.pos)) hd hd' (half_pos he)
  have h2 : Tendsto (fun τ : ℝ => ε/2+7*B*√τ) (𝓝[>] 0) (𝓝 (ε/2)) := by
    simpa using ((continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      |>.const_mul (7*B) |>.const_add (ε/2))

  filter_upwards [h1,h2.eventually_le_const (half_lt_self he),Ioc_mem_nhdsGT one_pos]
    with τ hτ he' ht
  have hl := one_le_lgt ht.1.le ht.2
  obtain ⟨j,f,hf⟩ := (hx.fit δ hl).exists
  let d := τ / ((4^j:ℕ):ℝ)
  have hd0 : 0 < d := div_pos ht.1 (by positivity)
  have hlen : ((4^j:ℕ):ℝ)*d = τ := mul_div_cancel₀ _ (by positivity)
  have hd1 : δ ≤ 1 := by linarith
  exact hf.uniform hx h hd hd1 hl hd0 ht.1 hlen he' (hτ _ _ _ (by positivity)
    hd0 hlen (hf.local_grid hx hd hd1 hl hd0 (by exact_mod_cast hlen)))

end OracleCount.PseudoRegular
