module
public import Penalised.ClockFreeze
public import Penalised.ClockDrift
public import Penalised.ClockFit
public import Penalised.ClockTail
public import Penalised.UniformBridge
import Mathlib.Tactic

/-! Positive-patch empirical coupling, equation (15) of the H¹ notes.
A vector of upper bounds avoids any measurability assumption on a continuum
of empirical cut locations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem sum_error {k J : ℕ} {w ε : ℝ} {E D : Fin k → ℝ}
    (hJ : 0 < J) (he : 0 < ε) (hk : w*k ≤ 1)
    (hE : w * ∑ i, E i ≤ ε/9) (hD : w * ∑ i, D i ^ 2 ≤ ε/9/(J:ℝ)^2) :
    w * ∑ i, 3 * ((√(ε/9))^2 + E i + (J:ℝ)^2 * D i^2) ≤ ε := by
  rw [Real.sq_sqrt (by positivity),← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have h := (le_div_iff₀ (by positivity : 0 < (J:ℝ)^2)).mp hD
  linarith [mul_le_mul_of_nonneg_right hk he.le]

def goodApprox {n k : ℕ} (f : ℝ → ℝ) (x : Fin k → ℝ) (w : ℝ) (J : ℕ)
    (X : Fin n → ℝ) (P : Fin k → Path) (ε : ℝ) : Prop :=
  ∃ R : Fin k → ℝ, w * (∑ i, R i) ≤ ε ∧
    ∀ i, ∀ t ∈ Icc (0:ℝ) J,
      |empiricalPath X (x i) w (f (x i)) t -
        observation (P i) (blockSlope f n (x i) w J) t|^2 ≤ R i

theorem empirical_coupling {f : ℝ → ℝ} {c a ε η : ℝ} {J : ℕ}
    {w : ℕ → ℝ} {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}
    (hf : H1Density f) (hc : 0 < c) (ha : 0 < a) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, (∀ i, 0 ≤ x n i) ∧ (∀ i, x n i+w n*J ≤ 1) ∧
      (∀ i, a ≤ f (x n i)) ∧ (∀ i j, i<j → x n i+w n*J ≤ x n j))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (P : Fin (k n) → Ω → Path),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
        (∀ i, HasLaw (P i) wiener μ) ∧
        iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ ∧
        μ.real {ω | ¬goodApprox f (x n) (w n) J (X ω) (fun i => P i ω) ε} ≤ η := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hw₀ : Tendsto w atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hw.div_atTop ht).congr' ?_,?_⟩
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_div_cancel_left₀ _ (by positivity)
    · filter_upwards [width_window hc zero_lt_one hw] with n hn using hn.2.1
  filter_upwards [width_window hc zero_lt_one hw,hx,
    uniform_bridge hf hc ha hw (by positivity : 0 < √(ε/9)) (half_pos hη),
    hw₀.eventually (freeze_clock hf hJ ha (by positivity : 0 < ε/9*(η/2))),
    clockDrift hf hc ha hJ hw hx (by positivity : 0 < ε/9/(J:ℝ)^2)]
    with n hn hxb hbridge hfreeze hdrift
  obtain ⟨hl,hr,hF,ho⟩ := hxb
  obtain ⟨Ω,m,μ,prob,X,W,hX,hW,hb⟩ := hbridge
  obtain ⟨P,E,hp,hind,hi,herr⟩ := hfreeze Ω μ W hW (k n) (x n) hl hr hF ho
  obtain ⟨D,hD,hd⟩ := hdrift
  have hpos := hn.2.1
  have hk := block_count hJ hpos hl hr ho
  have htail := clock_tail hpos hk (by positivity : 0 < ε/9) (half_pos hη) hi (by
    filter_upwards [herr] with ω hω i
    exact (sq_nonneg _).trans (hω i 0 ⟨le_rfl,by positivity⟩))
  refine ⟨Ω,m,μ,prob,X,P,hX,hp,hind,?_⟩
  refine le_trans ?_ ((add_le_add hb htail).trans_eq (add_halves η))
  refine le_trans ?_ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [herr] with ω hω hbad
  by_contra hno
  obtain ⟨h1,h2⟩ := not_or.mp hno
  apply hbad
  refine ⟨_,sum_error (E := fun i => E i ω) hJ he hk (le_of_not_gt h2) hD,fun i =>
    observation_error (X := X ω) (b := bridgeAt (fun s => W s ω))
      hf (hl i) hpos (hr i) ?_ (hω i) (hd i)⟩
  intro t ht'
  exact le_of_not_gt fun hgt => h1 ⟨_,_,_,hl i,hF i,ht'.1,
    le_trans (by have := ht'.2; gcongr) (hr i),hgt⟩

end OracleCount.Penalised.Local
