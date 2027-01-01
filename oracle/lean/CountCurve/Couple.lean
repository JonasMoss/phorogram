import CountCurve.Insert
import Penalised.ErrorCoupling
import Penalised.ErrorLoss

/-! # The sample and Brownian blocks on one space, for all tilings at once -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk

variable {n k J : ℕ} {f : ℝ → ℝ} {x A S : Fin k → ℝ}
    {X : Fin n → ℝ} {Ω : Type} {P : Fin k → Ω → Path} {ω : Ω} {w d ε : ℝ}

/-- The costs of all tilings of the blocks are close to Brownian costs. -/
def CloseAll (f : ℝ → ℝ) (x : Fin k → ℝ) (w : ℝ) (J : ℕ)
    (X : Fin n → ℝ) (P : Fin k → Ω → Path) (ω : Ω) (ε : ℝ) : Prop :=
  ∀ q : ℝ, |q| ≤ 1/2 → ∀ l : Fin k → List Bin, (∀ i, Tiles 0 J (l i)) →
    |fittedSum f X x w 0 q l - w * ∑ i, f (x i) *
      (total (cost (P i ω) (blockSlope f n (x i) w J) 0 q) (l i) -
        baseline (P i ω) (blockSlope f n (x i) w J) 0 J)| ≤ ε

theorem closeAll_of_paths (hf : H1Density f) (hn : 0 < n) (hw : 0 < w)
    (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i+w*J ≤ 1) (hF : ∀ i, 0 < f (x i))
    (hgood : goodApprox f x w J X (fun i => P i ω) (d/2))
    (hS : w * (∑ i, S i ^ 2) ≤ d/2)
    (hsig : ∀ i, ∀ t ∈ Icc (0:ℝ) J,
      |truePath f n (x i) w (f (x i)) t - blockSlope f n (x i) w J*t| ≤ S i)
    (hA : ∀ i, 0 ≤ A i)
    (hZ : ∀ i, ∀ t ∈ Icc (0:ℝ) J,
      |observation (P i ω) (blockSlope f n (x i) w J) t| ≤ A i)
    (hb : ∀ i, ∀ t ∈ Icc (0:ℝ) J, |blockSlope f n (x i) w J*t| ≤ A i)
    (hbound : ∀ δ : Fin k → ℝ, (∀ i, 0 ≤ δ i) → w*(∑ i, δ i ^ 2) ≤ d →
      sumError (f ∘ x) A δ w 0 n J ≤ ε) :
    CloseAll f x w J X P ω ε := by
  obtain ⟨R,hR,hY⟩ := hgood
  have hpos (i) : 0 ≤ R i := (sq_nonneg _).trans (hY i 0 ⟨le_rfl,by positivity⟩)
  let δ := fun i => √(R i + S i ^ 2)
  have hd (i) : 0 ≤ δ i := Real.sqrt_nonneg _
  have hsum : w*(∑ i, δ i ^ 2) ≤ d := by
    have he (i) : δ i ^ 2 = R i + S i ^ 2 := Real.sq_sqrt (add_nonneg (hpos i) (sq_nonneg _))
    simp only [he,Finset.sum_add_distrib,mul_add]
    linarith
  intro q hq l ht
  refine le_trans ?_ (hbound δ hd hsum)
  unfold fittedSum sumError
  rw [← mul_sub,abs_mul,abs_of_pos hw,← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) hw.le
  refine (ht i).empiricalBlockCost_bound hn hw (hF i) (hA i) (hd i) hq ?_ ?_ ?_ (hZ i) (hb i)
  · apply continuousOn_const.mul
    apply ContinuousOn.sub _ continuousOn_const
    apply hf.ac.continuousOn.comp (show ContinuousOn (fun t => x i+w*t) _ by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one]
    exact ⟨by have := hl i; have := ht.1; dsimp; positivity,
      le_trans (by have := ht.2; dsimp; gcongr) (hr i)⟩
  · intro t ht
    exact Real.le_sqrt_of_sq_le ((hY i t ht).trans (le_add_of_nonneg_right (sq_nonneg _)))
  · intro t ht
    exact (hsig i t ht).trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (hpos i)))

theorem close_coupling {f : ℝ → ℝ} {c a ε η : ℝ} {J : ℕ}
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
        μ.real {ω | ¬CloseAll f (x n) (w n) J (X ω) P ω ε} ≤ η := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  have hm : 0 < M+1 := by linarith [(norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)]
  obtain ⟨K,hK,hA⟩ := envelope_tight hf hc ha hJ hw (half_pos hη)
  obtain ⟨d,hd,hbudget⟩ := sumError_small (p := 0) hc hm hK hJ hw he
  filter_upwards [hx,width_window hc zero_lt_one hw,hA,hbudget,
    empirical_coupling hf hc ha hJ hw hx (half_pos hd) (half_pos hη),
    clockDrift hf hc ha hJ hw hx (half_pos hd)] with n h hn henv hcost hcpl hsig
  obtain ⟨hl,hr,hF,ho⟩ := h
  obtain ⟨Ω,m,μ,prob,X,P,hX,hP,hi,hgood⟩ := hcpl
  obtain ⟨S,hS,hs⟩ := hsig
  have hpos := hn.2.1
  have hcap (i) : 0 < f (x n i) ∧ f (x n i) ≤ M+1 := by
    have hmem : x n i ∈ Icc (0:ℝ) 1 :=
      ⟨hl i,(le_add_of_nonneg_right (by positivity : 0 ≤ w n*J)).trans (hr i)⟩
    have hv := hM _ hmem
    rw [ext_eq hmem,Real.norm_eq_abs] at hv
    exact ⟨ha.trans_le (hF i),by linarith [le_abs_self (f (x n i))]⟩
  have htail := henv hP (x n) hl hr hF ho
  refine ⟨Ω,m,μ,prob,X,P,hX,hP,hi,?_⟩
  refine le_trans ?_ ((add_le_add hgood htail).trans_eq (add_halves η))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hbad
  by_contra hno
  obtain ⟨h1,h2⟩ := not_or.mp hno
  simp only [mem_ofPred_eq,not_not] at h1 h2
  obtain ⟨A,hAs,hAp,hZ,hb⟩ := h2
  apply hbad
  refine closeAll_of_paths hf (by have := hn.1; omega) hpos hl hr
    (fun i => (hcap i).1) h1 hS hs hAp hZ hb ?_
  intro δ hδ hδs
  exact hcost (block_count hJ hpos hl hr ho) hcap hAp hδ hAs hδs

end OracleCount.CountCurve
