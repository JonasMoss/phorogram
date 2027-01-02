module
public import Penalised.FastPowerBounds
public import Penalised.FastRealized
import Mathlib.Tactic

/-! A common loss for raw and uniformly smoothed empirical heights. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {γ a A m U K w r ε : ℝ} {n : ℕ} {D : Bins} {X : Fin n → ℝ}

def mixHeight (ε y : ℝ) := (1-ε)*y + ε

def powerLoss (γ ε : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) :=
  ∑ e ∈ D, ∫ t in e.1..e.2, powerDev γ (f t) (mixHeight ε (sampleHeight X e.1 e.2))

@[simp] theorem powerLoss_zero (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) :
    powerLoss γ 0 f X D = realized γ f X D := by
  simp [powerLoss,mixHeight,realized,powerDev]

private theorem mix_mem (he : ε ∈ Icc (0:ℝ) 1) {y : ℝ} (hy : y ∈ Icc m U)
    (h1 : 1 ∈ Icc m U) : mixHeight ε y ∈ Icc m U := by
  have h0 := sub_nonneg.mpr he.2
  unfold mixHeight
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hy.1 h0,mul_le_mul_of_nonneg_left h1.1 he.1]
  · linarith only [mul_le_mul_of_nonneg_left hy.2 h0,mul_le_mul_of_nonneg_left h1.2 he.1]

private theorem power_cont (hf : Continuous f) (hg : 0 ≤ γ) (y : ℝ) :
    Continuous (fun t => powerDev γ (f t) y) :=
  (((Bias.phi_cont hg).comp hf).sub continuous_const).sub
    (continuous_const.mul (hf.sub continuous_const))

theorem power_loss_crude (hf : Continuous f) (hg : 0 < γ)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) (hu : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ n)
    (hn : 1 ≤ (n:ℝ)) (hw : 1 ≤ n*w) (he : ε ∈ Icc (0:ℝ) 1)
    (hD : Valid w D) {k : ℕ} (hk : γ ≤ (k:ℝ)) :
    0 ≤ powerLoss γ ε f X D ∧ powerLoss γ ε f X D ≤
      (2/(γ*(1+γ))*(1+γ))*(n:ℝ)^(k+1) := by
  have hy (e) (h : e ∈ D) :
      mixHeight ε (sampleHeight X e.1 e.2) ∈ Icc (0:ℝ) n := by
    have ht := sub_pos.mpr (hD.1.proper e h).2.1
    have hm := mass_bounds X e.1 e.2
    exact mix_mem he ⟨div_nonneg hm.1 ht.le,(div_le_iff₀ ht).mpr
      (hm.2.trans (hw.trans (mul_le_mul_of_nonneg_left (hD.2 e h) (Nat.cast_nonneg _))))⟩
      ⟨zero_le_one,hn⟩
  constructor
  · apply Finset.sum_nonneg
    intro e h
    have ho := hD.1.proper e h
    exact intervalIntegral.integral_nonneg ho.2.1.le fun t ht => power_nonneg hg
      (hpos _ (Icc_subset_Icc ho.1 ho.2.2 ht)) (hy e h).1
  let J := (2/(γ*(1+γ))*(1+γ))*(n:ℝ)^(k+1)
  have eq : (∑ e ∈ D, ∫ _t in e.1..e.2, J) = J := by
    simpa using sum_integral_eq hD.1 (intervalIntegrable_const (c := J))
  refine le_trans ?_ eq.le
  apply Finset.sum_le_sum
  intro e h
  have ho := hD.1.proper e h
  refine intervalIntegral.integral_mono_on ho.2.1.le
    ((power_cont hf hg.le _).intervalIntegrable _ _) intervalIntegrable_const ?_
  intro t ht
  have hm := Icc_subset_Icc ho.1 ho.2.2 ht
  exact power_crude hg hn hk ⟨(hpos t hm).le,hu t hm⟩ (hy e h)

theorem power_range (hf : Continuous f) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (ha : 0 < a) (A : ℝ) :
    ∃ m U : ℝ, 0 < m ∧ 1 ∈ Icc m U ∧ m ≤ a/2 ∧ 2*A ≤ U ∧
      ∀ t ∈ Icc (0:ℝ) 1, f t ∈ Icc m U := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  obtain ⟨y,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  have := hp x hx
  refine ⟨min 1 (min (a/2) (f x)),max 1 (max (2*A) (f y)),by positivity,
    ⟨min_le_left _ _,le_max_left _ _⟩,(min_le_right _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),fun t ht => ?_⟩
  exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (hmin ht)),
    (show f t ≤ f y from hmax ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem power_loss_good (hf : Continuous f) (hs : Slopes f a A) (ha : 0 < a)
    (hg : 0 ≤ γ) (hm : 0 < m) (h1 : 1 ∈ Icc m U) (hm' : m ≤ a/2) (hu : 2*A ≤ U)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ Icc m U) (hK : 0 < K)
    (hk : ∀ t ∈ Icc m U, t^(γ-1) ≤ K)
    (hr : r ≤ 1/2) (hx : Relative f X w r) (hD : Valid w D) (he : ε ∈ Icc (0:ℝ) 1) :
    |powerLoss γ ε f X D - realized γ f X D| ≤ (2*K*U*U)*ε ∧
    realized γ f X D ≤ K*histLoss f X D := by
  have hU := zero_lt_one.trans_le h1.2
  have height (e) (h : e ∈ D) : sampleHeight X e.1 e.2 ∈ Icc m U := by
    obtain ⟨hl,hlr,hr'⟩ := hD.1.proper e h
    have hw := sub_pos.mpr hlr
    obtain ⟨hlo,hhi⟩ := hs _ _ hl hlr.le hr'
    have hp := (mul_pos ha hw).trans_le hlo
    obtain ⟨h₂,h₃⟩ := abs_le.mp ((hx _ _ hl hr' (hD.2 _ h)).trans hr)
    have l := (le_div_iff₀ hp).mp
      (show 1/2 ≤ sampleMass X e.1 e.2/(prim f e.2-prim f e.1) by linarith)
    have u := (div_le_iff₀ hp).mp
      (show sampleMass X e.1 e.2/(prim f e.2-prim f e.1) ≤ 2 by linarith)
    exact ⟨hm'.trans ((le_div_iff₀ hw).mpr (by linarith)),
      ((div_le_iff₀ hw).mpr (by linarith : sampleMass X e.1 e.2 ≤ 2*A*(e.2-e.1))).trans hu⟩
  constructor
  · let J := 2*K*U*U*ε
    have eq : (∑ e ∈ D, ∫ _t in e.1..e.2, J) = J := by
      simpa using sum_integral_eq hD.1 (intervalIntegrable_const (c := J))
    unfold powerLoss realized
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ eq.le)
    apply Finset.sum_le_sum
    intro e h
    have ho := hD.1.proper e h
    let y := sampleHeight X e.1 e.2
    have hy : y ∈ Icc m U := height e h
    have hz := mix_mem he hy h1
    have hl : |mixHeight ε y - y| ≤ U*ε := by
      rw [show mixHeight ε y - y = (1-y)*ε by unfold mixHeight; ring,abs_mul,abs_of_nonneg he.1]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr
        ⟨by linarith [hy.2],by linarith [hy.1,h1.2]⟩) he.1
    have hi := (power_cont hf hg (mixHeight ε y)).intervalIntegrable (μ := volume) e.1 e.2
    have hj := (power_cont hf hg y).intervalIntegrable (μ := volume) e.1 e.2
    unfold powerDev at hi hj ⊢
    rw [← intervalIntegral.integral_sub hi hj]
    refine (intervalIntegral.abs_integral_le_integral_abs ho.2.1.le).trans
      (intervalIntegral.integral_mono_on ho.2.1.le (hi.sub hj).abs intervalIntegrable_const ?_)
    intro t ht
    refine (power_move hg hm hK hk (hf' t (Icc_subset_Icc ho.1 ho.2.2 ht)) hy hz).trans ?_
    unfold J
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*K*U by positivity)]
  rw [hD.1.histLoss_cont X hf,lossOf,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e h
  have ho := hD.1.proper e h
  unfold binLossOf
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ho.2.1.le ((power_cont hf hg _).intervalIntegrable _ _)
    ((continuous_const.mul ((hf.sub continuous_const).pow 2)).intervalIntegrable _ _)
    fun t ht => power_quadratic hg hm hk (hf' t (Icc_subset_Icc ho.1 ho.2.2 ht)) (height e h)

end OracleCount.Penalised.Extreme.Fast
