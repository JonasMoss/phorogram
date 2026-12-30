module
public import GridCounts.StableScaleLoss
import Mathlib.Tactic

/-! # Choosing a geometric price scale before the sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Uniformly in the mesh and the length, a bounded list of prices contains
one where the expected loss is small. The list is fixed even before the
upper price limit, apart from rescaling the whole list by that limit.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem scale_pick {B η ρ T : ℝ} {N : ℕ} (hT : 0 < T) (hN : B < (N:ℝ)*η)
    (hρ : 0 ≤ ρ) (hb : ρ*B ≤ η) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B*T) :
    ∃ i < N, f i - (1-ρ)*f (i+1) ≤ 2*η*T := by
  by_contra! h
  have hstep (i : ℕ) (hi : i < N) : η*T ≤ f i - f (i+1) := by
    have hh : ρ*f (i+1) ≤ η*T := (mul_le_mul_of_nonneg_left (hf (i+1)).2 hρ).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb hT.le)
    linarith only [h i hi,hh]
  have hu := sum_le_sum (s:=range N) (fun i hi => hstep i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub'] at hu
  linarith only [hu,(hf N).1,(hf 0).2,mul_lt_mul_of_pos_right hN hT]

theorem scaleLoss_integral {n : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 < u)
    (h ρ : ℝ) :
    (∫ p, scaleLoss n u h ρ p ∂lineLaw) =
      (∫ p, lineBinsGap n u h p ∂lineLaw) -
        (1-ρ)*(∫ p, lineBinsGap n u (ρ*h) p ∂lineLaw) := by
  unfold scaleLoss
  rw [integral_sub (integrable_lineBinsGap hn hu h)
    ((integrable_lineBinsGap hn hu _).const_mul _),integral_const_mul]

theorem stable_scale_pick {ε q r : ℝ} (hε : 0 < ε) (hq : 0 < q) (hr : 0 < r) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) (min r 1), ∃ N : ℕ,
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → 1 ≤ (n:ℝ)*u →
      ∀ a ∈ Set.Ioc (0:ℝ) 1, ∃ i < N,
        let h := ρ^i*a
        let T := (n:ℝ)*u*(1/u)^((1:ℝ)/5)
        lineLaw.real {p | ε*T < scaleLoss n u h ρ p} ≤ q := by
  obtain ⟨C,hC,h⟩ := lineBinsGap_control
  let B := 1+C
  let η := q*ε/2
  have hη : 0 < η := by unfold η; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B/η)
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (lt_min (lt_min hr one_pos) (div_pos hη hB))
  have hρ₁ := (lt_min_iff.mp hρ').1
  have hρ₂ := (lt_min_iff.mp hρ₁).2
  refine ⟨ρ,⟨hρ,hρ₁⟩,N,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu n hn hl a ha
  change 0 < u at hu
  let T := (n:ℝ)*u*(1/u)^((1:ℝ)/5)
  have hT : 0 < T := by unfold T; positivity
  let f (i : ℕ) := ∫ p, lineBinsGap n u (ρ^i*a) p ∂lineLaw
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ B*T := by
    have h₁ := mul_pos (pow_pos hρ i) ha.1
    have h₂ : |ρ^i*a| ≤ 1 := by
      rw [abs_of_pos h₁]
      exact (mul_le_of_le_one_left ha.1.le (pow_le_one₀ hρ.le hρ₂.le)).trans ha.2
    refine ⟨integral_nonneg (lineBinsGap_nonneg hn hu h₁),?_⟩
    have hh := h _ h₂ _ hl n hn (by linarith) 1 one_pos (measureReal_le_one)
    simpa only [sqrt_one,one_mul,mul_assoc,T,B,f] using hh
  obtain ⟨i,hi,hi'⟩ := scale_pick hT ((div_lt_iff₀ hη).mp hN) hρ.le
    ((lt_div_iff₀ hB).mp (lt_min_iff.mp hρ').2).le f hf
  refine ⟨i,hi,?_⟩
  intro h' T'
  have hi₁ := (integrable_lineBinsGap hn hu h').sub
    ((integrable_lineBinsGap hn hu (ρ*h')).const_mul (1-ρ))
  have hi₂ : ∀ p, 0 ≤ scaleLoss n u h' ρ p := by
    intro p
    have hm := scaleLoss_bounds hn hu (mul_pos (pow_pos hρ i) ha.1) hρ hρ₂.le p
    exact hm.1.trans hm.2
  refine le_of_mul_le_mul_left ?_ (mul_pos hε hT)
  have hh : {p | ε*T < scaleLoss n u h' ρ p} ⊆ {p | ε*T ≤ scaleLoss n u h' ρ p} :=
    fun {_} hp => (show ε*T < _ from hp).le
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=lineLaw) hh)
    (mul_pos hε hT).le).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (.of_forall hi₂) hi₁ _).trans ?_
  rw [scaleLoss_integral hn hu]
  have he : ρ*h' = ρ^(i+1)*a := by unfold h'; ring
  rw [he]
  exact hi'.trans_eq (by unfold η; ring)

end OracleCount.GridCone
