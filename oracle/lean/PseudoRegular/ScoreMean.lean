module

public import PseudoRegular.ScoreControl
public import PseudoRegular.EnvScore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open PriceLimit
local notation "Path" => C(unitInterval, ℝ)

variable {A δ τ ε γ : ℝ} {K : ℕ} {W u : ℝ → ℝ} {Y : ℕ → Path}
variable {X : ℝ → Path → ℝ} {V : ℕ → ℝ} {G : Finset ℕ}

private theorem small_exp : exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private theorem score_shift (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hγ : 0 ≤ γ) (hm : ∀ x, |scoreMean X x - γ*hat x| ≤ ε*exp (-|x|))
    {x y : ℝ} (hxy : |x-y| ≤ 3*δ) :
    |scoreMean X y - γ*hat x| ≤ 100*(ε+γ*δ)*exp (-|x|) := by
  have h1 : exp (-|y|) ≤ 3*exp (-|x|) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small_exp (exp_nonneg _))
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [abs_sub_abs_le_abs_sub x y])
  have h2 : exp (1/2+|x-y|) ≤ 9 := by
    refine (exp_le_exp.mpr (show 1/2+|x-y| ≤ 1+1 by linarith)).trans ?_
    rw [exp_add]
    nlinarith [small_exp,exp_pos 1]
  refine (abs_sub_le _ (γ*hat y) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg hγ,abs_sub_comm (hat y)]
  have h3 := (hm y).trans (mul_le_mul_of_nonneg_left h1 hε)
  have h4 : |hat x - hat y| ≤ 3*δ*9*exp (-|x|) := by
    refine (hat_lip _ _).trans ?_
    gcongr
  refine (add_le_add h3 (mul_le_mul_of_nonneg_left h4 hγ)).trans ?_
  linarith only [mul_nonneg hε (exp_nonneg (-|x|)),
    mul_nonneg (mul_nonneg hγ hδ.le) (exp_nonneg (-|x|))]

private theorem outside_sum
    (hm : (G.card : ℝ) ≤ 5*(K*τ)/δ^2)
    (hv : ∀ k ∈ G, V k ≤ 1) :
    ∑ k ∈ G, √τ * V k ≤ 5*√τ/δ^2*(K*τ) := by
  calc
    _ ≤ ∑ _ ∈ G, √τ := Finset.sum_le_sum fun k hk =>
      mul_le_of_le_one_right (sqrt_nonneg _) (hv k hk)
    _ = (G.card:ℝ)*√τ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (5*(K*τ)/δ^2)*√τ := mul_le_mul_of_nonneg_right hm (sqrt_nonneg _)
    _ = _ := by ring

/-- Weighted score control transfers the mean approximation from grid
offsets to the true curve. The missing blocks are paid at unit hat height. -/
theorem ScoreControl.mean (h : ScoreControl X A δ τ ε K W Y u)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (ht : 0 < τ)
    (hγ : 0 ≤ γ) (hm : ∀ x, |scoreMean X x - γ*hat x| ≤ ε*exp (-|x|)) :
    ∃ (G : Finset ℕ) (x : ℕ → ℝ), G ⊆ Finset.range K ∧
      ((Finset.range K \ G).card : ℝ) ≤ 5*(K*τ)/δ^2 ∧
      (∀ k ∈ G, |startOffset τ W u k - x k| ≤ 3*δ) ∧
      |(∑ k ∈ G, √τ * X (x k) (Y k)) - γ * startTime τ K W u| ≤
        (ε + 100*A*(ε+γ*δ) + 5*γ*√τ/δ^2)*(K*τ) := by
  obtain ⟨ha,G,x,hG,hcard,hclose,hdev⟩ := h
  refine ⟨G,x,hG,hcard,hclose,?_⟩
  let z := startOffset τ W u
  let c := 100*(ε+γ*δ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hsum : |∑ k ∈ G, √τ * (scoreMean X (x k) - γ*hat (z k))| ≤ c*(A*(K*τ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hc)
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hG (by
      intros; positivity))
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (score_shift hε hδ hδ' hγ hm (hclose k hk))
      (sqrt_nonneg _)
  have hout : ∑ k ∈ Finset.range K \ G, √τ*hat (z k) ≤ 5*√τ/δ^2*(K*τ) :=
    outside_sum (V := fun k => hat (z k)) hcard (fun _ _ => hat_le_one _)
  have hpos : 0 ≤ ∑ k ∈ Finset.range K \ G, √τ*hat (z k) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (hat_nonneg _)
  have htime : startTime τ K W u = (∑ k ∈ Finset.range K \ G, √τ*hat (z k)) +
      ∑ k ∈ G, √τ*hat (z k) := (Finset.sum_sdiff hG).symm
  simp only [mul_sub,Finset.sum_sub_distrib, mul_left_comm (√τ) γ,← Finset.mul_sum]
    at hsum hdev
  unfold c at hsum
  rw [htime,abs_le]
  rw [abs_le] at hdev hsum
  simp only [← Finset.mul_sum] at hout hpos ⊢
  have hh : γ*(√τ * ∑ i ∈ Finset.range K \ G, hat (z i)) ≤ 5*γ*√τ/δ^2*(K*τ) :=
    (mul_le_mul_of_nonneg_left hout hγ).trans_eq (by ring)
  constructor <;> linarith only [hdev,hsum,hh,
    mul_nonneg hγ hpos,show 0 ≤ 5*γ*√τ/δ^2*(K*τ) by positivity]

private theorem count_discard (hδ : 0 < δ) (ht : 0 < τ) (hτ : √τ ≤ δ^2)
    (hm : (G.card:ℝ) ≤ 5*(K*τ)/δ^2) (hv : ∀ k, V k ∈ Icc 0 1) :
    ∑ k ∈ G, √τ * V k ≤ 5*(K*τ) := by
  refine (outside_sum hm (fun k _ => (hv k).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < δ^2)]
  exact mul_le_mul_of_nonneg_left hτ (by norm_num)

private theorem visits_G (hG : G ⊆ Finset.range K) (hδ : 0 < δ)
    (ht : 0 < τ) (hτ : √τ ≤ δ^2)
    (hm : ((moveBad K τ δ u).card:ℝ) ≤ 5*(K*τ)/δ^2)
    (hv : ∀ k, V k ∈ Icc 0 1)
    (hu : ∀ k, k < K → k ∉ moveBad K τ δ u → ∀ x, |startOffset τ W u k - x| ≤ 3*δ →
      V k ≤ visitScore x (Y k))
    {x : ℕ → ℝ} (hx : ∀ k ∈ G, |startOffset τ W u k - x k| ≤ 3*δ) :
    ∑ k ∈ G, √τ * V k ≤ (∑ k ∈ G, √τ * visitScore (x k) (Y k)) + 5*(K*τ) := by
  have hs : G ∩ moveBad K τ δ u ⊆ G := Finset.inter_subset_left
  rw [← Finset.sum_sdiff hs]
  refine add_le_add ?_ (count_discard hδ ht hτ
    ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hm) hv)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t :=
    G ∩ moveBad K τ δ u)) (fun k _ _ =>
      mul_nonneg (sqrt_nonneg _) (visitScore_blockScore.bound _ _).1))
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk,hn⟩ := Finset.mem_sdiff.mp hk
  exact mul_le_mul_of_nonneg_left
    (hu k (Finset.mem_range.mp (hG hk)) (fun h => hn (Finset.mem_inter.mpr ⟨hk,h⟩))
      _ (hx _ hk)) (sqrt_nonneg _)

/-- Uniformly control the number of visited blocks. The missed grid
blocks and the excessive-displacement blocks each cost at most 5Kτ. -/
theorem ScoreControl.visits (h : ScoreControl visitScore A δ τ ε K W Y u)
    (hA : 1 ≤ A) (hε' : ε ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (ht : 0 < τ)
    (hτ : √τ ≤ δ^2) (hm : ((moveBad K τ δ u).card:ℝ) ≤ 5*(K*τ)/δ^2)
    (hv : ∀ k, V k ∈ Icc 0 1)
    (hu : ∀ k, k < K → k ∉ moveBad K τ δ u → ∀ x, |startOffset τ W u k - x| ≤ 3*δ →
      V k ≤ visitScore x (Y k)) :
    ∑ k ∈ Finset.range K, √τ*V k ≤ 100*A*(K*τ) := by
  obtain ⟨ha,G,x,hG,hcard,hclose,hdev⟩ := h
  have hsum : ∑ k ∈ G, √τ * scoreMean visitScore (x k) ≤ 54*(A*(K*τ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 54))
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hG (by intros; positivity))
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mul_left_comm (54:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    have hm := visitScore_blockScore.mean ((hclose k hk).trans (by linarith))
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _))
    have he : exp 3 ≤ 27 := by
      have he' := pow_le_pow_left₀ (exp_nonneg _) small_exp 3
      rw [← exp_natCast_mul] at he'
      norm_num at he'
      exact he'
    linarith
  have hout := count_discard hδ ht hτ hcard hv
  have hin := visits_G hG hδ ht hτ hm hv hu hclose
  have he := mul_le_mul_of_nonneg_right hε' (show 0 ≤ K*τ by positivity)
  have hL := mul_le_mul_of_nonneg_right hA (show 0 ≤ K*τ by positivity)
  simp only [mul_sub,Finset.sum_sub_distrib] at hdev
  rw [← Finset.sum_sdiff hG]
  linarith only [hout,hin,he,hL,hsum,(abs_le.mp hdev).2,show 0 ≤ K*τ by positivity]

end OracleCount.PseudoRegular
