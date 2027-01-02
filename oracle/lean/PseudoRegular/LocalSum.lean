module

public import PseudoRegular.StageD
public import Budget.OrderPlace
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ}

theorem compare_sum_local {σ : ℝ → ℝ} (hσ : ∀ x, 0 ≤ σ x) {M : ℝ} {θ : ℕ → ℝ}
    (hθ : ∀ J, θ J ≤ M) (hD : Dens f g) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    {n : ℕ} (_hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {N T : ℕ} {k : ℕ → ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hθσ : ∀ J < N, ∀ x, (J:ℝ)/N ≤ x → x < ((J:ℝ)+1)/N → θ J ≤ σ x) {ω R : ℕ → ℝ}
    {ε η : ℝ} (hb : ∀ J < N, BlockGood (θ J) f g X N T (k J) J ε η (ω J) (R J)) {B : Bins} (hB : FreePartition B) :
    ∑ J ∈ Finset.range N, blockU (θ J) f X N (T*k J) J ≤
      (1+3*ε) * (n * histLoss f X B) + (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) + ((∑ e ∈ runStarts B, σ e.1) + M*(6*N)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ Finset.range N) =>
    hb J (Finset.mem_range.mp hJ) hX B hB
  have h4 := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  have hθs : ∑ J ∈ Finset.range N, θ J * ((((runStarts B).filter fun e => (J:ℝ)/N ≤ e.1 ∧
      e.1 < ((J:ℝ)+1)/N).card : ℝ) + 6) ≤ ∑ e ∈ runStarts B, σ e.1 + M*(6*N) := by
    have h := Budget.weighted_starts (z := fun J : ℕ => (J:ℝ)/N) (p := θ)
      (fun i j hij => by dsimp only; gcongr) (K := N) (runStarts B) hσ
      (fun J hJ x h1 h2 => hθσ J hJ x h1 (by push_cast at h2; exact h2))
    push_cast at h
    have h' := Finset.sum_le_card_nsmul (Finset.range N) (fun J => θ J * 6) (M*6)
      fun J hJ => by linarith [hθ J]
    rw [Finset.card_range, nsmul_eq_mul] at h'
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5] at h3
  refine h3.trans ?_
  have h6 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+3*ε) * (n * ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) + _ + _ + _ + _ + _
  linarith

theorem mixed_errors {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hD : Dens f g)
    (herr : RunErrors t f g) (herr' : RunErrors s f g)
    (σ : ℝ → ℝ) (hσ : ∀ x, 0 ≤ σ x)
    (θ : ℕ → ℕ → ℝ) (hp : ∀ N J, θ N J = s ∨ θ N J = t)
    (hle : ∀ N J : ℕ, J < N → ∀ x, (J:ℝ)/N ≤ x → x < ((J:ℝ)+1)/N → θ N J ≤ σ x) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ →
      0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 → ∃ k : ℝ → ℕ, (∀ r, 0 < k r) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ D X) ∧
        (∫ X, D X ∂iidLaw (densLaw f) n) ≤
        blocks T n * (T*ς) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) + (s+t)*(6*blocks T n) ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
          (∑ J ∈ Finset.range (blocks T n), blockU (θ (blocks T n) J) f X (blocks T n)
            (T*k (θ (blocks T n) J)) J) ≤
          (1+3*ε) * (n * histLoss f X B) + (∑ e ∈ runStarts B, σ e.1) + D X := by
  obtain ⟨M₁,hM₁,he₁⟩ := herr
  obtain ⟨M₂,_,he₂⟩ := herr'
  let M := max M₁ M₂
  refine ⟨M,hM₁.trans (le_max_left _ _),fun {ς} hς => ?_⟩
  obtain ⟨δ,hδ,hw⟩ := windows_small hD hς
  refine ⟨δ,hδ,fun T ε η hT hTδ hε hε1 hη hη1 => ?_⟩
  obtain ⟨k₁,hk₁,hek₁⟩ := he₁ T ε η ς hT hε hε1 hη hη1 hς
  obtain ⟨k₂,hk₂,hek₂⟩ := he₂ T ε η ς hT hε hε1 hη hη1 hς
  let k (r : ℝ) := if r = t then k₁ else k₂
  refine ⟨k,fun r => by unfold k; split <;> assumption,?_⟩
  have hT0 : 0 < T := by omega
  have := hD.prob
  filter_upwards [hek₁,hek₂,eventually_gt_atTop 0] with n h1 h2 hn
  set N := blocks T n
  let P := iidLaw (densLaw f) n
  have hN := blocks_pos hT0 hn
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let C := 3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((N:ℝ)*T/n)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : ∀ J < N, ∃ ω R : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ ω X) ∧ (∀ X, 0 ≤ R X) ∧ Integrable ω P ∧ Integrable R P ∧
      (∀ᵐ X ∂P, BlockGood (θ N J) f g X N T (k (θ N J)) J ε η (ω X) (R X)) ∧
      (∫ X, ω X ∂P) ≤ T*ς ∧ (∫ X, R X ∂P) ≤ 16*√M*C := by
    intro J hJ
    by_cases h : θ N J = t
    · obtain ⟨ω,R,a,b,c,d,e,f',g'⟩ := h1 J hJ
      refine ⟨ω,R,a,b,c,d,?_,f',g'.trans ?_⟩
      · simpa only [k,h,ite_eq_left rfl] using e
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_max_left _ _)) (by norm_num)) hC
    · obtain ⟨ω,R,a,b,c,d,e,f',g'⟩ := h2 J hJ
      refine ⟨ω,R,a,b,c,d,?_,f',g'.trans ?_⟩
      · simp only [k,ite_eq_right h]
        rw [(hp N J).resolve_right h]
        exact e
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_max_right _ _)) (by norm_num)) hC
  choose! ω R hω hR hωi hRi hB hωe hRe using hb
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς) +
    (s+t)*(6*N)
  refine ⟨fun X => (∑ J ∈ Finset.range N, ω J X) + (∑ J ∈ Finset.range N, R J X) + c,
    (hωi'.add hRi').add (integrable_const c),?_,?_,?_⟩
  · intro X
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun J hJ => hω J (Finset.mem_range.mp hJ) X)
      (Finset.sum_nonneg fun J hJ => hR J (Finset.mem_range.mp hJ) X)) (by unfold c; positivity)
  · change ∫ X, ((fun X => ∑ J ∈ Finset.range N, ω J X) + (fun X => ∑ J ∈ Finset.range N, R J X) + (fun _ => c) : (Fin n → ℝ) → ℝ) X ∂P ≤ _
    rw [integral_add' (hωi'.add hRi') (integrable_const c), integral_add' hωi' hRi',
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun J hJ =>
        hωi J (Finset.mem_range.mp hJ), integral_finsetSum _ fun J hJ =>
        hRi J (Finset.mem_range.mp hJ)]
    have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
    have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
    rw [Finset.card_range,nsmul_eq_mul] at h3 h4
    unfold c
    unfold C at h4
    linarith
  · have hB' : ∀ᵐ X ∂P, ∀ J < N,
        BlockGood (θ N J) f g X N T (k (θ N J)) J ε η (ω J X) (R J X) :=
      ae_all_iff.mpr fun J => by
        by_cases hJ : J < N
        · filter_upwards [hB J hJ] with X hX _ using hX
        · exact Eventually.of_forall fun X h => absurd h hJ
    filter_upwards [hB', hD.reg n] with X hX hr B hfree
    have hθ (J : ℕ) : θ N J ≤ s+t := by rcases hp N J with h | h <;> linarith
    have hh := compare_sum_local hσ hθ hD hw hn (fun i => (hr.mem i).1.le) hN hT hTδ
      (hle N) (k := fun J => k (θ N J)) (ω := fun J => ω J X) (R := fun J => R J X) hX hfree
    unfold c
    linarith

end OracleCount.PseudoRegular
