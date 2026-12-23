module

public import AlmostSure.BlockGain
import Mathlib.Tactic

/-! # Lemma 11 for one sample

All events of the proof are assumptions here. The price is η/T and the error of pasting is ρT. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n K : ℕ} {X : Fin n → ℝ} {z : ℕ → ℝ} {v q T ρ M N C η e ε s : ℝ}

theorem gain_sample (hD : Dens (ext f) g) (hn : 0 < n) (hz : IsBlocks K z (4*v)) (hv : 0 < v)
    (hq : 0 ≤ q) (hR : RegAt (ext f) n v q (draw n X)) (p5 : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (p6 : Function.Injective X) (hT1 : 1 ≤ T)
    (hpaste : 3 * K * q + 16 * n * v^2 * ∫ x in Ioc 0 1 ∩ edges K z (2*v), g x ^ 2 = ρ * T)
    (r1 : ρ ≤ 1) (hM : 0 ≤ M) (hη0 : 0 < η) (hη1 : η ≤ 1/48)
    (hN : N = M + 2 + (4*M + 72*(M+1) + 96)) (hC : C = 4*M + 72*(M+1) + 96 + 48*N)
    (hηe : 2*C*η ≤ e) (hsmall : 2 + ρ*T ≤ C*η*T) (v10 : 1 + ρ*T ≤ η*(ε/4)*T)
    (v6 : 2*(K:ℝ) ≤ ε/4*T^2) (p2 : n * oracleLoss f X ≤ M*T)
    (p3 : ∀ C, FreePartition C → (occupied X C : ℝ) ≤ M*T^2 + 24*T*(n*histLoss f X C))
    {A : ℕ → Batch → Bins → ℝ} (hA : ∀ J < K, IsCount (z J) (z (J+1)) (A J))
    (p1 : ∀ B, FreePartition B → n * histLoss f X B ≤ n * oracleLoss f X + e * T →
      (∀ b ∈ B, Full (draw n X) b.1 b.2) → total A K z (draw n X) B ≤ s * T^2)
    (p7 : ∀ B, FreePartition B → n * histLoss f X B ≤ (2*N + M + 3) * T →
      (ups X B (edges K z (2*v)) : ℝ) ≤ ε/8 * T^2)
    (p8 : ∀ B, FreePartition B → n * histLoss f X B ≤ n * oracleLoss f X + e * T → ∀ S ⊆ B,
      S.card ≤ 2*K → (ups X B (⋃ b ∈ S, Ico b.1 b.2) : ℝ) ≤ ε/8 * T^2) :
    ∑ J ∈ Finset.range K, val (ext f) n 0 noCount K z J (draw n X) -
      ∑ J ∈ Finset.range K, val (ext f) n (η/T) A K z J (draw n X) ≤ η * (s+ε) * T := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < T := by linarith
  have hz4 : 0 < 4 * v := by linarith
  have ht : 0 ≤ η/T := by positivity
  have hN0 : 0 < N := by rw [hN]; positivity
  set w := draw n X with hw
  -- states that are nearly optimal
  obtain ⟨σ, s1, s2⟩ := near_states hz hz4 (ext f) n (η/T) A w
  obtain ⟨σ₀, s3, s4⟩ := near_states hz hz4 (ext f) n 0 noCount w
  rw [sum_stateVal] at s2 s4
  rw [zero_mul, sub_zero] at s4
  set c := ∑ J ∈ Finset.range K, stateCost (ext f) n w (z J) (z (J+1)) (σ J)
  set c₀ := ∑ J ∈ Finset.range K, stateCost (ext f) n w (z J) (z (J+1)) (σ₀ J)
  set V := ∑ J ∈ Finset.range K, val (ext f) n 0 noCount K z J w
  set V' := ∑ J ∈ Finset.range K, val (ext f) n (η/T) A K z J w
  set a := ∑ J ∈ Finset.range K, A J w (occ w (σ J).bins) with ha
  set a₀ := ∑ J ∈ Finset.range K, A J w (occ w (σ₀ J).bins) with ha₀
  have hc : 0 ≤ c := Finset.sum_nonneg fun J hJ =>
    stateCost_nonneg _ _ (s1 J (Finset.mem_range.mp hJ))
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun J hJ =>
    stateCost_nonneg _ _ (s3 J (Finset.mem_range.mp hJ))
  have hV : V ≤ n * oracleLoss f X := by
    rw [← oracleLoss_ext]; exact sum_val_le hD.cont hn hz hz4 X
  have hV' : V' ≤ c₀ - η/T*a₀ := by
    rw [← sum_stateVal (z := z) (ext f) n (η/T) A w σ₀]
    exact Finset.sum_le_sum fun J hJ => blockVal_le (hA J (Finset.mem_range.mp hJ)) ht
      (s3 J (Finset.mem_range.mp hJ))
  -- step 1: the total cost
  obtain ⟨B₁, B₂, b1, b2, b3, b4⟩ := paste_two hD hn hz hv hq hR s1 s3
  obtain ⟨E₁, E₂, d1, d2, d3, d4⟩ := paste_two hD hn hz hv hq hR s3 s3
  rw [hpaste, GeneralPilot.histLoss_ext, GeneralPilot.histLoss_ext] at b3 d3
  have hm := occupied_two hn b4 hz hz4 s1
  have hm₀ := occupied_two hn d4 hz hz4 s3
  have hocc {F₁ F₂ : Bins} (k1 : FreePartition F₁) (k2 : FreePartition F₂) {m : ℕ} {u : ℝ}
      (k3 : m ≤ occupied X F₁ + occupied X F₂)
      (k4 : n * histLoss f X F₁ + n * histLoss f X F₂ ≤ u) : (m:ℝ) ≤ 2*M*T^2 + 24*T*u := by
    have k5 : (m:ℝ) ≤ occupied X F₁ + occupied X F₂ := by exact_mod_cast k3
    have k6 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 24*T)
    linarith [p3 F₁ k1, p3 F₂ k2]
  obtain ⟨u1, u2⟩ := price_cost hT1 hM hη0.le hη1 r1 hc p2 (by linarith) (by linarith)
    (abs_sum_count hA s1) (abs_sum_count hA s3) (hocc b1 b2 hm b3) (hocc d1 d2 hm₀ d3)
  rw [← hN] at u1 u2
  rw [← hC] at u2
  -- step 2: the comparison
  obtain ⟨B, B', S, t1, t2, t3, t4, t5, t6, t7, t8⟩ :=
    compare_total hD hn hz hv hq p5 p6 hR hA s1 b1 b2 b4
  rw [hpaste, GeneralPilot.histLoss_ext] at t5
  have hρT : ρ*T ≤ T := by nlinarith
  have hexc : (n:ℝ) * histLoss f X B ≤ n * oracleLoss f X + e * T := by
    have := mul_le_mul_of_nonneg_right hηe hT0.le
    linarith
  have v1 := p1 B' t2 (by rw [t4]; exact hexc) t3
  have v2 := p8 B t1 hexc S t6 t7
  have hc₀T : c₀ ≤ (M+1)*T := by linarith
  have hn0 (F : Bins) : 0 ≤ n * histLoss f X F := mul_nonneg hn'.le (histLoss_nonneg f X F)
  have v3 := p7 B₁ b1 (by linarith [hn0 B₂])
  have v4 := p7 B₂ b2 (by linarith [hn0 B₁])
  have v5 := p7 B t1 (by nlinarith)
  have v7 : a ≤ (s + 3*ε/4)*T^2 := by linarith
  have v8 : η/T*a ≤ η*(s+3*ε/4)*T := by
    calc _ ≤ η/T*((s + 3*ε/4)*T^2) := mul_le_mul_of_nonneg_left v7 ht
      _ = _ := by field_simp
  have v9 : V ≤ c + ρ*T :=
    (hV.trans (mul_le_mul_of_nonneg_left (oracleLoss_le f X t1) hn'.le)).trans t5
  linarith

end OracleCount.AlmostSure
