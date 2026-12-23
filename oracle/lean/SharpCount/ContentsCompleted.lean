module

public import SharpCount.BorelCompleted
public import SharpCount.DeficitSetup
import Mathlib.Tactic

/-! # Contents of the completed partition on [0,1] (Lemma 9)

For each failure probability the intervals where f is positive are chosen such that few up-crossings
lie outside. On these intervals the Borel law holds by `borel_on_interval`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {k : ℕ} {f : ℝ → ℝ}

/-- **Lemma 9.** -/
theorem completed_borel (h : H1Density f) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B C, Excess f X B 1 → FreePartition C →
      (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) → occupied X C = ups X B univ →
      |(sizeCount X C k : ℝ) - borelMass k * occupied X C| ≤ ε * (n:ℝ)^(2/3:ℝ) := by
  refine WHP.of_mostly fun δ hδ => ?_
  obtain ⟨K, lo, hlo, hK, hsep, hf, hthin⟩ := thin_cover h (half_pos hε) (half_pos hδ)
  have hthin' : Mostly f (δ/2) fun n X => ∀ B, Excess f X B 1 →
      (ups X B (cover K)ᶜ : ℝ) ≤ ε/2*(n:ℝ)^(2/3:ℝ) := hthin
  have hd : (K : Set (ℝ × ℝ)).PairwiseDisjoint fun p => Icc p.1 p.2 := by
    intro p hp q hq hne
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    rcases hsep p hp q hq hne with h1 | h1
    · linarith [hx.2, hx'.1]
    · linarith [hx.1, hx'.2]
  let ε' := ε/(4*(K.card+1))
  have hε' : 0 < ε' := by positivity
  have hin := WHP.ball K fun p hp => borel_on_interval (k := k) h (hK.mem p hp).1
    (hK.mem p hp).2.2 (fun x hx => hlo.trans_le (hf x (mem_cover.mpr ⟨p, hp, hx⟩))) hk hε'
  refine (hthin'.and ((hin.and (WHP.of_ae (sample_regular h))).mostly (half_pos hδ))).transfer
    (by linarith) ?_
  filter_upwards [cube_atTop.eventually_ge_atTop 1,
    cube_atTop.eventually_ge_atTop (8*K.card/ε)] with n hT1 hT X ⟨h4, h5, hregX, _⟩
    B C hB hC hh hocc
  refine (borel_parts hC (fun i => hregX.mem i) (reg_injective hregX) hh hocc hk hd
    (fun p hp => h5 p hp B C hB hC hh hocc) (h4 B hB)).trans ?_
  have h7 : (2*K.card : ℝ) ≤ ε/4*(n:ℝ)^(2/3:ℝ) := by
    rw [cube_sq]
    have h8 : cube n ≤ cube n^2 := le_self_pow₀ hT1 (by norm_num)
    rw [div_le_iff₀ hε] at hT
    have := mul_le_mul_of_nonneg_right h8 hε.le
    linarith
  have h8 : K.card*(ε'*(n:ℝ)^(2/3:ℝ)) ≤ ε/4*(n:ℝ)^(2/3:ℝ) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [ε']
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end OracleCount.SharpCount
