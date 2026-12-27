module
public import Penalised.FastSlopeSumEnvelope
import Mathlib.Tactic

/-! Check the crude bounds and both width constraints on the stated sample regime. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSample
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}

theorem safe_of_bounds (reg : Regime atTop N V H U) (hf : H1Density f)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < ext f x) (hup : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ A)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∃ k : ℕ, ∀ᶠ i in atTop, Safe (N i) k f α γ (U i) (H i) (V i) ∧
      4*(V i)*(U i) ≤ H i ∧ H i / (V i)^6 < H i / (4*V i) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (α+γ+1)
  have hk' : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have hka : α ≤ k := by linarith
  have hkg : γ ≤ k := by linarith
  have hN : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp reg.size
  refine ⟨k,?_⟩
  filter_upwards [reg.size.eventually (eventually_ge_atTop 2),
    reg.level.eventually (eventually_ge_atTop 4),reg.level_le,reg.pos_w,
    ShapeHeight.eventually_size reg zero_lt_one 0,reg.pos,
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one),reg.cube,reg.width_eq,
    (ScanBlocks.width_limit reg.level).eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    hN.eventually (eventually_ge_atTop (2/(γ*(1+γ))*(1+γ))),
    hN.eventually (eventually_ge_atTop A),hN.eventually (generator ha hka hk')]
    with i hn hL hu hw hd hh hs hc he hb hf' hA hi
  have hn' : (2:ℝ) ≤ N i := by exact_mod_cast hn
  have hcap : V i ≤ (N i:ℝ)^2 := by
    nlinarith [log_le_sub_one_of_pos (show 0 < (N i:ℝ) by linarith)]
  have hq : 0 < V i := by linarith
  refine ⟨⟨hn,hL,hcap,hw,hd.1,⟨hh,hs.le⟩,?_,ha,hg,hk',hka,hkg,hf',hf.dens.cont,
    fun x hx => ⟨hpos x hx,(hup x hx).trans hA⟩,hi⟩,?_,?_⟩
  · rw [← one_div,div_le_iff₀ hh]
    have ht := pow_le_of_le_one hh.le hs.le (by decide : (3:ℕ) ≠ 0)
    exact le_trans (by linarith : (1:ℝ) ≤ (N i:ℝ)*(H i)^3)
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  · rw [he]
    linarith only [mul_lt_mul_of_pos_left hb hh]
  refine div_lt_div_of_pos_left hh (by positivity) ?_
  have ht := pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) hL 5
  linarith only [mul_le_mul_of_nonneg_left ht hq.le,hq]

theorem safe (reg : Regime atTop N V H U) (hf : H1Density f) (P : Conditions f D S l A)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∃ k : ℕ, ∀ᶠ i in atTop, Safe (N i) k f α γ (U i) (H i) (V i) ∧
      4*(V i)*(U i) ≤ H i ∧ H i / (V i)^6 < H i / (4*V i) :=
  safe_of_bounds reg hf (fun x hx => P.pos.trans_le (P.lower x hx)) P.upper ha hg

theorem error (R : Safe n k f α γ w h L) :
    L * (1/(n:ℝ)^(k+7) * (2*SlopeSumEnvelope.ceiling n k)) ≤ 12/(n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := R.sample;omega)
  unfold SlopeSumEnvelope.ceiling
  refine (mul_le_mul_of_nonneg_right R.cap (by positivity :
    0 ≤ 1/(n:ℝ)^(k+7) * (2*(6*(n:ℝ)^(k+4))))).trans_eq ?_
  simp only [pow_add]
  field_simp
  norm_num

end OracleCount.Penalised.Extreme.Fast.SlopeSumSample
