module
public import Penalised.FastLocateOffset
public import Penalised.FastMarkedSplit
import Mathlib.Tactic

/-! Vanishing short risk at any evaluation power characterises escape above the transition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocatePower
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks LocateProbe
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

private theorem raw (P : MarkedCell.Model f g b U T) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hd : FreePartition D) (d : ℝ) :
    0 ≤ RawWeight.total true d (value f α) D ∧
    RawWeight.total true d (value f α) D ≤ U^α/b^γ * RawWeight.total true d (value f γ) D := by
  have hb := P.pos
  have hu := hb.trans_le P.ordered
  unfold RawWeight.total
  rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun e he => ?_
    unfold RawWeight.weight
    split
    · exact rpow_nonneg (P.positive _ (RawWeight.point_mem hd he true)).le _
    exact le_rfl
  refine Finset.sum_le_sum fun e he => ?_
  have hx := RawWeight.point_mem hd he true
  have hl := rpow_le_rpow hb.le (P.lower _ hx) hg
  have hh := rpow_le_rpow (P.positive _ hx).le (P.upper _ hx) ha
  unfold RawWeight.weight value
  split
  · exact hh.trans (by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hl (by positivity))
  rw [mul_zero]

variable (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hg : 0 ≤ γ)
include r hf P hg

theorem mass_bound :
    ∀ᶠ i in atTop,
      0 ≤ LocateRaw.mass true f (fit i) (h i) (L i) (value (ext f) α) ∧
      LocateRaw.mass true f (fit i) (h i) (L i) (value (ext f) α) ≤
        U^α/b^γ * LocateRaw.mass true f (fit i) (h i) (L i) (value (ext f) γ) := by
  obtain ⟨_,hR⟩ := model hf P
  have := hf.prob
  filter_upwards [r.reg.pos,r.reg.pos_w,r.obs,r.valid] with i hh hw ho hd
  let d := h i/L i^6
  have ht := hd.mono fun _ hx => raw hR r.power hg hx.1 d
  unfold LocateRaw.mass RawTransfer.mean
  refine ⟨mul_nonneg hh.le (integral_nonneg_of_ae (ht.mono fun _ hx => hx.1)),?_⟩
  rw [mul_left_comm,← integral_const_mul (U^α/b^γ)]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae
    ((LocateLong.weight hR r.power).int ho hd hw true d)
    (((LocateLong.weight hR hg).int ho hd hw true d).const_mul _)
    (ht.mono fun _ hx => hx.2)) hh.le

theorem iff_offset (hS : S.Nonempty) :
    Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i)) atTop (𝓝 0) ↔
      Tendsto (offset z L) atTop atTop := by
  refine ⟨fun hy => ?_,LocateProbe.vanish r hf P hg⟩
  have hγ := hy.sub (LocateShort.limit r hf P hg)
  simp only [sub_sub_cancel,sub_zero] at hγ
  have ha : Tendsto (fun i => LocateRaw.mass true f (fit i) (h i) (L i) (value (ext f) α))
      atTop (𝓝 0) := by
    have ht := hγ.const_mul (U^α/b^γ)
    rw [mul_zero] at ht
    have hb := mass_bound r hf P hg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2)
  apply LocateOffset.of_paid r hf P hS
  have hs := (LocateShort.limit r hf P r.power).add ha
  simp only [sub_add_cancel,add_zero] at hs
  simpa only [sub_add_cancel,add_zero] using (LocateWeight.limit r hf P).add hs

end OracleCount.Penalised.Extreme.Fast.LocatePower
