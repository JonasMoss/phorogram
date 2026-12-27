module
public import Penalised.FastLocateExpected
import Mathlib.Tactic

/-! At any price with ratio one, the long contribution alone pays the first-order floor. Attainment forces the offset to diverge. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateFloor
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks LocateProfile MarkedSplit
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hg : 0 ≤ γ)
include r hf P hg

theorem long_floor {y : ℝ} (hy : y < LocateLong.target f γ S / 2) :
    ∀ᶠ i in atTop, y < MarkedSplit.long γ f (fit i) (h i) (L i) := by
  let V := LocateLong.target f γ S
  have h : Tendsto (fun l : ℝ => 3/2*(1-1/l)^2*V - V) atTop (𝓝 (V/2)) := by
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (show Tendsto (fun l : ℝ => l) atTop atTop from tendsto_id)).const_sub 1
    convert (((ht.pow 2).const_mul (3/2:ℝ)).mul_const V).sub_const V using 2
    ring
  obtain ⟨l,hl,⟨Z,hZ⟩,hy'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((LocateVariation.pieces hf P γ).and (h.eventually (lt_mem_nhds hy)))).exists
  have hp := zero_lt_one.trans_le hl
  obtain ⟨u,hu,hb⟩ := LocateExpected.estimate r hf P hg
    (sub_nonneg.mpr ((div_le_one hp).mpr hl)) (sub_le_self _ (by positivity)) hZ
  have h' := hu.const_sub (3/2*(1-1/l)^2*V)
  filter_upwards [hb,h'.eventually (lt_mem_nhds hy')] with i hi hiy
  unfold V at hiy
  linarith only [hi,hiy]

theorem short_nonneg :
    ∀ᶠ i in atTop, 0 ≤ MarkedRisk.risk γ f (fit i) (h i) (L i) := by
  obtain ⟨_,H⟩ := model hf P
  filter_upwards [r.reg.pos,r.valid,r.reg.level.eventually (eventually_gt_atTop 0),
    r.reg.size.eventually (eventually_ge_atTop 2)] with i hh hd hl hn
  apply integral_nonneg_of_ae
  filter_upwards [hd] with X hX
  exact mul_nonneg (by positivity) (MarkedCrude.subset H.positive hg hn hX).1

theorem full_floor {y : ℝ} (hy : y < LocateLong.target f γ S / 2) :
    ∀ᶠ i in atTop, y < full γ f (fit i) (h i) := by
  filter_upwards [long_floor r hf P hg hy,short_nonneg r hf P hg,
    MarkedSplit.split r.reg hf P hg r.obs r.valid] with i hi hn he
  linarith only [hi,hn,he]

/-- A one-sided upper bound on the full risk suffices. The price need not
already be in the logarithmic window. -/
theorem attainment (hS : S.Nonempty)
    (hu : ∀ y > LocateLong.target f γ S/2, ∀ᶠ i in atTop, full γ f (fit i) (h i) < y) :
    Tendsto (LocateProbe.offset z L) atTop atTop ∧
    Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i)) atTop (𝓝 0) ∧
    Tendsto (fun i => MarkedSplit.long γ f (fit i) (h i) (L i))
      atTop (𝓝 (LocateLong.target f γ S/2)) ∧
    Tendsto (fun i => full γ f (fit i) (h i)) atTop (𝓝 (LocateLong.target f γ S/2)) := by
  have hs := MarkedSplit.split r.reg hf P hg r.obs r.valid
  have ht : Tendsto (fun i => full γ f (fit i) (h i)) atTop
      (𝓝 (LocateLong.target f γ S/2)) :=
    tendsto_order.2 ⟨fun _ hy => full_floor r hf P hg hy,hu⟩
  have hl : Tendsto (fun i => MarkedSplit.long γ f (fit i) (h i) (L i)) atTop
      (𝓝 (LocateLong.target f γ S/2)) := by
    refine tendsto_order.2 ⟨fun _ hy => long_floor r hf P hg hy,fun y hy => ?_⟩
    filter_upwards [hu y hy,short_nonneg r hf P hg,hs] with i hi hn he
    linarith only [hi,hn,he]
  have h₀ := ht.sub hl
  rw [sub_self] at h₀
  have hv : Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i)) atTop (𝓝 0) :=
    h₀.congr' (hs.mono fun _ he => sub_eq_of_eq_add he)
  exact ⟨(LocatePower.iff_offset r hf P hg hS).mp hv,hv,hl,ht⟩

end OracleCount.Penalised.Extreme.Fast.LocateFloor
