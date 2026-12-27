module
public import Penalised.FastWienerLimit
import Mathlib.Tactic

/-! Rounding cumulative endpoints towards zero on a grid containing all half-integers preserves both width limits. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerFloor
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid
open scoped Classical

variable {m : ℕ} (G : Grid m) {a b : ℝ}

def down (x : ℝ) := (⌊x/G.step⌋₊:ℝ)*G.step

theorem mono : Monotone (down G) := fun _ _ he =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.floor_mono
    (div_le_div_of_nonneg_right he G.pos.le))) G.pos.le

theorem gap (ha : 0 ≤ a) : down G a ≤ a ∧ a ≤ down G a+G.step := by
  have hl := (le_div_iff₀ G.pos).mp (Nat.floor_le (div_nonneg ha G.pos.le))
  have hr := (div_lt_iff₀ G.pos).mp (Nat.lt_floor_add_one (a/G.step))
  unfold down
  exact ⟨hl,by linarith⟩

theorem shift (ha : 0 ≤ a) (hb : aligned G b) :
    down G (a+b) = down G a+b := by
  obtain ⟨n,rfl⟩ := hb
  rw [down,add_div, mul_div_cancel_right₀ _ G.pos.ne',
    Nat.floor_add_natCast (div_nonneg ha G.pos.le),Nat.cast_add,add_mul,down]

theorem width (hu : aligned G (1/2)) (ha : 0 ≤ a) (hw : b-a ∈ Icc (1/2:ℝ) 2) :
    down G b-down G a ∈ Icc (1/2:ℝ) 2 := by
  have hd : aligned G 2 := by
    have := aligned_add G (x := 0) ⟨0,by simp⟩ hu 4
    norm_num at this
    exact this
  have hl := mono G (show a+1/2 ≤ b by linarith [hw.1])
  have hr := mono G (show b ≤ a+2 by linarith [hw.2])
  rw [shift G ha hu] at hl
  rw [shift G ha hd] at hr
  constructor <;> linarith

theorem vertex (ha : 0 ≤ a) (hb : a ≤ m*G.step) : SurvivalConfidence.vertex G (down G a) :=
  SurvivalConfidence.vertex_of_aligned ⟨_,rfl⟩ ((gap G ha).1.trans hb)

theorem rounded (hu : aligned G (1/2)) {D : Bins} (h : Fits 0 (m*G.step) D) :
    legal G (WienerMap.image (down G) D) ∧ InjOn (WienerMap.pair (down G)) ↑D := by
  have hw (e) (he : e ∈ D) := width G hu (h.1.proper _ he).1 (h.2 _ he)
  have hv (e) (he : e ∈ D) : SurvivalConfidence.vertex G (down G e.1) ∧
      SurvivalConfidence.vertex G (down G e.2) := by
    obtain ⟨ha,hb,hc⟩ := h.1.proper _ he
    exact ⟨vertex G ha (hb.le.trans hc),vertex G (ha.trans hb.le) hc⟩
  have hp := WienerMap.move h (mono G) hw hv (mul_nonneg (Nat.cast_nonneg _) G.pos.le)
  have hl : down G 0 = 0 := by simp [down]
  have hr : down G (m*G.step) = m*G.step := by
    rw [down,mul_div_cancel_right₀ _ G.pos.ne',Nat.floor_natCast]
  rw [hl,hr] at hp
  exact ⟨hp,WienerMap.inj h (mono G) hw⟩

end OracleCount.Penalised.Extreme.Fast.WienerFloor
