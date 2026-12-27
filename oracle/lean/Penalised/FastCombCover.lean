module
public import Penalised.FastCombPilot
import Mathlib.Tactic

/-! Predict all winning cuts on a closed block by a small set of cells determined by the pilot. See oracle/notes/response-tubes.md, Prediction for coupled Gaussian grids. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombCover
open Real Set MeasureTheory Filter Topology PressureGrid PressureGaussian PressureSlope RigidityTheorem RigidityRates CombTheorem CombCoupled CombPilot CombMix
open scoped Classical

variable {m q N : ℕ} {G : Grid m} {p B t l r u d : ℝ}

def left (l p : ℝ) (j : Fin (segments p)) := l + j.val * RigidityRates.span p
def right (l p : ℝ) (j : Fin (segments p)) := left l p j + RigidityRates.span p

theorem divides (hp : 1 ≤ p) (h : Block G q t p B l r) :
    (segments p:ℝ) * RigidityRates.span p = r-l := by
  have hj : 0 < (segments p:ℝ) := by linarith [segments_ge hp]
  rw [h.length,RigidityRates.span]
  field_simp

theorem parts (hp : 1 ≤ p) (hd : 16 ≤ RigidityRates.span p) (h : Block G q t p B l r) :
    Segments G p (left l p) (right l p) := by
  have hd' : 0 < RigidityRates.span p := by linarith
  refine ⟨fun j => add_nonneg h.lo (by positivity),?_,fun j => by simp [right]⟩
  intro j
  have hj : (j.val:ℝ)+1 ≤ segments p := by exact_mod_cast j.isLt
  unfold right left
  linarith [mul_le_mul_of_nonneg_right hj hd'.le,divides hp h,h.hi]

/-- Use the preceding cell at the right endpoint of the block. -/
theorem cell (hd : 0 < d) (hn : 0 < (N:ℝ)) (hl : l ≤ u) (hr : u-l ≤ N*d) :
    ∃ i : Fin N, u ∈ Icc (l+(i.val:ℝ)*d) (l+i.val*d+d) := by
  by_cases he : u-l < N*d
  · have hi : ⌊(u-l)/d⌋₊ < N := (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ hd).mpr he)
    refine ⟨⟨_,hi⟩,?_⟩
    change u ∈ Icc (l+(⌊(u-l)/d⌋₊:ℝ)*d) (l+(⌊(u-l)/d⌋₊:ℝ)*d+d)
    exact ⟨by linarith [(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hl) hd.le))],
      by linarith [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((u-l)/d))]⟩
  have hn' : 0 < N := by exact_mod_cast hn
  let i : Fin N := ⟨N-1,by omega⟩
  have hi : ((i.val:ℝ)+1)*d = N*d := by
    congr 1
    exact_mod_cast Nat.sub_add_cancel hn'
  exact ⟨i,by constructor <;> linarith⟩


def Guards (S : Finset (Fin N)) (l r A : ℝ) (D : Bins) : Prop :=
  ∀ u ∈ Icc l r, IsKnot D u →
    (∃ i : Fin N, u ∈ Icc (l+(i.val:ℝ)*A) (l+i.val*A+A)) ∧
    ∀ i : Fin N, u ∈ Icc (l+(i.val:ℝ)*A) (l+i.val*A+A) → i ∈ S

theorem guard {z z' : Vec m} (hp : 1 ≤ p) (hd : 16 ≤ RigidityRates.span p)
    (h : Block G q t p B l r) (hb : 0 < band p)
    (hN : (RigidityScale.length p:ℝ) ≤ N*CombMesh.step q G.step)
    (ha : Agrees G p t (left l p) (right l p) z z') :
    Guards (selected N (CombMesh.step q G.step) l (left l p) (right l p) hb (select G (t • z)))
      l r (CombMesh.step q G.step) (select G (t • z')) := by
  intro u hu hk
  have hj : 0 < (segments p:ℝ) := by linarith [segments_ge hp]
  have hd' : 0 < RigidityRates.span p := by linarith
  have hA := CombMesh.pos h.count G.pos
  have hn : 0 < (N:ℝ) := pos_of_mul_pos_left
    (show 0 < (N:ℝ)*CombMesh.step q G.step by
      linarith [h.length,divides hp h,mul_pos hj hd']) hA.le
  obtain ⟨j,hj'⟩ := cell hd' hj hu.1 (by linarith [divides hp h,hu.2])
  exact ⟨cell hA hn hu.1 (by linarith [h.length,hu.2]),
    fun i hi => covers (parts hp hd h) ha hb j i u hj' hk hi⟩

/-- The pilot rule is fixed before either Gaussian vector or their joint law is chosen.
The size estimate is deterministic, even on the exceptional event. -/
theorem sparse (hB : 0 ≤ B) :
    ∀ᶠ p : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m q N : ℕ} {G : Grid m} {l r t : ℝ},
      Experiment G p → Block G q t p B l r → t ∈ Icc (pos (p+2)) (pos (p-1)) →
      (RigidityScale.length p:ℝ) ≤ N*CombMesh.step q G.step →
      ∃ S : Vec m → Finset (Fin N),
        (∀ i, MeasurableSet {z | i ∈ S z}) ∧
        (∀ z, ((S z).card:ℝ) ≤ (12*√(band p))^2 * Fintype.card (Fin N)) ∧
        ∀ X Y : Ω → Vec m,
          MeasurePreserving X μ (gaussian m) → MeasurePreserving Y μ (gaussian m) →
          (∀ ω, CombFine.Local q G.step l r (X ω - Y ω)) →
          ∃ E : Set Ω, MeasurableSet E ∧ μ.real E ≤ p ^ (-(1:ℝ)/60) ∧
            ∀ ω ∉ E, Guards (S (X ω)) l r (CombMesh.step q G.step) (select G (t • Y ω)) := by
  filter_upwards [prediction hB,CombPrediction.eventual B,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).eventually
      (eventually_ge_atTop 8)] with p pred hc hb Ω _ μ _ m q N G l r t hg h ht hN
  have hp : 1 ≤ p := by linarith [hc.1]
  have hpos : 0 < p := by linarith
  have hb' : 0 < band p := by unfold band; positivity
  have hsb : band p ≤ 1/8 := by
    rw [band,show -(1:ℝ)/200 = -(1/200) by ring,rpow_neg hpos.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have hd := hc.2.1
  have hs := parts hp hd h
  refine ⟨fun z => selected N (CombMesh.step q G.step) l (left l p) (right l p) hb'
      (select G (t • z)),measurable_cell G _ t l _ _ hb',
    fun z => fraction hs hp hb' (CombMesh.pos h.count G.pos) (h.width.trans hc.2.2.2.1)
      hsb hd hN _,?_⟩
  intro X Y hX hY he
  obtain ⟨E,hE,he',ha⟩ := pred μ hg h ht hs hX hY he
  exact ⟨E,hE,he',fun ω hω => guard hp hd h hb' hN (ha ω hω)⟩

end OracleCount.Penalised.Extreme.Fast.CombCover
