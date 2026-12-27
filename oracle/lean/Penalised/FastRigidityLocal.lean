module
public import Penalised.FastRigidityAbsorb
import Mathlib.Tactic

/-! Rigidity on each selected contiguous patch of span between k/2 and 2k. The proof works at both boundaries and with ties. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityLocal
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalWindow SurvivalMenu RigidityMass RigidityBalance
open scoped Classical

variable {m k d : ℕ} {G : Grid m} {z : Vec m} {M t x y : ℝ} {D : Bins}

def Wins (G : Grid m) (z : Vec m) (t x y : ℝ) (D : Bins) :=
  piece G x y D ∧ D ⊆ select G (t • z)

def Controlled (k : ℕ) (M : ℝ) (D : Bins) :=
  deviation D ≤ 10000*M^2 ∧ k * squares D ≤ 303000*M^4

theorem localize (hg : Full G) (P : Params G z k d M t) (hw : Wins G z t x y D)
    (hs : y-x ∈ Icc ((k:ℝ)/2) (2*k)) : Controlled k M D := by
  have h : x < y := by linarith [hs.1,P.kpos]
  have hc := RigidityAbsorb.positive hw.1 h
  obtain ⟨hx,hy⟩ := RigiditySplit.endpoints hw.1 hc
  obtain ⟨E,he,hu⟩ := RigidityRound.competitor P.large P.fine P.good.unit hx hy hs.1
  have hb := local_optimum hg hw.1 he hw.2 (SurvivalSafe.endpoints hx).1 (SurvivalSafe.endpoints hy).2
  exact RigidityAbsorb.conclude P (cardinal hw.1 h hs.2)
    (RigidityAbsorb.compare P hw.1 he h hs.2 hu hb)

theorem run (hg : Full G) (P : Params G z k d M t) (hw : Wins G z t x y D)
    (hc : D.card = k) : Controlled k M D := by
  have hh : 0 < D.card := by rw [hc]; exact_mod_cast P.kpos
  have hd := RigidityRound.counts hw.1 (RigiditySplit.span hw.1 hh)
  rw [hc] at hd
  exact localize hg P hw ⟨by linarith [hd.1],by linarith [hd.2]⟩

theorem restriction (hg : Full G) (P : Params G z k d M t) {u v : ℝ × ℝ}
    (hu : u ∈ select G (t • z)) (hv : v ∈ select G (t • z))
    (hs : v.2-u.1 ∈ Icc ((k:ℝ)/2) (2*k)) :
    Controlled k M (insideBins (select G (t • z)) u.1 v.2) := by
  have hd := (hg _).mp ((winner G).mem (t • z))
  exact localize hg P ⟨SurvivalWindow.restrict hd hu hv,Finset.filter_subset ..⟩ hs

theorem Controlled.discrepancy (h : Controlled k M D) (hd : piece G x y D) (hs : x < y) :
    |y-x-D.card| ≤ 10000*M^2 := by
  rw [sub_sub]
  exact (deviation_le hd (RigidityAbsorb.positive hd hs)).trans h.1

theorem Controlled.bin (h : Controlled k M D) {e : ℝ × ℝ} (he : e ∈ D) :
    k * (e.2-e.1-1)^2 ≤ 303000*M^4 := by
  have hh : (e.2-e.1-1)^2 ≤ squares D :=
    Finset.single_le_sum (f := fun e => (e.2-e.1-1)^2) (fun _ _ => sq_nonneg _) he
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans h.2

theorem Controlled.phase (h : Controlled k M D) {B : Bins} (hb : piece G x y B)
    (hs : x < y) (hi : B ⊆ D) :
    k * (y-x-B.card)^2 ≤ B.card * (303000*M^4) := by
  have he : squares B ≤ squares D := Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => sq_nonneg _)
  have hc := pow_le_pow_left₀ (abs_nonneg _) (deviation_le hb (RigidityAbsorb.positive hb hs)) 2
  rw [sq_abs,← sub_sub] at hc
  have hw := (hc.trans (cauchy B)).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg k)).trans (by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _))

end OracleCount.Penalised.Extreme.Fast.RigidityLocal
