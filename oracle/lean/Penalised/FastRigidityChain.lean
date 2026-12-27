module
public import Penalised.FastRigidityMass
import Mathlib.Tactic

/-! Dyadic translation bound for any selected contiguous patch. At each split only the right reference chain moves. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityChain
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalWindow SurvivalFeasible RigidityMass RigidityUniform RigidityArea
open scoped Classical

variable {m d : ℕ} {G : Grid m} {z : Vec m} {x u y M : ℝ} {D B E : Bins}
local notation "W" => RefreshPrune.noise G z

def total (G : Grid m) (z : Vec m) (D : Bins) :=
  ∑ e ∈ D, RigidityArea.cross G (RefreshPrune.noise G z) e.1 e.2

def Estimate (G : Grid m) (z : Vec m) (M x : ℝ) (D : Bins) (d : ℕ) :=
  |total G z D - chain G (RefreshPrune.noise G z) x D.card| ≤
    6*M*(d+1)*RigidityMass.weight D

theorem one (H : Good G z M) (hd : piece G x y D) (hc : D.card = 1) :
    Estimate G z M x D 0 := by
  obtain ⟨hx,hy⟩ := RigiditySplit.endpoints hd (by omega)
  have he := RigiditySplit.single hd hc
  subst D
  have h := RigidityLeaf.leaf H (align hx) (align hy) (hd.2 (x,y) (by simp))
  have hm := H.scale
  simp only [Estimate,total,Finset.card_singleton,Finset.sum_singleton,RigidityMass.weight,
    deviation,Nat.cast_one,Nat.cast_zero,zero_add,mul_one,one_mul]
  exact h.trans (by gcongr; norm_num)

theorem join (H : Good G z M) (hb : piece G x u B) (he : piece G u y E)
    (h : Disjoint B E) (hc : 0 < B.card) (hi : 0 < E.card) (hn : E.card ≤ m)
    (h₁ : Estimate G z M x B d) (h₂ : Estimate G z M u E d) :
    Estimate G z M x (B ∪ E) (d+1) := by
  have hx := align (RigiditySplit.endpoints hb hc).1
  have hu := align (RigiditySplit.endpoints he hi).1
  have hm := H.scale
  have hs := (RigidityTranslate.translation H (RigidityArea.shift G hx H.unit B.card) hu hn).trans
    (mul_le_mul_of_nonneg_left (shift_le hb hc h) (by positivity))
  have hw := mul_le_mul_of_nonneg_left (combine h)
    (by positivity : 0 ≤ 6*M*((d:ℝ)+1))
  have hsum : total G z (B ∪ E) = total G z B + total G z E := Finset.sum_union h
  unfold Estimate at h₁ h₂ ⊢
  rw [hsum,Finset.card_union_of_disjoint h,chain_add,Nat.cast_succ]
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp hs,hw])

theorem estimate (H : Good G z M) (hd : piece G x y D) (hc : 0 < D.card)
    (hn : D.card ≤ m) (ht : D.card ≤ 2^d) : Estimate G z M x D d := by
  induction d generalizing x y D with
  | zero =>
    rw [pow_zero] at ht
    exact one H hd (by omega)
  | succ d ih =>
    by_cases hs : D.card ≤ 2^d
    · have hh := ih hd hc hn hs
      have hm := H.scale
      have hp : 0 ≤ RigidityMass.weight D := sqrt_nonneg _
      exact le_trans (show |total G z D - chain G W x D.card| ≤ 6*M*((d:ℝ)+1)*RigidityMass.weight D
        from hh) (by gcongr; simp)
    obtain ⟨u,B,E,rfl,h,hb,he,hB,_⟩ := RigiditySplit.cut hd (lt_of_not_ge hs)
    rw [Finset.card_union_of_disjoint h] at hn hs ht
    rw [pow_succ] at ht
    have h₁ : 0 < B.card := hB ▸ (by positivity : 0 < 2^d)
    have h₂ : 0 < E.card := by omega
    exact join H hb he h h₁ h₂ (by omega) (ih hb h₁ (by omega) hB.le)
      (ih he h₂ (by omega) (by omega))

theorem bound (H : Good G z M) (hd : piece G x y D) (hc : 0 < D.card)
    (hn : D.card ≤ m) (ht : D.card ≤ 2^d) :
    |total G z D| ≤ 3*M*√D.card + 6*M*(d+1)*RigidityMass.weight D := by
  have hr := RigidityTranslate.root H (align (RigiditySplit.endpoints hd hc).1) hn
  have hs := estimate H hd hc hn ht
  unfold Estimate at hs
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hr,abs_le.mp hs])

end OracleCount.Penalised.Extreme.Fast.RigidityChain
