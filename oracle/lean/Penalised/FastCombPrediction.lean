module
public import Penalised.FastCombAdapter
import Mathlib.Tactic

/-! Apply the normalized comb to two actual narrow winners. Their selected labels can be arbitrary compatible labels. The probability estimate only needs separate joint laws with the revealed coordinate. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombPrediction
open Real Set MeasureTheory ProbabilityTheory Topology Filter PressureGrid PressureGaussian RigidityClass RigidityLabels RigidityHeight RigidityConcentration RigidityRates RefreshNormal CombAdapter CombFrame
open scoped Classical

variable {m n q : ℕ} {G : Grid m} {T : Vec n → Vec m} {l r t x y b w v p B : ℝ}

def Matches (G : Grid m) (x y b w : ℝ) (z : Vec m) :=
  narrow (select G z) ∧ close (select G z) (fitted (path G z)) ∧ Fits (select G z) x y b w

theorem dominates (hg : SurvivalMenu.Full G) {z : Vec m} (h : Matches G x y b w z)
    (ha : (menu G x y b w).Nonempty) (hb : (menu G x y b v).Nonempty) :
    value hb (path G z) ≤ value ha (path G z) := by
  obtain ⟨_,he⟩ := agrees hg z h.1 h.2.1 h.2.2
  obtain ⟨c,hc⟩ := (attained hg hb (path G z)).2
  rw [he,← hc]
  have hi := (Finset.mem_filter.mp c.member).1
  exact (RigidityHeight.below ((hg _).mp hi) z c.heights).trans ((winner G).best z _ hi)

def conditions (p B : ℝ) :=
  125 ≤ p ∧ 16 ≤ RigidityRates.span p ∧ band p ≤ 1/2 ∧ B*p^(-(1:ℝ)/6) ≤ band p ∧
    (2*RigidityScale.threshold p)^2 * ((8*10*√(12*B))*RigiditySaving.ratio p)^2 ≤
      RigiditySaving.loss p ^ 3 ∧
    (RigiditySaving.pairs p:ℝ) * (RigiditySaving.factor * RigiditySaving.loss p) ≤ p^(-(1:ℝ)/60)

theorem eventual (B : ℝ) : ∀ᶠ p : ℝ in atTop, conditions p B := by
  filter_upwards [eventually_ge_atTop (125:ℝ),RigidityRates.long.eventually (eventually_ge_atTop 16),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6-1/200)).eventually (eventually_ge_atTop B),
    RigiditySaving.room (8*10*√(12*B)),RigiditySaving.final_budget] with p hp hr hb ha hc hd
  have hp' : 0 < p := by linarith
  refine ⟨hp,hr,?_,?_,hc,hd⟩
  · rw [band,show -(1:ℝ)/200 = -(1/200) by ring,rpow_neg hp'.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  rw [band,← le_div_iff₀ (by positivity : 0 < p^(-(1:ℝ)/6)),← rpow_sub hp',
    show -(1:ℝ)/200- -1/6 = 1/6-1/200 by ring]
  exact ha

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {X X' : Ω → Vec n} {E : Set Ω}

theorem disagreement (hp : conditions p B) (hB : 0 ≤ B)
    (hf : Family G q T l r) (hg : SurvivalMenu.Full G)
    (hw : r-l = (RigidityScale.length p:ℝ)) (hs : y-x = RigidityRates.span p)
    (hx : 0 ≤ x) (hy : y ≤ m*G.step) (ht : 0 < t)
    (hA : CombMesh.step q G.step ≤ B * p ^ (-(1:ℝ)/6)) (hn : (n:ℝ) ≤ p^(40:ℝ))
    (hsep : ¬ Near (10*band p) v w)
    (hz : MeasurePreserving Z μ normal)
    (h₁ : HasLaw (fun ω => (Z ω,X ω)) (normal.prod (joint (Fin n))) μ)
    (h₂ : HasLaw (fun ω => (Z ω,X' ω)) (normal.prod (joint (Fin n))) μ)
    (wins : ∀ ω ∈ E,
      Matches G x y (band p) w (t • move G q x y (band p) w T (Z ω) (X ω)) ∧
      Matches G x y (band p) v (t • move G q x y (band p) w T (Z ω) (X' ω))) :
    μ.real E ≤ RigiditySaving.factor * RigiditySaving.loss p := by
  rcases E.eq_empty_or_nonempty with he|⟨ω,hω⟩
  · rw [he,measureReal_empty]
    have : 0 < p := by linarith [hp.1]
    unfold RigiditySaving.factor RigiditySaving.loss
    positivity
  obtain ⟨hp,hr,hb,ha,hc,_⟩ := hp
  have h : CombSignal.Window m q G.step x y (band p) :=
    ⟨⟨hf.count,G.pos,hA.trans ha,hb,by linarith⟩,hx,hy⟩
  obtain ⟨ha',_⟩ := agrees hg _ (wins ω hω).1.1 (wins ω hω).1.2.1 (wins ω hω).1.2.2
  obtain ⟨hb',_⟩ := agrees hg _ (wins ω hω).2.1 (wins ω hω).2.2.1 (wins ω hω).2.2.2
  let P := pair h hf hg ha' hb' hsep ht
  have hk := CombUnit.normalized h w ht (by linarith)
  have hl : |P.t| * √(RigidityRates.span p * band p) ≤ RigidityConditional.speed P * 10 := by
    rw [← hs]
    exact hk
  refine RigiditySaving.single P (by linarith) hn hc
    (RigiditySaving.normalized P hp hw hB hA hl) hz h₁ h₂ ?_
  intro a he
  exact ⟨dominates hg (wins a he).1 ha' hb',dominates hg (wins a he).2 hb' ha'⟩

end OracleCount.Penalised.Extreme.Fast.CombPrediction
