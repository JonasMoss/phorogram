module
public import Penalised.FastCombTransfer
public import Penalised.FastRigidityWinner
import Mathlib.Tactic

/-! A separated pair of compatible labels has small probability for any two Gaussian marginals with a common exterior and common coarse data. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombCoupled
open Real Set MeasureTheory ProbabilityTheory RefreshNormal PressureGrid PressureGaussian RigidityRates RigidityClass RigidityLabels CombMix CombPrediction
open scoped Classical

variable {m q : ℕ} {G : Grid m} {t x y w v B p l r : ℝ}

structure Block (G : Grid m) (q : ℕ) (t p B l r : ℝ) : Prop where
  full : SurvivalMenu.Full G
  positive : 0 < t
  count : 0 < q
  width : CombMesh.step q G.step ≤ B*p^(-(1:ℝ)/6)
  size : (m:ℝ) ≤ p^(40:ℝ)
  lo : 0 ≤ l
  hi : r ≤ m*G.step
  length : r-l = (RigidityScale.length p:ℝ)

def contrast {b : ℝ} (ha : (menu G x y b w).Nonempty) (hb : (menu G x y b v).Nonempty)
    (t : ℝ) (z : Vec m) := value ha (path G (t • z)) - value hb (path G (t • z))

theorem meas {b : ℝ} (ha : (menu G x y b w).Nonempty) (hb : (menu G x y b v).Nonempty) (t : ℝ) :
    Measurable (contrast ha hb t) := by
  have hp : Continuous (fun z : Vec m => path G (t • z)) := by
    refine continuous_pi fun u => ?_
    unfold path
    refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ ?_))
    intro i _
    by_cases he : ((i.val:ℝ)+1)*G.step ≤ u <;> simp [he] <;> fun_prop
  exact ((continuous_value ha).comp hp).measurable.sub ((continuous_value hb).comp hp).measurable

theorem conditional (h : Block G q t p B l r) (hp : conditions p B) (hB : 0 ≤ B)
    (hx : 0 ≤ x) (hy : y ≤ m*G.step) (hs : y-x = RigidityRates.span p)
    (ha : (menu G x y (band p) w).Nonempty) (hb : (menu G x y (band p) v).Nonempty)
    (hsep : ¬ Near (10*band p) v w) (a : Vec m) :
    (trial m).real (duo q G.step l r (CombUnit.direction q G.step x y (band p) w) a ⁻¹'
      CombTransfer.cross (contrast ha hb t)) ≤ RigiditySaving.factor * RigiditySaving.loss p := by
  let u : Vec m := CombUnit.direction q G.step x y (band p) w
  have he : l ≤ r := by linarith [h.length,Nat.cast_nonneg (α:=ℝ) (RigidityScale.length p)]
  obtain ⟨hp,hr,hb',ha',hc,_⟩ := hp
  have hw : CombSignal.Window m q G.step x y (band p) :=
    ⟨⟨h.count,G.pos,h.width.trans ha',hb',by linarith⟩,hx,hy⟩
  have hf := CombSpace.family h.count (h.width.trans (ha'.trans hb')) h.lo h.hi he
    (origin q G.step l r u a)
  let P := CombAdapter.pair hw hf h.full ha hb hsep h.positive
  have hv : |P.t| * √(RigidityRates.span p * band p) ≤ RigidityConditional.speed P * 10 := by
    rw [← hs]
    exact CombUnit.normalized hw w h.positive (by linarith)
  have h₁ : MeasurePreserving (fun z : Input m => (z.1,z.2.1)) (trial m)
      (normal.prod (gaussian m)) := (MeasurePreserving.id normal).prod measurePreserving_fst
  have h₂ : MeasurePreserving (fun z : Input m => (z.1,z.2.2)) (trial m)
      (normal.prod (gaussian m)) := (MeasurePreserving.id normal).prod measurePreserving_snd
  refine RigiditySaving.single P (by linarith) h.size hc
    (RigiditySaving.normalized P hp h.length hB h.width hv)
    (Z := Prod.fst) (X := fun z => z.2.1) (X' := fun z => z.2.2)
    measurePreserving_fst h₁.hasLaw h₂.hasLaw ?_
  exact fun _ hz => ⟨sub_nonneg.mp hz.1,sub_nonpos.mp hz.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → Vec m} {E : Set Ω}

theorem separated (h : Block G q t p B l r) (hp : conditions p B) (hB : 0 ≤ B)
    (hx : 0 ≤ x) (hy : y ≤ m*G.step) (hs : y-x = RigidityRates.span p)
    (hsep : ¬ Near (10*band p) v w)
    (hX : MeasurePreserving X μ (gaussian m)) (hY : MeasurePreserving Y μ (gaussian m))
    (he : ∀ ω ∈ E, CombFine.Local q G.step l r (X ω - Y ω) ∧
      Matches G x y (band p) w (t • X ω) ∧ Matches G x y (band p) v (t • Y ω)) :
    μ.real E ≤ 2*(RigiditySaving.factor * RigiditySaving.loss p) := by
  have hδ : 0 ≤ RigiditySaving.factor * RigiditySaving.loss p := by
    have : 0 < p := by linarith [hp.1]
    unfold RigiditySaving.factor RigiditySaving.loss
    positivity
  rcases E.eq_empty_or_nonempty with he'|⟨ω,hω⟩
  · rw [he',measureReal_empty]
    positivity
  obtain ⟨_,h₁,h₂⟩ := he ω hω
  obtain ⟨ha,_⟩ := agrees h.full _ h₁.1 h₁.2.1 h₁.2.2
  obtain ⟨hb,_⟩ := agrees h.full _ h₂.1 h₂.2.1 h₂.2.2
  have hw : CombSignal.Window m q G.step x y (band p) :=
    ⟨⟨h.count,G.pos,h.width.trans hp.2.2.2.1,hp.2.2.1,by linarith [hp.2.1]⟩,hx,hy⟩
  refine CombTransfer.coupled hX hY (meas ha hb t) (CombUnit.unit hw w)
    (CombSpace.vanishes x y (band p) w) hδ (conditional h hp hB hx hy hs ha hb hsep) ?_
  intro z hz
  obtain ⟨hl,h₁,h₂⟩ := he z hz
  exact ⟨hl,sub_nonneg.mpr (dominates h.full h₁ ha hb),sub_nonpos.mpr (dominates h.full h₂ hb ha)⟩

end OracleCount.Penalised.Extreme.Fast.CombCoupled
