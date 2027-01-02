module
public import Penalised.FastFlankGaussian
public import Penalised.FastCombRefresh
import Mathlib.Tactic

/-! Turn raw increment support into the count cap and rare failure budget required of a redraw group. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankRefresh
open Real Set MeasureTheory ProbabilityTheory Filter Topology PressureGrid PressureGaussian PressureSlope RigidityTheorem RigidityWinner RefreshNormal FlankLocal FlankTotal RefreshFrame RefreshPilot RefreshPlan RefreshGrid RefreshSupport RefreshSwap FlankGaussian
open scoped Classical

variable {m : ℕ} {G : Grid m} {R : Rotation m} {U : Set (Fin m)}
  {p l r t : ℝ} {E : Set (Vec m)}

def Supported (G : Grid m) (R : Rotation m) (U : Set (Fin m)) (l r : ℝ) :=
  ∀ j ∈ U, ∀ i : Fin m, ((i.val:ℝ)+1)*G.step ∉ Ioc l r →
    (R ((EuclideanSpace.basisFun (Fin m) ℝ) j)) i = 0

def raw (R : Rotation m) := (frame (original m) R).input

theorem expand (R : Rotation m) (x : Draw m) (i : Fin m) :
    raw R x i = ∑ j, x (j,0) * (R ((EuclideanSpace.basisFun (Fin m) ℝ) j)) i := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let f := (PiLp.proj 2 (fun _ : Fin m => ℝ) i).toLinearMap.comp R.toLinearEquiv.toLinearMap
  change f (WithLp.toLp 2 (project (original m) x)) = _
  rw [← b.sum_repr (WithLp.toLp 2 (project (original m) x)),map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,show (b.repr _).ofLp j = x (j,0) from EuclideanSpace.basisFun_repr ..]
  rfl

theorem off {P : Pilot m} (hs : Supported G R P.allowed l r) (x : Draw m) :
    Off G l r (raw R x) (raw R (moved (shuffle P) x)) := by
  intro i hi
  rw [expand,expand]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ P.chosen x
  · rw [hs j (P.sub x hj) i hi,mul_zero,mul_zero]
  simp [moved,shuffle,replaceOn,hj]

theorem support_of_fine {q N : ℕ} {A : ℝ} {slot : Fin m → Fin N}
    (hs : CombRefresh.Supported R U slot G q l r A) : Supported G R U l r := by
  intro j hj i hi
  have h : CombFine.Local q G.step l r (R ((EuclideanSpace.basisFun (Fin m) ℝ) j)).ofLp :=
    hs.localize j hj
  exact of_not_not (fun hn => hi (h.support i hn))

structure Control (G : Grid m) (p : ℝ) (E : Set (Vec m)) : Prop where
  experiment : Experiment G p
  large : 125 ≤ p
  meas : MeasurableSet E
  rare : (joint (Fin m)).real E ≤ p^(-226:ℝ)
  good : ∀ z ∉ E, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)), Qualified G (t • z) p

theorem eventual :
    ∀ᶠ p : ℝ in atTop, ∀ {m : ℕ} {G : Grid m}, Experiment G p → ∃ E, Control G p E := by
  filter_upwards [RigidityWinner.eventual,eventually_ge_atTop (125:ℝ)] with p h hp m G hg
  obtain ⟨E,hE,he,hg'⟩ := h hg
  exact ⟨E,hg,hp,hE,he,hg'⟩

def limits (G : Grid m) (R : Rotation m) (P : Pilot m) (p t : ℝ) (E : Set (Vec m)) : Limits m :=
  ⟨FlankTotal.cost p / (m*G.step),raw R ⁻¹' E,CombRefresh.miss R G P t⟩

theorem Control.nonneg (h : Control G p E) : 0 ≤ FlankTotal.cost p :=
  add_nonneg (by norm_num) (mul_nonneg (by norm_num) (log_nonneg (by linarith [h.large])))

theorem Control.tail (h : Control G p E) (R : Rotation m) :
    (joint (Axis m)).real (raw R ⁻¹' E) ≤ p^(-120:ℝ) := by
  rw [raw,(CombRefresh.standard R (original m)).measureReal_preimage h.meas.nullMeasurableSet]
  exact h.rare.trans (rpow_le_rpow_of_exponent_le (by linarith [h.large]) (by norm_num))

variable {κ : Type} {Q : Plan m κ} {L : κ → Limits m} {j : κ}

theorem Control.check (h : Control G p E) (ht : t ∈ Icc (pos (p+2)) (pos (p-1)))
    (hw : Window G p l r) (hs : Supported G R (Q.pilot j).allowed l r)
    (hl : L j = limits G R (Q.pilot j) p t E) : Check G R Q L t j := by
  have hh := mul_pos (Nat.cast_pos.mpr G.size) G.pos
  constructor
  · rw [hl]
    exact (frame (original m) R).meas h.meas
  · rw [hl]
    exact miss_meas ..
  · rw [hl]
    exact div_nonneg h.nonneg hh.le
  · intro x _ hx hy _
    rw [hl] at hx hy ⊢
    exact FlankTotal.rate h.experiment.full (h.good (raw R x) hx t ht)
      (h.good (raw R (redraw Q j x)) hy t ht) hw (exterior (off (P := Q.pilot j) hs x) t)
  intro x _ hx
  rw [hl] at hx
  exact of_not_not hx

end OracleCount.Penalised.Extreme.Fast.FlankRefresh
