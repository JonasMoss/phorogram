module
public import Penalised.FastScanEarly
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Splitting all three pinned coordinates at the last time of a mesh. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanRefresh
open MeasureTheory ProbabilityTheory Set Filter Real ScanSplit ScanShift ScanEntrance
open ScanEarly ScanBessel ScanUnit ScanPin ScanRadial OracleCount.Penalised.Local

theorem shuffle {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (MeasurePreserving.id a).prod (MeasurePreserving.symm _ (measurePreserving_prodAssoc b c d))
  have h₃ := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h₅ := MeasurePreserving.symm _ (measurePreserving_prodAssoc a c (b.prod d))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

def pre (j : ℝ) (X : Paths) : Paths := (early j X.1,early j X.2.1,early j X.2.2)
def state (T : ℝ) (v : Triple) (t : ℝ) (X : Paths) : Triple :=
  (coord T v.1 t X.1,coord T v.2.1 t X.2.1,coord T v.2.2 t X.2.2)

def pinned (T : ℝ) (v : Triple) (X : Paths) (t : ℝ) := radius (state T v t X)
def fill (j : ℝ) (v : Triple) (Y : Paths) (t : ℝ) :=
  radius ((Y.1 t,Y.2.1 t,Y.2.2 t) + (t/j) • v)

abbrev zeroLaw (j : ℝ) := (residual j).prod ((residual j).prod (residual j))

theorem pre_law (j : ℝ) : MeasurePreserving (pre j) law (zeroLaw j) := by
  have h : MeasurePreserving (early j) wiener (residual j) := ⟨measurable_early _,rfl⟩
  exact h.prod (h.prod h)

variable {j D : ℝ}

theorem state_law (hj : 0 < j) (hd : 0 < D) (v : Triple) :
    MeasurePreserving (fun X => (pre j X,state (j+D) v j X)) law
      ((zeroLaw j).prod (triple (varianceAt j D) ((j/(j+D)) • v))) := by
  let G := fun b => gaussian (varianceAt j D) (j/(j+D)*b)
  have h := (shuffle (residual j) (G v.2.1) (residual j) (G v.2.2)).comp
    ((scalar_joint hj hd v.2.1).prod (scalar_joint hj hd v.2.2))
  exact (shuffle (residual j) (G v.1) ((residual j).prod (residual j))
    ((G v.2.1).prod (G v.2.2))).comp ((scalar_joint hj hd v.1).prod h)

theorem zero_start : ∀ᵐ X ∂law, X.1 0 = 0 ∧ X.2.1 0 = 0 ∧ X.2.2 0 = 0 := by
  have h : ∀ᵐ W : Local.Path ∂wiener, W 0 = 0 :=
    wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae ((Measure.quasiMeasurePreserving_fst.ae h).and
      (Measure.quasiMeasurePreserving_snd.ae h)))

theorem filled (hj : 0 < j) (D : ℝ) (v : Triple) :
    ∀ᵐ X ∂law, ∀ t ∈ Icc 0 j, pinned (j+D) v X t =
      fill j (state (j+D) v j X) (pre j X) t := by
  filter_upwards [zero_start] with X h t ht
  unfold pinned state
  rw [interpolate hj D _ X.1 h.1 ht,interpolate hj D _ X.2.1 h.2.1 ht,
    interpolate hj D _ X.2.2 h.2.2 ht]
  rfl

theorem filled_short (hj : 0 < j) (v : Triple) :
    ∀ᵐ X ∂law, ∀ t ∈ Icc 0 j, pinned j v X t = fill j v (pre j X) t := by
  have he (W : Local.Path) (x : ℝ) : coord j x j W = x := by
    unfold coord
    field_simp
    ring
  simpa only [add_zero,state,he] using filled hj 0 v

end OracleCount.Penalised.Extreme.Fast.ScanRefresh
