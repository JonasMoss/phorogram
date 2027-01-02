module
public import Penalised.FastOuterCondition
public import Penalised.FastOuterParams
public import Penalised.FastOuterEmpty
import Mathlib.Tactic

/-! On a fixed label slice the table can be evaluated on the exterior
coordinate alone. The table and endpoint correction below use the very
same motion as the coupled empirical tests. The exterior law retains
the mass of the slice. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterLaw
open MeasureTheory Real Set GeneralPilot HaarRisk ScanSlice ScanPhysical
open ScanHungarian ScanTransfer ScanPooled ScanWinShift

variable {n : ℕ} {I : Finset (Fin n)} {P : Measure (Input I.card)}
  {G : ScanClock.Weight} {f D : ℝ → ℝ}
  {y h τ p C c w α ρ L σ r R x ε : ℝ}

theorem dummy_meas (I : Finset (Fin n)) (f : ℝ → ℝ) (y p : ℝ) :
    Measurable (dummy I f y p) :=
  (join_meas I (ScanQuant.quant_meas f y p)).comp
    (measurable_id.prodMk (measurable_const (a := fun _ : Fin I.card => (0:ℝ))))

/-- The table version is chosen before the interior coupling. Its
correctness on the joint space holds for every such coupling. -/
theorem modification (loc : Location f y (y+h*τ) h τ p G) (I : Finset (Fin n))
    (hw : 0 < w) (hw' : w ≤ 1) (ha : 0 ≤ α) (hρ : 0 ≤ ρ) (z v σ a L ξ : ℝ) :
    ∃ T : Outside I → Table, Nonempty (ScanWinMeas.Params T OuterParams.Param) ∧
      ((fun X => OuterTable.full (dummy I f y p X) w y h τ ρ α z v σ a L ξ)
        =ᵐ[ScanPhysical.window f y (y+h*τ) I] T) ∧
      ∀ {C c : ℝ} {P : Measure (Input I.card)}, Experiment G τ C c P →
        ∀ᵐ ω ∂(ScanPhysical.window f y (y+h*τ) I).prod P,
          OuterTable.full (obs I f y p ω) w y h τ ρ α z v σ a L ξ = T ω.1 := by
  have := loc.dens.prob
  obtain ⟨T,hT,heq⟩ := OuterParams.full_modification (ScanPhysical.window f y (y+h*τ) I)
    (dummy_meas I f y p) hw hw' loc.start loc.stop ha ρ z v σ a L ξ
  refine ⟨T,hT,heq,?_⟩
  intro C c P he
  have := he.prob
  filter_upwards [OuterCondition.exterior loc he,
    Measure.quasiMeasurePreserving_fst.ae heq] with ω ho hm
  exact (ho ρ hρ w α z v σ a L ξ).trans hm

/-- In the local score convention the fluctuation is the endpoint of
the corrected long motion. This equality is pathwise. -/
theorem slope_eq {m : ℕ} {d N Q : ℝ} {tab : Table} (hd : 0 < d) (u : Input m)
    (hτ : tab.τ = τ) (hξ : tab.ξ = ScanTransfer.fluct m σ N Q) :
    ScanTransfer.slope hd τ σ N Q u = (tab.ξ - (pair hd τ u).1 tab.τ) / tab.τ := by
  rw [hτ,hξ]
  rfl

variable {s : ScanPooled.Setup f D y h τ σ C c L n}

/-- The exterior table, with the constants of the empirical tests. -/
theorem params (k : Coupled s I P) (hw : 0 < w) (hw' : w ≤ 1) (ha : 0 ≤ α)
    (hρ : 0 ≤ ρ) (x : ℝ) :
    ∃ T : Outside I → Table, Nonempty (ScanWinMeas.Params T OuterParams.Param) ∧
      ∀ᵐ ω ∂joint f y h τ I P,
        let X := readout f y h τ I ω
        let v := ext f y
        let p := ScanDensityClock.mass (ext f) y h τ
        let ξ := ScanTransfer.fluct I.card σ (n*h*v) (n*p)
        let W := (pair s.mesh τ ω.2).1
        let tab := T ω.1
        OuterTable.full X w y h τ ρ α (ScanBlocks.threshold L x 0) v σ (|D y|/√v) L ξ = tab ∧
        tab.τ = τ ∧ tab.g = |D y|/√v*√L ∧
        ScanTransfer.slope s.mesh τ σ (n*h*v) (n*p) ω.2 = (tab.ξ-W tab.τ)/tab.τ := by
  let v := ext f y
  let p := ScanDensityClock.mass (ext f) y h τ
  let ξ := ScanTransfer.fluct I.card σ (n*h*v) (n*p)
  have loc := ScanWindowLaw.physical s.dens s.tile s.start s.stop s.sign
  obtain ⟨T,hT,_,he⟩ := modification loc I hw hw' ha hρ (ScanBlocks.threshold L x 0)
    v σ (|D y|/√v) L ξ
  refine ⟨T,hT,?_⟩
  filter_upwards [he k.expmt] with ω hω
  refine ⟨hω,?_,?_,?_⟩ <;> rw [← hω]
  · rfl
  · rfl
  · exact slope_eq s.mesh ω.2 rfl rfl

/-- Read the proxy of a marked interior test directly as a value of
the exterior table. The mark itself is scored separately. -/
theorem proxy_value {ω : Space I} {tab : Table} {A B o T : ℝ}
    (he : OuterTable.full (readout f y h τ I ω) w y h τ ρ α (ScanBlocks.threshold L x 0)
      (ext f y) σ (|D y|/√(ext f y)) L
      (ScanTransfer.fluct I.card σ (n*h*ext f y)
        (n*ScanDensityClock.mass (ext f) y h τ)) = tab)
    (hA : A ≤ o) (hB : o+T ≤ B) (cost : ℝ) (t : ScanTest.Time T) :
    let X := readout f y h τ I ω
    let v := ext f y
    let p := ScanDensityClock.mass (ext f) y h τ
    let a := |D y|/√v
    let z := ScanBlocks.threshold L x 0
    let W := (pair s.mesh τ ω.2).1
    let j := ScanTransfer.slope s.mesh τ σ (n*h*v) (n*p) ω.2
    (ScanObserved.table X W T α z v σ y h A B o a j L cost).proxy t =
      value tab W (o+t.val) (ScanObserved.anchor X α z v σ y h A B a L cost) := by
  intro X v p a z W j
  refine ScanObserved.proxy_value (D := tab) (g := a) (j := j) (L := L)
    X W α z v σ y h cost hA hB ?_ ?_ t
  · rw [← he]
    rfl
  · rw [← he]
    rfl

end OracleCount.Penalised.Extreme.Fast.OuterLaw
