module
public import Penalised.FastSlopeSumOuterTable
public import Penalised.FastSlopeSumOuterSkip
import Mathlib.Tactic

/-! Exterior measurability for the tilted score, including the option with no cut. See oracle/notes/rare-exterior.md, A proxy for all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterLaw
open Real Set MeasureTheory ScanWinShift SlopeSumOuterFrame SlopeSumMarked SlopeSumOffer PressureValue SlopeSumOuterTable SlopeSumOuterSkip SlopeSumBounds SlopeSumFit OuterCondition
open scoped Classical
variable {n k : ℕ} {X Y : Fin n → ℝ} {F : Bins}
  {w x z y b h τ ρ α p v σ a L ξ A B l r γ K u q : ℝ} {f : ℝ → ℝ}

def full (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) (w x z y h τ ρ α p v σ a L ξ : ℝ) :=
  SlopeSumOuterTable.mk Y H w x z y h τ ρ α p v σ a L ξ (best w x z y (y+h*τ) α p v Y H)

theorem same (hm : sampleMass X l r = sampleMass Y l r) :
    marked α p X (reward γ f h L K u q X) (l,r) =
    marked α p Y (reward γ f h L K u q Y) (l,r) := by
  simp only [marked,reward,amount,PressureValue.charge,powerLoss,longs,
    Finset.sum_filter,Finset.sum_singleton,criterion,penalty,sampleHeight,hm]

theorem equal_sum (ha : Agree X Y y b) (hd : Fits w x z y b F) :
    (∑ e ∈ F, marked α p X (reward γ f h L K u q X) e) =
    (∑ e ∈ F, marked α p Y (reward γ f h L K u q Y) e) := by
  obtain ⟨hf,e,he,hl,hr⟩ := hd
  apply Finset.sum_congr rfl
  intro d hd
  have ht := (hf.1.proper d hd).2.1.le
  apply same
  rcases hf.1.sep d hd e he with rfl|h|h
  · exact ha.mass ht (.inl hl) (.inr hr)
  · exact ha.mass ht (.inl (ht.trans (h.trans hl))) (.inl (h.trans hl))
  exact ha.mass ht (.inr (hr.trans h)) (.inr ((hr.trans h).trans ht))

theorem equal_best (ha : Agree X Y y b) :
    best w x z y b α p v X (reward γ f h L K u q X) =
    best w x z y b α p v Y (reward γ f h L K u q Y) := by
  apply congrArg sSup
  ext s
  constructor <;> rintro ⟨D,hd,rfl⟩ <;> exact ⟨D,hd,by rw [equal_sum ha hd]⟩

theorem equal_row (ha : Agree X Y y (y+h*τ)) (hh : 0 < h) (hρ : 0 ≤ ρ)
    (hf : Allowed w x z y h τ ρ A B F) :
    row X (reward γ f h L K u q X) y h α p v σ a L A B F =
    row Y (reward γ f h L K u q Y) y h α p v σ a L A B F := by
  have hl : y+h*A ≤ y := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh.le
    (show A ≤ 0 by linarith only [hf.before,hρ]))
  have hr : y+h*τ ≤ y+h*B :=
    add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hρ,hf.after]) hh.le) y
  have hd : Fits w x z y (y+h*τ) F := ⟨hf.frame.valid,_,hf.frame.span,hl,hr⟩
  have hlr : y+h*A ≤ y+h*B := (hf.frame.valid.1.proper _ hf.frame.span).2.1.le
  have hm := ha.mass hlr (.inl hl) (.inr hr)
  simp only [row,ScanObserved.anchor,ScanObserved.deviation,ScanPower.observed,
    ha _ (.inl hl),ha y (.inl le_rfl),ha _ (.inr hr),SlopeSumOuterFrame.outside,equal_sum ha hd,
    ScanPower.affine,ScanPower.tangent,hm,same hm]

theorem equal (ha : Agree X Y y (y+h*τ)) (hh : 0 < h) (hρ : 0 ≤ ρ) :
    full X (reward γ f h L K u q X) w x z y h τ ρ α p v σ a L ξ =
    full Y (reward γ f h L K u q Y) w x z y h τ ρ α p v σ a L ξ := by
  unfold full SlopeSumOuterTable.mk
  rw [equal_best ha]
  congr 1
  ext e
  constructor <;> rintro ⟨A,B,F,hf,h⟩ <;>
    exact ⟨A,B,F,hf,by first | rwa [← equal_row ha hh hρ hf] | rwa [equal_row ha hh hρ hf]⟩


open GeneralPilot HaarRisk ScanSlice ScanPhysical ScanHungarian ScanTransfer ScanPooled
variable {G : ScanClock.Weight} {m : ℝ}

theorem modification (loc : Location f y (y+h*τ) h τ m G) (I : Finset (Fin n))
    (J : Site n k f α γ w h L p u x) (hk : 0 ≤ K) (hy : x ≤ y)
    (hb : y+h*τ ≤ x+tileWidth h L) (hv : 0 < v) (hρ : 0 ≤ ρ) (q σ a ξ : ℝ) :
    ∃ T : Outside I → Table, Nonempty (ScanWinMeas.Params T OuterParams.Param) ∧
      ∀ {C c : ℝ} {P : Measure (Input I.card)}, Experiment G τ C c P →
        ∀ᵐ ω ∂(ScanPhysical.window f y (y+h*τ) I).prod P,
          let X := obs I f y m ω
          full X (reward γ f h L K u q X) w x (x+tileWidth h L) y h τ ρ α p v σ a L ξ = T ω.1 := by
  have := loc.dens.prob
  let μ := ScanPhysical.window f y (y+h*τ) I
  have hm := OuterLaw.dummy_meas I f y m
  obtain ⟨s,hs,heq⟩ := skip_modification J μ hm hk hy hb hv q
  have hspan : x < x+tileWidth h L := by
    have := J.safe.small.1
    have : 0 < L := by linarith [J.safe.level]
    exact lt_add_of_pos_right _ (by unfold tileWidth;positivity)
  refine ⟨_,⟨SlopeSumOuterTable.params J.safe.cont J.safe.loss hspan
    w y h τ ρ α p v σ a L ξ K u q hm hs⟩,?_⟩
  intro C c P he
  have := he.prob
  filter_upwards [ScanPhysical.outside loc he,
    Measure.quasiMeasurePreserving_fst.ae heq] with ω ho hω
  dsimp only
  rw [equal ho loc.scale hρ,full]
  change best w x (x+tileWidth h L) y (y+h*τ) α p v (dummy I f y m ω.1)
    (reward γ f h L K u q (dummy I f y m ω.1)) = s ω.1 at hω
  rw [hω]


theorem params {I : Finset (Fin n)} {P : Measure (Input I.card)} {D : ℝ → ℝ} {κ c : ℝ}
    {s : ScanPooled.Setup f D y h τ σ κ c L n} (k₀ : Coupled s I P)
    (J : Site n k f α γ w h L p u x) (hk : 0 ≤ K) (hy : x ≤ y)
    (hb : y+h*τ ≤ x+tileWidth h L) (hv : 0 < ext f y) (hρ : 0 ≤ ρ) (q : ℝ) :
    ∃ T : Outside I → Table, Nonempty (ScanWinMeas.Params T OuterParams.Param) ∧
      ∀ᵐ ω ∂joint f y h τ I P,
        let X := readout f y h τ I ω
        let v := ext f y
        let m := ScanDensityClock.mass (ext f) y h τ
        let ξ := ScanTransfer.fluct I.card σ (n*h*v) (n*m)
        let W := (pair s.mesh τ ω.2).1
        let tab := T ω.1
        full X (reward γ f h L K u q X) w x (x+tileWidth h L) y h τ ρ α p v σ (|D y|/√v) L ξ = tab ∧
        tab.τ = τ ∧ tab.g = |D y|/√v*√L ∧
        ScanTransfer.slope s.mesh τ σ (n*h*v) (n*m) ω.2 = (tab.ξ-W tab.τ)/tab.τ := by
  let v := ext f y
  let m := ScanDensityClock.mass (ext f) y h τ
  let ξ := ScanTransfer.fluct I.card σ (n*h*v) (n*m)
  have loc := ScanWindowLaw.physical s.dens s.tile s.start s.stop s.sign
  obtain ⟨T,hT,he⟩ := modification loc I J hk hy hb hv hρ q σ (|D y|/√v) ξ
  refine ⟨T,hT,?_⟩
  filter_upwards [he k₀.expmt] with ω hω
  refine ⟨hω,?_,?_,?_⟩ <;> rw [← hω]
  · rfl
  · rfl
  · exact OuterLaw.slope_eq s.mesh ω.2 rfl rfl

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterLaw
