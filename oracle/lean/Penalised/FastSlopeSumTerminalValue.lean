module
public import Penalised.FastSlopeSumTerminal
import Mathlib.Tactic

/-! The short-free real-cut optimum is measurable and agrees exactly with terminal penalised values away from the exceptional event. See oracle/notes/response-pressure.md, Terminal comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTerminalValue
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds
  SlopeSumMarked SlopeSumTrial SlopeSumTileBound SlopeSumOffer ShapeResidual ScanPower
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B D S : Bins}
  {a b c u w h L p m U l r x y z α K M T R γ q v s : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ} {e d : ℝ × ℝ}


open OuterCode SlopeSumPatch SlopeSumFit SlopeSumTerminal
variable {k : ℕ} {ν : Measure (Fin n → ℝ)} {δ : ℝ}

def AllLong (w x h L : ℝ) (D : Bins) :=
  Feasible w x (x+tileWidth h L) D ∧ ∀ e ∈ D, h/L^6 < e.2-e.1

def clean (f : ℝ → ℝ) (α γ w h L K p v x : ℝ) (Y : Fin n → ℝ) :=
  sSup {z | ∃ D, AllLong w x h L D ∧ offer f α γ h L K p v 0 Y D = z}

theorem unchanged (hd : AllLong w x h L D) (f : ℝ → ℝ)
    (α γ K p v q : ℝ) (Y : Fin n → ℝ) :
    offer f α γ h L K p v q Y D = offer f α γ h L K p v 0 Y D := by
  unfold offer
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  simp only [marked,reward,fee,ite_eq_right (hd.2 e he).not_ge]

theorem legal (J : Site n k f α γ w h L p v x)
    (hD : Regular f α γ h L p v x D) : AllLong w x h L D :=
  ⟨(J.legal_patch hD).1,fun e he => J.cutoff.trans_le (hD.2 e he).1⟩

theorem all_meas (ht : 0 < tileWidth h L) (w x : ℝ) :
    MeasurableSet {q : Code | AllLong w x h L (decode q)} := by
  refine MeasurableSet.inter (SlopeSumFree.feasible_meas ht w x)
    (forall_meas measurable_id ?_)
  exact fun _ he => measurableSet_lt measurable_const (he.snd.sub he.fst)

variable (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K)
include J hk

theorem above (Y : Fin n → ℝ) (hD : AllLong w x h L D) :
    offer f α γ h L K p v 0 Y D ≤ clean f α γ w h L K p v x Y := by
  refine le_csSup ⟨tileWidth h L * SlopeSumEnvelope.ceiling n k + h * (n * (K + |(0:ℝ)|)),?_⟩ ⟨D,hD,rfl⟩
  rintro _ ⟨E,hE,rfl⟩
  exact (le_abs_self _).trans (crude J hk Y 0 hE.1)

omit hk in
theorem below (Y : Fin n → ℝ) (hb : ∀ D, AllLong w x h L D →
    offer f α γ h L K p v 0 Y D ≤ z) :
    clean f α γ w h L K p v x Y ≤ z := by
  obtain ⟨D,hD⟩ := J.exists_patch
  refine csSup_le ⟨_,D,legal J hD,rfl⟩ ?_
  rintro _ ⟨E,hE,rfl⟩
  exact hb _ hE

omit hk in
theorem approx (Y : Fin n → ℝ) (he : 0 < δ) :
    ∃ D, AllLong w x h L D ∧
      clean f α γ w h L K p v x Y ≤ offer f α γ h L K p v 0 Y D + δ := by
  by_contra! h'
  exact (sub_lt_self _ he).not_ge (below J Y fun D hD => le_sub_iff_add_le.mpr (h' D hD).le)

theorem meas [SFinite ν] : AEMeasurable (clean f α γ w h L K p v x) ν := by
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  have ht : 0 < tileWidth h L := by unfold tileWidth; positivity
  let U := {r : (Fin n → ℝ) × Code | AllLong w x h L (decode r.2) ∧
    t < offer f α γ h L K p v 0 r.1 (decode r.2)}
  have hu : MeasurableSet U := (measurable_snd (all_meas ht w x)).inter
    (measurableSet_lt measurable_const (code J.safe.cont J.safe.loss n α h L K p v 0))
  have eq : (clean f α γ w h L K p v x) ⁻¹' Ioi t = {Y | ∃ c, (Y,c) ∈ U} := by
    ext Y
    change t < clean f α γ w h L K p v x Y ↔ _
    constructor
    · intro he
      by_contra hbad
      refine he.not_ge (below J Y ?_)
      intro D hD
      exact le_of_not_gt fun h => hbad ⟨encode D,by simpa [U] using And.intro hD h⟩
    rintro ⟨c,hc,he⟩
    exact he.trans_le (above J hk Y hc)
  rw [eq]
  exact ScanWinMeas.projects U hu

theorem integrable [IsFiniteMeasure ν] : Integrable (clean f α γ w h L K p v x) ν := by
  refine (integrable_const (tileWidth h L * SlopeSumEnvelope.ceiling n k + h * (n * (K + |(0:ℝ)|)))).mono'
    (meas J hk).aestronglyMeasurable (Eventually.of_forall fun Y => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨D,hD⟩ := J.exists_patch
  have hd := legal J hD
  exact abs_le.mpr ⟨(abs_le.mp (crude J hk Y 0 hd.1)).1.trans (above J hk Y hd),
    below J Y fun _ he => (le_abs_self _).trans (crude J hk Y 0 he.1)⟩


theorem le_value (q : ℝ) (Y : Fin n → ℝ) :
    clean f α γ w h L K p v x Y ≤ value f α γ w h L K p v q x Y := by
  refine below J Y fun D hD => ?_
  rw [← unchanged hD f α γ K p v q]
  exact SlopeSumOffer.above J hk q Y hD.1

theorem equal (hc : Clear f Y α γ w h L x (x+tileWidth h L) K p q) :
    value f α γ w h L K p v q x Y = clean f α γ w h L K p v x Y := by
  refine le_antisymm ?_ (le_value J hk q Y)
  apply le_of_forall_pos_le_add
  intro ε he
  have hh := J.safe.small.1
  obtain ⟨D,hD,hd⟩ := SlopeSumOffer.approx J hk q Y (lt_min he hh)
  have htrial : Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v q Y)) D := by
    refine ⟨hD,fun E hE => ?_⟩
    apply le_of_mul_le_mul_left _ hh
    rw [mul_add,mul_one]
    exact (SlopeSumOffer.above J hk q Y hE).trans
      (hd.trans (add_le_add le_rfl (min_le_right ..)))
  have hall : AllLong w x h L D := ⟨hD,hc v J.tilt D htrial⟩
  rw [unchanged hall] at hd
  exact hd.trans (add_le_add (above J hk Y hall) (min_le_left ..))


/-- The same event treats a high base price with zero surcharge. -/
theorem large (he : Effective f Y α γ w h L x K U c) (hp : L+c*log L ≤ p) :
    value f α γ w h L K p v 0 x Y = clean f α γ w h L K p v x Y := by
  have hp' : p ∈ Icc 0 (2*L) := ⟨by linarith [J.price.1,J.safe.level],J.price.2⟩
  exact equal J hk (he p hp' 0 le_rfl (by simpa only [zero_div,add_zero] using hp))

end OracleCount.Penalised.Extreme.Fast.SlopeSumTerminalValue
