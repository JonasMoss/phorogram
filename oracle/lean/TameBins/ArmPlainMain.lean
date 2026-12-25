module

public import TameBins.ArmPlain
import TameBins.ZoneVar
import TameBins.ZoneCuts
import TameBins.ZoneComp
import TameBins.EnvelopeZone
import TameBins.LongMain

/-!
# Theorem A without hypotheses

`armPlain` is Theorem A. `armSmall_of_not_critical` is the statement of `Rest.ArmSmall` at each
curved end that is not critical, so in full for a density in the class without critical ends.
-/

open Filter
noncomputable section
@[expose] public section
namespace TameBins.Zone
open Rest (End SmallArm CurvedEnd)

/-- **Theorem A.** -/
theorem armPlain : ArmPlain :=
  armPlain_of zoneVariance (zoneCompare Long.noLongBin zoneCuts Envelope.zoneEnvelope)
    Envelope.zoneEnvelope

/-- **Short arms have a small variance**, at all curved ends that are not critical. -/
theorem armSmall_of_not_critical {f : ℝ → ℝ} {D : Set ℝ} (hf : Shape f) (hD : IsDomain f D)
    {e : End} (he : CurvedEnd f e) (hc : ¬ Critical f e) {δ : ℝ} (hδ : 0 < δ) :
    (∃ᶠ c in e.filter, SmallArm f D (fun _ X => least f D X) (e.arm c) δ) ∧
      ∃ᶠ c in e.filter, SmallArm f D (fun _ X => greatest f D X) (e.arm c) δ :=
  smallArm_of_plain armPlain armThin hf hD he hc hδ

end TameBins.Zone
