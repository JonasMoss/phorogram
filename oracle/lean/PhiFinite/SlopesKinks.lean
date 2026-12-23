module

public import PhiFinite.Slopes
public import PhiFinite.MatchMain

/-! # Proposition 5

See `oracle/notes/phi-law-finite.md`, section 8. The sums of the kinks per unit length of the
optimal chains on two fine meshes agree. -/

@[expose] public section
namespace OracleCount.PhiFinite

/-- **Proposition 5.** -/
theorem kinks_agree : KinksAgree := kinks_agree_of slopes_agree

end OracleCount.PhiFinite
