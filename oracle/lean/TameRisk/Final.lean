module

public import TameRisk.Main
public import TameRisk.Shape.Main
public import TameRisk.Shape.Power
public import TameRisk.Infinite.Main
public import TameRisk.Infinite.Example
public import TameRisk.Fixed.Main
public import TameRisk.Pieces.Cheap
public import TameRisk.Pieces.Power

/-! # Tame densities: the limits with no condition on the roughness

Written proof: `oracle/entries/roughness.md`, Theorem 4. -/

@[expose] public section
namespace OracleCount.TameRisk

/-- **Tame densities.** For every square integrable density on [0,1] that is definable in an o-minimal structure, the
best bins after and before the data have the limits C J and (3/4)^(2/3) J, also if J is infinite. -/
theorem tame_limit.{u, v} : TameLimit.{u, v} :=
  tameLimit_of tamePieces piecesCheap lowerInfinite squareFixed

end OracleCount.TameRisk
