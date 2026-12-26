module

public import RegularSecond.Noise.LossTail
public import RegularSecond.Noise.WindowUp
public import RegularSecond.Noise.WindowLow
public import RegularSecond.Select.Hindsight
public import RegularSecond.Select.Ranking

/-! # The noise statement, the value of hindsight and the ranking of lag rules on [0,1] -/

@[expose] public section
namespace OracleCount.RegularSecond

/-- **Everything needed about the noise.** -/
theorem noise_facts : NoiseFacts := fun _ _ hf => ⟨Noise.lossTail hf, fun _ _ v ha =>
  ⟨Noise.windowUpper hf ha v, Noise.windowLower hf ha v, Noise.meanSmall hf ha v,
    Noise.pointSmall hf ha v, Noise.menuSmall hf ha v, Noise.nearSmall hf ha v⟩⟩

theorem hindsight_unit : HindsightUnit := hindsight_unit_of_noise noise_facts

theorem ranking_unit : RankingUnit := ranking_unit_of_noise noise_facts

end OracleCount.RegularSecond
