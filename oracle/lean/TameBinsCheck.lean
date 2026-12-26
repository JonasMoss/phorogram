import TameBins

/-! The definitions in `TameBins/Defs.lean`: best histograms exist, the counts are measurable, and
they agree with the definitions in the other libraries. -/

open TameBins

#check @best_nonempty
#check @counts_attained
#check @least_unit
#check @greatest_unit
#check @counts_half
#check @least_line
#check @greatest_line
#check @aemeasurable_least
#check @aemeasurable_greatest

#print axioms best_nonempty
#print axioms counts_attained
#print axioms least_unit
#print axioms greatest_unit
#print axioms counts_half
#print axioms least_line
#print axioms greatest_line
#print axioms aemeasurable_least
#print axioms aemeasurable_greatest

/-! The class: densities that are in it, one that is not, and what the hypotheses of the goals say. -/

#check @normal_inClass
#check @cauchy_inClass
#check @exponential_inClass
#check @uniform_inClass
#check @twoStep_inClass
#check @rootPole_inClass
#check @logSq_inClass
#check @logLog_inClass
#check @wiggle_not_shape
#check @logSq_index
#check @logLog_index
#check @exists_slope_iff
#check @exists_flats

#print axioms normal_inClass
#print axioms cauchy_inClass
#print axioms exponential_inClass
#print axioms uniform_inClass
#print axioms twoStep_inClass
#print axioms rootPole_inClass
#print axioms logSq_inClass
#print axioms logLog_inClass
#print axioms wiggle_not_shape
#print axioms logSq_index
#print axioms logLog_index
#print axioms exists_slope_iff
#print axioms exists_flats

/-! The count law: the law of the bins inside a window. -/

#check (window_goal : WindowGoal)
#print axioms window_goal

/-! Densities that are definable in an o-minimal structure belong to the classes. -/

#check (tame_shape.{0, 0} : TameShape.{0, 0})
#check (tame_logShape.{0, 0} : TameLogShape.{0, 0})
#check (tame_gapEnds.{0, 0} : TameGapEnds.{0, 0})
#print axioms tame_shape
#print axioms tame_logShape
#print axioms tame_gapEnds

/-! The count law: windows and flat pieces exhaust the density, and the four parts give the law. -/

#check (exhaust_goal : ExhaustGoal)
#check (assembly_goal : AssemblyGoal)
#print axioms exhaust_goal
#print axioms assembly_goal

/-! The count law and its version for tame densities. -/

#check (few_goal : FewGoal)
#check (flat_goal : FlatGoal)
#check (count_law : CountLaw)
#check @tame_count_law
#print axioms few_goal
#print axioms flat_goal
#print axioms count_law
#print axioms tame_count_law

/-! The greedy rule on a Poisson process of rate one: the law of a bin and the law of large
numbers. -/

#check @Greedy.gapLaw_size
#check @Greedy.map_renewal
#check @Greedy.greedy_points
#check @Greedy.greedy_window
#print axioms Greedy.hasSum_sparse
#print axioms Greedy.hasSum_mul_sparse
#print axioms Greedy.gapLaw_size
#print axioms Greedy.map_renewal
#print axioms Greedy.greedy_points
#print axioms Greedy.greedy_window

/-! The moment condition, and the count law for named densities. -/

#check @rate_integrable_of_moment
#check @rate_integrable_of_index
#print HasCountLaw
#check @named_countLaw
#print axioms rate_integrable_of_moment
#print axioms count_law_of_index
#print axioms gamma_inClass
#print axioms beta_inClass
#print axioms named_countLaw

/-! The sparse law from its parts. -/

#check (Sparse.sparse_step : Sparse.SparseStep)
#check (Sparse.ends_goal : Sparse.EndsGoal)
#print axioms Sparse.sparse_step
#print axioms Sparse.ends_goal
#check (Sparse.prob_goal : Sparse.ProbGoal)
#print axioms Sparse.prob_goal
#check (Sparse.det_goal : Sparse.DetGoal)
#check (sparse_law : SparseLaw)
#check @tame_sparse_law
#print axioms Sparse.det_goal
#print axioms sparse_law
#print axioms tame_sparse_law
#check @logLog_farMass_limit
#check @logLog_sparse
#print axioms logLog_sparse
#check (Profile.chain_goal : Profile.ChainGoal)
#print axioms Profile.chain_goal
#check (Profile.low_contents_law : Profile.LowContentsLaw)
#check @Profile.low_laws
#check @Profile.ex_index
#print axioms Profile.no_tie_goal
#print axioms Profile.stretch_goal
#print axioms Profile.block_goal
#print axioms Profile.tails_goal
#print axioms Profile.error_law_goal
#print axioms Profile.many_goal
#print axioms Profile.profile_goal
#print axioms Profile.laws_goal
#print axioms Profile.low_contents_law
#print axioms Profile.low_laws
#check @Profile.tame_low_law
#print axioms Profile.tame_low_law
#print axioms Profile.ex_index
#check (contents_law : ContentsLaw)
#check @tame_contents_law
#check (Profile.Tails.critical_law : Profile.Tails.CriticalLaw)
#check (Profile.Tails.profile_high : Profile.Tails.ProfileHigh)
#check (Profile.Tails.laws_high : Profile.Tails.LawsHigh)
#print axioms contents_law
#print axioms tame_contents_law
#print axioms Profile.Tails.cell_goal
#print axioms Profile.Tails.tail_goal
#print axioms Profile.Tails.critical_law
#print axioms Profile.Tails.profile_high
#print axioms Profile.Tails.laws_high
#check (Total.total_law : Total.TotalLaw)
#check @Total.tame_total_law
#check @Total.critical_order
#check @Total.low_count
#check @Total.ex_count
#check @Total.ex_critical
#print axioms Total.total_law
#print axioms Total.tame_total_law
#print axioms Total.critical_order
#print axioms Total.low_count
#print axioms Total.sparse_scaled
#print axioms Total.finite_scaled
#print axioms Total.ex_count
#print axioms Total.ex_critical
#check (normalLimit_of_rest : RestSmall → NormalLimit)
#check (Normal.window_normal : ∃ v : NNReal, 0 < v ∧ WindowNormal v)
#check (FlatPiece.flat_limit : FlatLimit)
#check (Gap.gapLaw_of_rest : RestSmall → Gap.GapRest → GapLaw)
#check @Gap.common_knots
#check @Gap.agree_window
#print axioms normalLimit_of_rest
#print axioms Normal.window_normal
#print axioms FlatPiece.flat_limit
#print axioms Gap.gapLaw_of_rest
#print axioms Gap.gap_of_small
#print axioms Gap.exists_core
#print axioms Gap.IsBest.mem_best
#print axioms Gap.common_knots
#print axioms Gap.agree
#print axioms Gap.cut_shared
#print axioms Gap.knot_inside
#print axioms Gap.shared_likely
#print axioms Gap.agree_window
#check (Rest.restSmall_of_parts : Rest.ArmSmall → Rest.WindowClose → Rest.FlatClose → RestSmall)
#check (Rest.normalLimit_of_arms : Rest.ArmSmall → Rest.WindowClose → Rest.FlatCompare → NormalLimit)
#print axioms Rest.restSmall_of_parts
#print axioms Rest.normalLimit_of_arms
#check (Rest.windowClose : Rest.WindowClose)
#check (Rest.restSmall_of_arms : Rest.ArmSmall → Rest.FlatCompare → RestSmall)
#check (Rest.normalLimit_of_arms_flat : Rest.ArmSmall → Rest.FlatCompare → NormalLimit)
#check (Long.noLongBin : Long.NoLongBin)
#check (Envelope.envelopeNear : Envelope.EnvelopeNear)
#check (Envelope.zoneEnvelope : Zone.ZoneEnvelope)
#check (Zone.zoneMap : Zone.ZoneMap)
#check (Zone.zoneCuts : Zone.ZoneCuts)
#check (Zone.zoneVariance : Zone.ZoneVariance)
#check (Zone.winParts : Zone.WinParts)
#check (Zone.armThin : Zone.ArmThin)
#check (Zone.zoneCompare Long.noLongBin Zone.zoneCuts Envelope.zoneEnvelope : Zone.ZoneCompare)
#check (Zone.armSmall_of_parts : Zone.ArmPlain → Zone.ArmThin → Zone.ArmCritical → Rest.ArmSmall)
#print axioms Rest.windowClose
#print axioms Rest.normalLimit_of_arms_flat
#print axioms Long.noLongBin
#print axioms Envelope.zoneEnvelope
#print axioms Zone.zoneCuts
#print axioms Zone.zoneVariance
#print axioms Zone.armThin
#print axioms Zone.zoneCompare
#print axioms Zone.armSmall_of_parts
#check (FlatPiece.flat_compare : Rest.FlatCompare)
#check (Rest.normalLimit_of_armSmall : Rest.ArmSmall → NormalLimit)
#print axioms FlatPiece.flat_compare
#print axioms Rest.normalLimit_of_armSmall
#check @Sure.sure_total
#check (Sure.sure_contents : Sure.SureContentsOn (Set.Ico 1 (3 / 2)))
#check @Sure.sure_ae
#check @Sure.tame_sure_ae
#print axioms Sure.sure_total
#print axioms Sure.sure_contents
#print axioms Sure.sure_ae
#print axioms Sure.tame_sure_ae
#check (Zone.armPlain : Zone.ArmPlain)
#check @Zone.armSmall_of_not_critical
#check (Zone.armSmall_of_parts Zone.armPlain Zone.armThin : Zone.ArmCritical → Rest.ArmSmall)
#check (Edge.armCritical_of_parts : _ → _ → _ → _ → _ → _ → Zone.ArmCritical)
#print axioms Zone.armPlain
#print axioms Zone.armSmall_of_not_critical
#print axioms Edge.armCritical_of_parts
#check @normalLimit_plain
#check @noCritical_iff
#check @normalLimit_of_moments
#check @named_normalLimit
#check @twoStep_limit
#check @beta_one_limit
#print axioms normalLimit_plain
#print axioms noCritical_iff
#print axioms normalLimit_of_moments
#print axioms named_normalLimit
#print axioms twoStep_limit
#print axioms beta_one_limit
#check @Long.noLongBin_mono
#print axioms Long.noLongBin_mono
#check (Edge.sparseKnot : Edge.SparseKnot)
#check (Edge.poissonEnvelope : Edge.PoissonEnvelope)
#check (Edge.efronCuts : Edge.EfronCuts)
#check (Edge.partsWin : Edge.PartsWin)
#check (Edge.optExists : Edge.OptExists)
#check (Edge.cutInsert : Edge.CutInsert)
#print axioms Edge.sparseKnot
#print axioms Edge.poissonEnvelope
#print axioms Edge.efronCuts
#print axioms Edge.cutInsert
#check @Agree.gapRest_plain
#check (Agree.gapRest_of_critical : Agree.GapCritical → Gap.GapRest)
#check (Agree.gapLaw_of_critical : Zone.ArmCritical → Agree.GapCritical → GapLaw)
#print axioms Agree.gapRest_plain
#print axioms Agree.gapLaw_of_critical
#check (Edge.armMove : Edge.ArmMove)
#check (Edge.slowEnd : Edge.SlowEnd)
#check (Edge.tipExists : Edge.TipExists)
#check (Edge.division : Edge.Division)
#check (Edge.rowCut : Edge.RowCut)
#print axioms Edge.armMove
#print axioms Edge.slowEnd
#print axioms Edge.tipExists
#print axioms Edge.division
#print axioms Edge.rowCut
#check (Edge.runBound : Edge.RunBound)
#check (Edge.lineBound : Edge.LineBound)
#check (Edge.smallCell : Edge.SmallCell)
#print axioms Edge.runBound
#print axioms Edge.lineBound
#print axioms Edge.smallCell
#check (Edge.Sparse.sparseCell Edge.lineBound : Edge.SparseCell)
#print axioms Edge.Sparse.sparseCell
#check (Edge.rowVar : Edge.RowVar)
#print axioms Edge.rowVar
#check (Edge.poleKnot : Edge.PoleKnot)
#print axioms Edge.poleKnot
#check (Edge.Out.outerEnd : Edge.OuterEnd)
#print axioms Edge.Out.outerEnd
#check (Edge.denseCell : Edge.DenseCell)
#check (Edge.rowGoal : Edge.RowGoal)
#check (Edge.normalLimit_of_error : Edge.EdgeError → NormalLimit)
#print axioms Edge.denseCell
#print axioms Edge.normalLimit_of_error
#check (Edge.edgeError : Edge.EdgeError)
#check (normalLimit : NormalLimit)
#check @normalLimit_classic
#check (Agree.gapLaw_of_critical Zone.armCritical : Agree.GapCritical → GapLaw)
#print axioms normalLimit
#print axioms normalLimit_classic
#check @normalLimit_tame
#check @named_normalLimit_all
#check @var_least
#print axioms normalLimit_tame
#print axioms named_normalLimit_all
#print axioms var_least
#print axioms masses
#print axioms same_height
#print axioms fejer_not_shape
#check @gapLaw_plain
#check @named_gap
#check @Agree.gapLaw_root
#check @Agree.smallGap_root
#check (Agree.gapLaw_of_analytic : Agree.GapAnalytic → GapLaw)
#print axioms gapLaw_plain
#print axioms named_gap
#print axioms Agree.gapLaw_root
#print axioms Agree.gapLaw_of_analytic
#check @Sure.sure_count_law
#check @Sure.sure_total_all
#check @Sure.sure_contents_all
#check @Sure.tame_all_ae
#check @Sure.finite_ae
#print axioms Sure.sure_count_law
#print axioms Sure.sure_total_all
#print axioms Sure.sure_contents_all
#print axioms Sure.tame_all_ae
#print axioms Sure.finite_ae
#check (Last.gapLaw : GapLaw)
#check @gapLaw_tame
#check @logSq_smallGap
#check @logPole_smallGap
#print axioms Last.gapLaw
#print axioms gapLaw_tame
#print axioms logSq_smallGap
#print axioms logPole_smallGap
#check @gapLaw_all
#check @GapAudit.gap_mean
#check @GapAudit.mix_gap
#print axioms gapLaw_all
#print axioms GapAudit.gap_mean
#print axioms GapAudit.mix_gap
#check (Sure.sure_contents_law : Sure.SureContentsLaw)
#check @Sure.sure_total_law
#check @Sure.critical_ae
#check @Sure.total_ae
#check @Sure.contents_ae
#check @Sure.tame_total_ae
#check @Sure.tame_contents_ae
#print axioms Sure.sure_total_law
#print axioms Sure.sure_contents_law
#print axioms Sure.critical_ae
#print axioms Sure.total_ae
#print axioms Sure.contents_ae
#print axioms Sure.tame_total_ae
#print axioms Sure.tame_contents_ae
