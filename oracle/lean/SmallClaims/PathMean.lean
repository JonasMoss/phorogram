import PseudoRegular.PathCompare
import PseudoRegular.ThinNormalize
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # The least cost with a price per bin is close to its mean on long intervals

On [0,L] a partition pays h³/12 + (ΔW)²/h + s for each bin of length h. The least cost divided by L
tends to P(s) = `priceP s` in mean (L¹). The proof cuts [0,L] into equal blocks: the cost is at most
the sum of the independent costs of the blocks, and its mean is at least P(s) L. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal
noncomputable section
namespace OracleCount.SmallClaims
open AlmostSure SharpRisk PseudoRegular SharpCount.Mesh

variable {s A T τ : ℝ} {w : ℝ → ℝ}
local notation "Curve" => C(unitInterval, ℝ)

/-- Two partitions side by side. -/
theorem best_join (hs : 0 ≤ s) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    pathBest false s w (A+T) ≤ pathBest false s w A + pathBest false s (fun t => w (A+t)) T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, hB, h1⟩ := pathBest_approx false s w hA (half_pos hε)
  obtain ⟨D, hD, h2⟩ := pathBest_approx false s (fun t => w (A+t)) hT (half_pos hε)
  have hm : StrictMonoOn (fun x : ℝ => A+x) univ := fun x _ y _ h => by simpa using h
  have h3 := hD.move hT hm (mem_univ _) (mem_univ _) fun _ _ => mem_univ _
  simp only [add_zero] at h3
  have h4 := hB.union h3 hA (by linarith)
  refine (pathBest_le false hs w h4).trans ?_
  have e : pathPay false s w (B ∪ move (fun x : ℝ => A+x) D) =
      pathPay false s w B + pathPay false s (fun t => w (A+t)) D := by
    simp only [pathPay, thinCount, Bool.false_eq_true, ite_false]
    rw [Finset.sum_union (hB.disjoint h3), Finset.card_union_of_disjoint (hB.disjoint h3), move,
      Finset.sum_image (move_inj (hm.mono (subset_univ _))),
      Finset.card_image_of_injOn (move_inj (hm.mono (subset_univ _)))]
    simp only [pathCost, add_sub_add_left_eq_sub]
    push_cast; ring
  rw [e]; linarith

theorem best_blocks (hs : 0 ≤ s) (hτ : 0 ≤ τ) (K : ℕ) :
    pathBest false s w (K*τ) ≤ ∑ i ∈ Finset.range K, pathBest false s (fun t => w (i*τ+t)) τ := by
  induction K with
  | zero => simp [pathBest_nonpos_horizon]
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact (best_join hs (by positivity) hτ).trans (by gcongr)

/-- The cost of a block as a function of its normalised window. -/
def blockCost (s τ : ℝ) (x : Curve) : ℝ := pathUnit false s τ (IccExtend zero_le_one x)

theorem blockCost_measurable (hs : 0 ≤ s) (hτ : 0 ≤ τ) : Measurable (blockCost s τ) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (x : Curve) =>
    binGrid s τ (n+1).factorial (IccExtend zero_le_one x)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun x => binGrid_tendsto hs hτ ((map_continuous x).Icc_extend' (h := zero_le_one)))
  refine SharpRisk.opt_measurable (fun i j => ?_) _
  have (t : ℝ) : Measurable fun x : Curve => IccExtend (zero_le_one (α := ℝ)) x t :=
    (ContinuousEvalConst.continuous_eval_const (F := Curve)
      (projIcc (0:ℝ) 1 zero_le_one t)).measurable
  unfold pathCost
  fun_prop

theorem blockCost_eq (hτ : 0 < τ) {x : Curve} {v : ℝ → ℝ} {c : ℝ}
    (h : ∀ u : unitInterval, x u = (√τ)⁻¹ * (v (τ*u.val) - c)) :
    blockCost s τ x = pathBest false s v τ := by
  rw [pathBest_unit false s hτ, blockCost, pathUnit, pathUnit]
  refine iInf_congr fun B => ?_
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hp := B.2.proper e he
  have h1 : e.1 ∈ Icc (0:ℝ) 1 := ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
  have h2 : e.2 ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
  rw [pathCost, pathCost, IccExtend_of_mem _ _ h1, IccExtend_of_mem _ _ h2, h, h]
  simp only [pathRescale]
  congr 3
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The sum of the block costs, centred and divided by the length, is small in mean square. -/
theorem blocks_close (h : IsBrownianReal W P) (hs : 0 ≤ s) (hτ : 1 ≤ τ) {K : ℕ} (hK : 0 < K) :
    ∃ Z : Ω → ℝ, MemLp Z 2 P ∧ ∫ ω, Z ω^2 ∂P ≤ 2*(fourth + (2/3+s)^2)/K ∧ ∀ᵐ ω ∂P,
      pathRate W false s (K*τ) ω ≤ Z ω + ∫ ω, pathRate W false s τ ω ∂P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hτ0 : 0 < τ := by linarith
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hE := blockCost_measurable hs hτ0.le
  let X := fun i : ℕ => normWindow h (i*τ) τ
  let Y := fun i : ℕ => blockCost s τ ∘ X i
  let m := ∫ ω, pathBest false s (fun t => W t.toNNReal ω) τ ∂P
  have hae : ∀ᵐ ω ∂P, ∀ i, Y i ω = pathBest false s (fun t => W (i*τ+t).toNNReal ω) τ := by
    filter_upwards [normWindow_eval_ae h τ] with ω hω i
    exact blockCost_eq hτ0 (c := W (i*τ).toNNReal ω) (v := fun t => W (i*τ+t).toNNReal ω) (hω i)
  have h0 : Y 0 =ᵐ[P] fun ω => pathBest false s (fun t => W t.toNNReal ω) τ := by
    filter_upwards [hae] with ω hω
    simpa using hω 0
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ((normWindow_law h (by positivity) hτ0).identDistrib
      (normWindow_law h (by positivity) hτ0)).comp hE
  have hL0 : MemLp (Y 0) 2 P := (pathBest_memLp h false hs hτ).ae_eq h0.symm
  have hL (i : ℕ) : MemLp (Y i) 2 P := (hid i).symm.memLp_snd hL0
  have hI : iIndepFun Y P := by
    have hd (i j : ℕ) (hij : i ≠ j) : i*τ + τ ≤ j*τ ∨ j*τ + τ ≤ i*τ := by
      rcases lt_or_gt_of_ne hij with h|h
      · left; nlinarith [show (i:ℝ)+1 ≤ j by exact_mod_cast h]
      · right; nlinarith [show (j:ℝ)+1 ≤ i by exact_mod_cast h]
    have hsm : Measurable fun x : Curve => (√τ)⁻¹ • x := by fun_prop
    exact (windowMk_indep h (fun _ => hτ0.le) hd).comp (fun _ x => blockCost s τ ((√τ)⁻¹ • x))
      (fun _ => hE.comp hsm)
  let T : Ω → ℝ := ∑ i ∈ Finset.range K, Y i
  have hT : MemLp T 2 P := memLp_finsetSum' _ fun i _ => hL i
  have mY (i : ℕ) : ∫ ω, Y i ω ∂P = m := (hid i).integral_eq.trans (integral_congr_ae h0)
  have mT : ∫ ω, T ω ∂P = K*m := by
    simp only [T, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    simp [mY]
  have vT : Var[T; P] ≤ K*(2*(fourth + (2/3+s)^2)*τ^2) := by
    rw [IndepFun.variance_sum (fun i _ => hL i) fun i _ j _ hij => hI.indepFun hij]
    refine (Finset.sum_le_card_nsmul _ _ (2*(fourth + (2/3+s)^2)*τ^2) fun i _ => ?_).trans_eq
      (by simp)
    rw [(hid i).variance_eq]
    refine (variance_le_expectation_sq hL0.aestronglyMeasurable).trans ?_
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (pathBest_sq_moment h false hs hτ)
    filter_upwards [h0] with ω hω
    simp only [Pi.pow_apply, hω]
  refine ⟨fun ω => (T ω - K*m)/(K*τ), ?_, ?_, ?_⟩
  · simpa only [div_eq_mul_inv, Pi.sub_apply] using (hT.sub (memLp_const (K*m))).mul_const (K*τ)⁻¹
  · simp only [div_pow, integral_div]
    rw [← mT, ← variance_eq_integral hT.aestronglyMeasurable.aemeasurable,
      div_le_div_iff₀ (by positivity) hK0]
    refine (mul_le_mul_of_nonneg_right vT hK0.le).trans_eq ?_
    ring
  · filter_upwards [hae] with ω hω
    have h1 := best_blocks (w := fun t => W t.toNNReal ω) hs hτ0.le K
    simp only [← hω] at h1
    simp only [pathRate, integral_div, T, Finset.sum_apply]
    change _ ≤ _ + m/τ
    have e : (∑ i ∈ Finset.range K, Y i ω - K*m)/(K*τ) + m/τ =
        (∑ i ∈ Finset.range K, Y i ω)/(K*τ) := by field_simp; ring
    rw [e]
    gcongr

/-- **The least cost per unit of length tends to P(s) in mean.** -/
theorem rate_close (h : IsBrownianReal W P) (hs : 0 ≤ s) :
    Tendsto (fun L => ∫ ω, |pathRate W false s L ω - Budget.priceP s| ∂P) atTop (𝓝 0) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun L =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _), fun ε hε => ?_⟩
  have hp := pathRate_tendsto h false hs
  simp only [pathPrice, Bool.false_eq_true, ite_false] at hp
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hp.eventually_lt_const
    (show Budget.priceP s < Budget.priceP s + ε/8 by linarith)).and (eventually_ge_atTop 1))
  have hT1 : 1 ≤ T := (hT T le_rfl).2
  have hT0 : 0 < T := by linarith
  set C := 2*(fourth + (2/3+s)^2)
  have hk : Tendsto (fun L : ℝ => C/(⌊L/T⌋₊:ℝ)/(ε/16)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT0)))
    simpa using this.div_const (ε/16)
  filter_upwards [hk.eventually_lt_const (show 0 < ε/16 by positivity), eventually_ge_atTop T]
    with L hL hLT
  have hL0 : 0 < L := by linarith
  have hK : 0 < ⌊L/T⌋₊ := Nat.floor_pos.2 ((one_le_div hT0).2 hLT)
  set K := ⌊L/T⌋₊
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hτ : T ≤ L/K := by
    rw [le_div_iff₀ hK0, mul_comm, ← le_div_iff₀ hT0]
    exact Nat.floor_le (by positivity)
  have e : K*(L/K) = L := by field_simp
  obtain ⟨Z, z1, z2, z3⟩ := blocks_close h hs (hT1.trans hτ) hK
  rw [e] at z3
  have h1 := (hT _ hτ).1
  have hR := pathRate_integrable h false hs L
  have hm : Budget.priceP s ≤ ∫ ω, pathRate W false s L ω ∂P := by
    simp only [pathRate, integral_div]
    rw [le_div_iff₀ hL0]
    simpa using pathBest_integral_ge h false hs hL0
  have hZ := z1.integrable_sq
  have i1 : Integrable (fun ω => 2*(ε/16 + Z ω^2/(ε/16) + ε/8)) P :=
    (((integrable_const _).add (hZ.div_const _)).add (integrable_const _)).const_mul _
  have i2 : Integrable (fun ω => pathRate W false s L ω - Budget.priceP s) P :=
    hR.sub (integrable_const _)
  have h2 : ∫ ω, |pathRate W false s L ω - Budget.priceP s| ∂P ≤
      ∫ ω, (2*(ε/16 + Z ω^2/(ε/16) + ε/8) - (pathRate W false s L ω - Budget.priceP s)) ∂P := by
    refine integral_mono_ae i2.abs (i1.sub i2) ?_
    filter_upwards [z3] with ω hω
    have a1 : |Z ω| ≤ ε/16 + Z ω^2/(ε/16) := by
      rcases le_or_gt |Z ω| (ε/16) with g | g
      · have : 0 ≤ Z ω^2/(ε/16) := by positivity
        linarith
      · have : |Z ω| ≤ Z ω^2/(ε/16) := by
          rw [le_div_iff₀ (by positivity), ← sq_abs]; nlinarith [abs_nonneg (Z ω)]
        linarith
    have a2 := le_abs_self (Z ω)
    have a3 := abs_nonneg (Z ω)
    rcases abs_cases (pathRate W false s L ω - Budget.priceP s) with ⟨g, _⟩ | ⟨g, _⟩ <;>
      rw [g] <;> linarith
  refine h2.trans_lt ?_
  rw [integral_sub i1 i2, integral_const_mul, integral_sub hR (integrable_const _)]
  have h3 : ∫ ω, (ε/16 + Z ω^2/(ε/16) + ε/8) ∂P = ε/16 + (∫ ω, Z ω^2 ∂P)/(ε/16) + ε/8 := by
    have j : Integrable (fun ω => ε/16 + Z ω^2/(ε/16)) P :=
      (integrable_const _).add (hZ.div_const _)
    rw [integral_add j (integrable_const _),
      integral_add (integrable_const _) (hZ.div_const _)]
    simp [integral_div]
  have h4 : (∫ ω, Z ω^2 ∂P)/(ε/16) ≤ C/K/(ε/16) := by gcongr
  rw [h3]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end OracleCount.SmallClaims
