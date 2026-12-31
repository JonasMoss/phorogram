import Greedy.BlockFit
import RandomCuts.Starting

/-!
# The loss of the fitted histogram

`fitted_uniform` is uniform in the number of cells and in the starts. `local_lines_best` states the limits,
with all three numbers growing slowly.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount GreedyStuck
open OracleCount.GeneralPilot (sampleLaw oracleLoss sqDist nodal)
open OracleCount.SharpRisk (sharpC)
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

variable {f : ℝ → ℝ}

/-- All near best fits to the pilot on J cells, on pools that contain all greedy cuts from the starts js in the sJ blocks and
the ends of the blocks, have loss between that of the best histogram and U. -/
def FitBounded (f : ℝ → ℝ) (n J s : ℕ) (js : List ℕ) (U : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ᵐ X ∂sampleLaw f n, ∀ pick, LineGreedy (s*J) js (baseOf (pilot J X) (s*J)) (slopeOf (pilot J X) (s*J)) (List.ofFn X) pick →
    ∀ S, blockPool (s*J) js pick ⊆ S → ∀ cs, NearBest (pilot J X) n S cs →
      oracleLoss f X ≤ loss f (left _) cs (right _) ∧ loss f (left _) cs (right _) ≤ U X

theorem fitted_uniform (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, ∃ K₀ : ℕ, 0 < A₀ ∧ ∀ A₁ : ℝ, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → 0 < s → ∀ᶠ n : ℕ in atTop, ∀ (J : ℕ) (js : List ℕ),
      0 < J → 1 ∈ js → (∀ j ∈ js, 0 < j ∧ A₀*j ≤ (n:ℝ)^(1/3:ℝ)/(s*J:ℕ)) → K₀ ≤ GreedyFew.oddCount js →
      (n:ℝ)^(1/3:ℝ)/(s*J:ℕ) ≤ A₁ → ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw f n) ∧
        (n:ℝ)^(2/3:ℝ) * ∫ X, U X - oracleLoss f X ∂sampleLaw f n ≤ ε ∧ FitBounded f n J s js U := by
  have hfc : ContinuousOn f (Icc 0 1) := by simpa using h.ac.continuousOn
  set S := |sharpC*∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ)| + 1 with hS
  have hS0 : 0 < S := by positivity
  obtain ⟨A₀, K₀, hA₀, H⟩ := local_lines_uniform h (ε := ε/4) (by positivity)
  refine ⟨A₀, K₀, hA₀, fun A₁' => ?_⟩
  obtain ⟨η, hη, H⟩ := H A₁'
  set A₁ := max A₁' 1
  have hA₁ : 0 < A₁ := lt_max_of_lt_right one_pos
  set δ := min 1 (ε/(12*(S+ε))) with hδ'
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : 3*δ*(S+ε) ≤ ε/4 := by
    have h1 : δ ≤ ε/(12*(S+ε)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  set κ := 3*(1+1/δ) with hκ
  have hκ0 : 0 < κ := by positivity
  set η' := min η (ε/4/κ) with hη'
  have hη0 : 0 < η' := by positivity
  obtain ⟨s₀, hs₀⟩ := exists_nat_ge (8/(A₀*η'))
  refine ⟨s₀, fun s hss hs => ?_⟩
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hsbig : 8/(A₀*η') ≤ s := hs₀.trans (by exact_mod_cast hss)
  obtain ⟨J₁, hJ₁⟩ := ((GeneralPilot.nodal_error h.ac h.sq).eventually_le_const
    (by positivity : 0 < η'/2/(s*A₁)^2)).exists_forall_of_atTop
  have hTT := SharpRisk.cbrt_tendsto
  have h6 : Tendsto (fun n : ℕ => 6/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hTT
  filter_upwards [H, hTT.eventually_gt_atTop (s*A₁*J₁), eventually_gt_atTop 0, h6.eventually_le_const (by positivity : 0 < ε/4),
    (SharpRisk.oracle_tendsto h).eventually_le_const (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))] with
    n H hTJ hn h6 hor J js hJ h1 hjs hK hWA
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have e23 : (n:ℝ)^(2/3:ℝ) = n/(n:ℝ)^(1/3:ℝ) := by
    have := SharpRisk.scaled_eq hn 1; simpa using this
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  have hT3 : T^3 = n := cube_root
  have e23' : (n:ℝ)^(2/3:ℝ) = T^2 := by rw [e23, ← hT3]; field_simp
  rw [e23'] at H hor ⊢
  have hM : 0 < s*J := Nat.mul_pos hs hJ
  have hsJ : ((s*J:ℕ):ℝ) = s*J := by push_cast; rfl
  -- the error of the pilot
  obtain ⟨p1, p2⟩ := pilot_err h hn hJ
  have hWA' : T ≤ s*A₁*J := by
    have := hWA.trans (le_max_left _ 1)
    rw [hsJ, div_le_iff₀ (by positivity)] at this; linarith
  have hW0 : A₀*(s*J) ≤ T := by
    have := (hjs 1 h1).2
    rw [hsJ, Nat.cast_one, mul_one, le_div_iff₀ (by positivity)] at this; exact this
  have hJJ : J₁ < J := by
    have := hTJ.trans_le hWA'
    exact_mod_cast lt_of_mul_lt_mul_left this (by positivity)
  have herr : T^2*∫ X, sqDist (pilot J X) f ∂sampleLaw f n ≤ η' := by
    have k1 : T^2*sqDist (nodal J f) f ≤ η'/2 := by
      calc _ ≤ (s*A₁*J)^2*sqDist (nodal J f) f :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0.le hWA' 2) (GeneralPilot.sqDist_nonneg _ _)
        _ = (s*A₁)^2*((J:ℝ)^2*sqDist (nodal J f) f) := by ring
        _ ≤ (s*A₁)^2*(η'/2/(s*A₁)^2) := mul_le_mul_of_nonneg_left (hJ₁ J hJJ.le) (by positivity)
        _ = _ := by field_simp
    have k2 : T^2*(4*J/n) ≤ η'/2 := by
      rw [show T^2*(4*J/n) = 4*J/T by rw [← hT3]; field_simp, div_le_iff₀ hT0]
      rw [div_le_iff₀ (by positivity)] at hsbig
      have k3 := mul_le_mul_of_nonneg_right hsbig hJ'.le
      have k4 := mul_le_mul_of_nonneg_left hW0 hη0.le
      linarith
    have := mul_le_mul_of_nonneg_left p2 (sq_nonneg T)
    linarith
  have hle := fun X : Fin n → ℝ => pilot_lineErr hfc hs hJ X
  obtain ⟨V, v1, v2, v3⟩ := H (s*J) js hM h1 hjs hK hWA (fun i X => baseOf (pilot J X) (s*J) i)
    (fun i X => slopeOf (pilot J X) (s*J) i) (fun i => base_meas J _ i) (fun i => slope_meas J _ i)
    (by simp_rw [hle]; exact p1) (by simp_rw [hle]; exact herr.trans (min_le_left _ _))
  have hoi : Integrable (oracleLoss f) (sampleLaw f n) := by
    have := SharpRisk.ext_integrable h n hn
    rwa [h.law_ext, funext (OracleCount.GeneralPilot.oracleLoss_ext (n := n) f)] at this
  have hprob := h.prob
  have i1 : Integrable (fun X => (1+3*δ)*V X + 6/n) (sampleLaw f n) := (v1.const_mul _).add (integrable_const _)
  have i2 : Integrable (fun X => κ*sqDist (pilot J X) f) (sampleLaw f n) := p1.const_mul _
  refine ⟨fun X => (1+3*δ)*V X + 6/n + κ*sqDist (pilot J X) f, i1.add i2, ?_, ?_⟩
  · have i3 : Integrable (fun X => (1+3*δ)*V X + 6/n + κ*sqDist (pilot J X) f) (sampleLaw f n) := i1.add i2
    rw [integral_sub v1 hoi, mul_sub] at v2
    rw [integral_sub i3 hoi, integral_add i1 i2, integral_add (v1.const_mul _) (integrable_const _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    set EV := ∫ X, V X ∂sampleLaw f n
    set EO := ∫ X, oracleLoss f X ∂sampleLaw f n
    set EE := ∫ X, sqDist (pilot J X) f ∂sampleLaw f n
    have k1 : 3*δ*(T^2*EV) ≤ ε/4 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hδ2
      rw [hS]; linarith
    have k2 : κ*(T^2*EE) ≤ ε/4 := by
      refine (mul_le_mul_of_nonneg_left (herr.trans (min_le_right _ _)) hκ0.le).trans_eq ?_
      field_simp
    have k3 : T^2*(6/n) = 6/T := by rw [← hT3]; field_simp
    have e : T^2*((1+3*δ)*EV+6/n+κ*EE-EO) = (T^2*EV-T^2*EO) + 3*δ*(T^2*EV) + T^2*(6/n) + κ*(T^2*EE) := by ring
    rw [e, k3]; linarith
  · filter_upwards [v3, oracle_le h hn] with X hX hXo pick hp S hpS cs hcs
    exact ⟨hXo cs hcs.1, near_loss hn (pilot_cont J X).continuousOn hfc hcs hδ hδ1 (hX pick hp S hpS).2⟩

theorem oddCount_first (K : ℕ) : GreedyFew.oddCount (GreedyOdds.first K) = K := by
  have h := GreedyOdds.count K
  unfold GreedyFew.oddCount
  have e : ((GreedyOdds.first K).map GreedyStarts.oddPart).toFinset =
      ((GreedyOdds.first K).map GreedyStarts.oddPart).eraseDups.toFinset := by
    ext x; rw [List.mem_toFinset, List.mem_toFinset, List.mem_eraseDups]
  rw [e, List.toFinset_card_of_nodup List.nodup_eraseDups, h]

/-- **Greedy splitting against local lines reaches the best constant, for every density in H¹[0,1].** There are numbers J of
cells, s of blocks in each cell and K of starts, depending on n and f, such that K tends to infinity and the blocks are wide
compared with n^(-1/3). Fit a linear spline with J cells to the sample. Split greedily against it from 1, 3, ..., 2K-1 equal
parts of each block, and take a best fit to the spline, up to 1/n, on a pool with all these cuts. Its loss is
between that of the best histogram and some U whose mean exceeds the least mean loss by o(n^(-2/3)). -/
theorem local_lines_best (h : H1Density f) : ∃ J s K : ℕ → ℕ, Tendsto K atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/(s n*J n)) atTop atTop ∧ (∀ᶠ n in atTop, 0 < s n ∧ 0 < J n) ∧
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n in atTop, FitBounded f n (J n) (s n) (GreedyOdds.first (K n)) (U n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, U n X - oracleLoss f X ∂sampleLaw f n) atTop (𝓝 0) := by
  classical
  let Good : ℕ → ∀ n : ℕ, ℕ × ℕ × ℕ × ((Fin n → ℝ) → ℝ) → Prop := fun i n p =>
    i ≤ p.2.2.1 ∧ (i:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/(p.2.1*p.1) ∧ (0 < p.2.1 ∧ 0 < p.1) ∧ Integrable p.2.2.2 (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, p.2.2.2 X - oracleLoss f X ∂sampleLaw f n ≤ 1/((i:ℝ)+1) ∧
      FitBounded f n p.1 p.2.1 (GreedyOdds.first p.2.2.1) p.2.2.2
  have key : ∀ i, ∀ᶠ n : ℕ in atTop, ∃ p, Good i n p := by
    intro i
    obtain ⟨A₀, K₀, hA₀, H⟩ := fitted_uniform h (ε := 1/((i:ℝ)+1)) (by positivity)
    set K := max K₀ (i+1) with hK
    set B := max (A₀*(2*K)) (max (i:ℝ) 1) with hB
    have hB0 : 0 < B := lt_max_of_lt_right (lt_max_of_lt_right one_pos)
    obtain ⟨s₀, H⟩ := H (2*B)
    set s := max s₀ 1 with hs
    have hs0 : 0 < s := lt_max_of_lt_right one_pos
    have hs' : (0:ℝ) < s := by exact_mod_cast hs0
    filter_upwards [H s (le_max_left _ _) hs0, SharpRisk.cbrt_tendsto.eventually_ge_atTop (s*B), eventually_gt_atTop 0] with
      n H hT hn
    set T := (n:ℝ)^(1/3:ℝ)
    set J := ⌊T/(s*B)⌋₊ with hJ
    have h1 : 1 ≤ T/(s*B) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hJ0 : 0 < J := Nat.floor_pos.mpr h1
    have hJ' : (0:ℝ) < J := by exact_mod_cast hJ0
    have j1 : (J:ℝ) ≤ T/(s*B) := Nat.floor_le (by linarith)
    have j2 : T/(s*B) ≤ 2*J := by
      have h2 := Nat.lt_floor_add_one (T/(s*B))
      have h3 : (1:ℝ) ≤ J := by exact_mod_cast hJ0
      rw [← hJ] at h2; linarith
    have w1 : B ≤ T/(s*J) := by
      rw [le_div_iff₀ (by positivity)] at j1 ⊢; linarith
    have w2 : T/(s*J) ≤ 2*B := by
      rw [div_le_iff₀ (by positivity)] at j2 ⊢; linarith
    have hsJ : ((s*J:ℕ):ℝ) = s*J := by push_cast; rfl
    obtain ⟨U, u1, u2, u3⟩ := H J (GreedyOdds.first K) hJ0
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩) (fun j hj => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
        have hk' := List.mem_range.mp hk
        refine ⟨by omega, ?_⟩
        rw [hsJ]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hA₀.le) ((le_max_left _ _).trans w1)
        exact_mod_cast (by omega : 2*k+1 ≤ 2*K)) (by rw [oddCount_first]; exact le_max_left _ _) (by rw [hsJ]; exact w2)
    exact ⟨(J, s, K, U), by change i ≤ K; omega, ((le_max_left _ _).trans (le_max_right _ _)).trans w1, ⟨hs0, hJ0⟩, u1, u2, u3⟩
  obtain ⟨i, hi, hG⟩ := OracleCount.RandomCuts.slow key
  let c : ∀ n, ℕ × ℕ × ℕ × ((Fin n → ℝ) → ℝ) := fun n =>
    if hn : ∃ p, Good (i n) n p then hn.choose else (0, 0, 0, 0)
  have hc : ∀ᶠ n in atTop, Good (i n) n (c n) := by
    filter_upwards [hG] with n hn
    have : c n = hn.choose := dite_eq_left hn
    rw [this]; exact hn.choose_spec
  have hdiff : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (c n).2.2.2 X - oracleLoss f X ∂sampleLaw f n) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => 1/((i n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ (hc.mono fun n hn => hn.2.2.2.2.1)
    filter_upwards [hc, eventually_gt_atTop 0] with n hn hn0
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hn.2.2.2.2.2] with X hX
    -- a greedy rule exists for each line
    choose pick hpick using fun a β : ℝ => exists_greedy (lineAt_cont a β) (List.ofFn X)
    obtain ⟨cs, hcs⟩ := exists_near (pilot (c n).1 X) hn0 (blockPool ((c n).2.1*(c n).1) (GreedyOdds.first (c n).2.2.1)
      fun i _ => pick (baseOf (pilot (c n).1 X) ((c n).2.1*(c n).1) i) (slopeOf (pilot (c n).1 X) ((c n).2.1*(c n).1) i))
    have := hX _ (fun i _ j _ => hpick _ _) _ subset_rfl cs hcs
    exact sub_nonneg.mpr (this.1.trans this.2)
  refine ⟨fun n => (c n).1, fun n => (c n).2.1, fun n => (c n).2.2.1, tendsto_atTop_mono' _ (hc.mono fun n hn => hn.1) hi,
    tendsto_atTop_mono' _ (hc.mono fun n hn => hn.2.1) (tendsto_natCast_atTop_atTop.comp hi), hc.mono fun n hn => hn.2.2.1,
    fun n => (c n).2.2.2, hc.mono fun n hn => hn.2.2.2.1, hc.mono fun n hn => hn.2.2.2.2.2, ?_, hdiff⟩
  have := hdiff.add (SharpRisk.oracle_tendsto h)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hc, eventually_gt_atTop 0] with n hn hn0
  have hoi : Integrable (oracleLoss f) (sampleLaw f n) := by
    have := SharpRisk.ext_integrable h n hn0
    rwa [h.law_ext, funext (OracleCount.GeneralPilot.oracleLoss_ext (n := n) f)] at this
  rw [integral_sub hn.2.2.2.1 hoi]; ring

end GreedyBlock
