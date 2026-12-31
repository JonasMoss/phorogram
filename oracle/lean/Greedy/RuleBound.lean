import Greedy.RuleLine
import Greedy.BlockFitted

/-!
# The bound for a rule that chooses its blocks

`IsGreedyFit` describes the histogram. For each number m of blocks, greedy trees are grown against the least squares lines
of the estimate g on the blocks. The histogram minimizes the squared distance to g plus m/n over all m ≤ n and all partitions
with cuts in the pool of m. `fit_bound`: its loss is close to the least loss, for every density for which g is accurate.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount GreedyStuck GreedyBlock
open OracleCount.GeneralPilot (sampleLaw oracleLoss sqDist nodal PilotRisk)
open OracleCount.SharpRisk (sharpC)
open scoped Interval Topology
noncomputable section
namespace GreedyRule

/-- The number of starts in each of M blocks: the root of the width of a block in units of n^(-1/3), rounded up. -/
def startNo (n M : ℕ) : ℕ := ⌈√((n:ℝ)^(1/3:ℝ)/M)⌉₊

/-- The starts 1, 3, 5, ... in each of M blocks. -/
def starts (n M : ℕ) : List ℕ := GreedyOdds.first (startNo n M)

/-- H is a histogram of the sample X on a pool of greedy cuts from M equal blocks. On each of m blocks greedy splitting works against
the least squares line of g. Over all m ≤ n and all histograms on their pools, the squared distance to g plus m/n is least at H and M, up to 1/n.
The density does not occur. -/
def IsGreedyFit {n : ℕ} (g : ℝ → ℝ) (X : Fin n → ℝ) (M : ℕ) (H : ℝ → ℝ) : Prop :=
  ∃ pick : ℕ → ℕ → ℕ → Rule (List.ofFn X),
    (∀ m, LineGreedy m (starts n m) (fitBase g m) (fitSlope g m) (List.ofFn X) (pick m)) ∧ (0 < M ∧ M ≤ n) ∧
    ∃ cs, Cuts (left (List.ofFn X)) cs (right _) ∧ (∀ c ∈ cs, c ∈ blockPool M (starts n M) (pick M)) ∧
      H = hist (left _) cs (right _) ∧
      ∀ m, 0 < m → m ≤ n → ∀ ds, Cuts (left (List.ofFn X)) ds (right _) → (∀ c ∈ ds, c ∈ blockPool m (starts n m) (pick m)) →
        loss g (left _) cs (right _) + (M:ℝ)/n ≤ loss g (left _) ds (right _) + (m:ℝ)/n + 1/n

/-- The loss of the choice against a bound u for the pool of m blocks. -/
theorem choice_loss {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} (hn : 0 < n) (hg : Continuous g) (hf : ContinuousOn f (Icc 0 1)) {S : Set (Cut (List.ofFn X))}
    {cs : List (Cut (List.ofFn X))} {M m : ℕ} (hm : 0 < m) {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : poolLoss f S ≤ u)
    (h : ∀ ds, Cuts (left (List.ofFn X)) ds (right _) → (∀ c ∈ ds, c ∈ S) →
      loss g (left _) cs (right _) + (M:ℝ)/n ≤ loss g (left _) ds (right _) + (m:ℝ)/n + 1/n) :
    loss f (left _) cs (right _) + (M:ℝ)/n ≤ (1+3*δ)*u + 8*(m:ℝ)/n + 3*(1+1/δ)*sqDist g f := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 ≤ u := (poolLoss_nonneg f S).trans hu
  obtain ⟨ds, d1, d2, d3⟩ := exists_near f hn S
  have hsym : sqDist f g = sqDist g f := by
    unfold sqDist; exact intervalIntegral.integral_congr fun x _ => sub_sq_comm _ _
  have h1 := loss_change cs hg.continuousOn hf hδ
  have h2 := loss_change ds hf hg.continuousOn hδ
  rw [hsym] at h2
  have h3 := h ds d1 d2
  have h0 := GeneralPilot.sqDist_nonneg g f
  have hk0 : 0 ≤ (1+1/δ)*sqDist g f := by positivity
  set k := (1+1/δ)*sqDist g f with hk
  set i : ℝ := 1/n with hi
  have hi0 : 0 < i := by positivity
  have e1 : (m:ℝ)/n = m*i := by rw [hi]; ring
  have e2 : 8*(m:ℝ)/n = 8*(m*i) := by rw [hi]; ring
  have hm1 : i ≤ m*i := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact le_mul_of_one_le_left hi0.le this
  have hP : 0 ≤ (M:ℝ)/n := by positivity
  rw [e1] at h3
  rw [e2, show 3*(1+1/δ)*sqDist g f = 3*k by rw [hk]; ring]
  set p := (M:ℝ)/n
  set j := (m:ℝ)*i
  have h4 : loss g (left _) cs (right _) + p ≤ (1+δ)*(u+i) + k + j + i := by
    have := mul_le_mul_of_nonneg_left (d3.trans (add_le_add_left hu _)) (by linarith : 0 ≤ 1+δ)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1+δ)
  have h6 : p ≤ (1+δ)*p := le_mul_of_one_le_left hP (by linarith)
  have h7 : (1+δ)*((1+δ)*(u+i)+k+j+i) ≤ (1+3*δ)*u + 4*i + 2*k + 2*j + 2*i := by
    have a1 : δ*δ ≤ δ*1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
    have a2 := mul_le_mul_of_nonneg_right a1 hu0
    have a3 := mul_le_mul_of_nonneg_right a1 hi0.le
    have a4 := mul_le_mul_of_nonneg_right hδ1 hi0.le
    have a5 := mul_le_mul_of_nonneg_right hδ1 hk0
    have a6 := mul_le_mul_of_nonneg_right hδ1 (hi0.le.trans hm1)
    nlinarith
  linarith

/-- The width of the blocks and the number of starts for a large y: M blocks are about y² wide. -/
theorem block_choice {T y A₀ : ℝ} {K₀ : ℕ} (hy : 1 ≤ y) (hK : K₀ ≤ y) (hA : 6*A₀ ≤ y) (hA0 : 0 < A₀) (hT : y^2 ≤ T) :
    ∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ T ∧ y^2 ≤ T/M ∧ T/M ≤ 2*y^2 ∧ K₀ ≤ ⌈√(T/M)⌉₊ ∧ 1 ≤ ⌈√(T/M)⌉₊ ∧
      A₀*(2*(⌈√(T/M)⌉₊:ℝ)) ≤ T/M := by
  have hy2 : 0 < y^2 := by positivity
  have h1 : 1 ≤ T/y^2 := by rw [le_div_iff₀ hy2]; linarith
  have hM : 0 < ⌊T/y^2⌋₊ := Nat.floor_pos.mpr h1
  have hM' : (0:ℝ) < ⌊T/y^2⌋₊ := by exact_mod_cast hM
  have j1 : (⌊T/y^2⌋₊:ℝ) ≤ T/y^2 := Nat.floor_le (by linarith)
  have j2 : T/y^2 ≤ 2*⌊T/y^2⌋₊ := by
    have h2 := Nat.lt_floor_add_one (T/y^2)
    have h3 : (1:ℝ) ≤ ⌊T/y^2⌋₊ := by exact_mod_cast hM
    linarith
  set M := ⌊T/y^2⌋₊
  have w1 : y^2 ≤ T/M := by rw [le_div_iff₀ hy2] at j1; rw [le_div_iff₀ hM']; linarith
  have w2 : T/M ≤ 2*y^2 := by rw [div_le_iff₀ hy2] at j2; rw [div_le_iff₀ hM']; linarith
  have r1 : y ≤ √(T/M) := Real.le_sqrt_of_sq_le w1
  have r2 : √(T/M) ≤ 2*y := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have r3 : (⌈√(T/M)⌉₊:ℝ) ≤ 3*y := by have := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (T/M))).le; linarith
  have r4 : y ≤ (⌈√(T/M)⌉₊:ℝ) := r1.trans (Nat.le_ceil _)
  refine ⟨M, hM, ?_, w1, w2, by exact_mod_cast hK.trans r4, by exact_mod_cast hy.trans r4, ?_⟩
  · exact j1.trans (div_le_self (by linarith) (by nlinarith))
  · refine le_trans ?_ w1
    have := mul_le_mul_of_nonneg_left r3 hA0.le
    nlinarith

/-- **The bound.** For large n one integrable U lies above the loss plus M/n, for all histograms that fit the description, and
its mean exceeds the least mean loss by at most ε n^(-2/3). -/
theorem fit_bound {f : ℝ → ℝ} (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : PilotRisk f g)
    (hc : ∀ n X, Continuous (g n X)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X - oracleLoss f X ∂sampleLaw f n ≤ ε ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ M H, IsGreedyFit (g n X) X M H →
        oracleLoss f X ≤ sqDist H f ∧ sqDist H f + (M:ℝ)/n ≤ U X := by
  have hfc : ContinuousOn f (Icc 0 1) := by simpa using h.ac.continuousOn
  set S := |sharpC*∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ)| + 1 with hS
  have hS0 : 0 < S := by positivity
  obtain ⟨A₀, K₀, hA₀, H⟩ := local_lines_uniform h (ε := ε/4) (by positivity)
  set y : ℝ := max 1 (max K₀ (max (6*A₀) (32/ε))) with hy
  have y1 : 1 ≤ y := le_max_left _ _
  have y2 : (K₀:ℝ) ≤ y := (le_max_left _ _).trans (le_max_right _ _)
  have y3 : 6*A₀ ≤ y := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have y4 : 32/ε ≤ y := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have y0 : 0 < y := by linarith
  obtain ⟨η, hη, H⟩ := H (2*y^2)
  set δ := min 1 (ε/(12*(S+ε))) with hδ'
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : 3*δ*(S+ε) ≤ ε/4 := by
    have h1 : δ ≤ ε/(12*(S+ε)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  set κ := 3*(1+1/δ) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨J₁, hJ₁⟩ := ((GeneralPilot.nodal_error h.ac h.sq).eventually_le_const
    (by positivity : 0 < η/8/(2*y^2)^2)).exists_forall_of_atTop
  have hTT := SharpRisk.cbrt_tendsto
  filter_upwards [H, hTT.eventually_gt_atTop (2*y^2*J₁), hTT.eventually_ge_atTop (y^2), eventually_gt_atTop 0, hg.int,
    hg.lim.eventually_le_const (by positivity : 0 < min (η/12) (ε/4/κ)),
    (SharpRisk.oracle_tendsto h).eventually_le_const (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))] with
    n H hTJ hTy hn p1 p2 hor
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e23 : (n:ℝ)^(2/3:ℝ) = n/(n:ℝ)^(1/3:ℝ) := by
    have := SharpRisk.scaled_eq hn 1; simpa using this
  obtain ⟨m, hm, hmT, m1, m2, m3, m4, m5⟩ := block_choice y1 y2 y3 hA₀ hTy
  change K₀ ≤ startNo n m at m3
  change 1 ≤ startNo n m at m4
  change A₀*(2*(startNo n m:ℝ)) ≤ _ at m5
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  have hT3 : T^3 = n := cube_root
  have e23' : (n:ℝ)^(2/3:ℝ) = T^2 := by rw [e23, ← hT3]; field_simp
  rw [e23'] at H hor p2 ⊢
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmn : m ≤ n := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : T ≤ n := by
      rw [hT]; exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)).trans_eq (Real.rpow_one _)
    exact_mod_cast hmT.trans h2
  have hT2m : T ≤ 2*y^2*m := by rwa [div_le_iff₀ hm'] at m2
  have hJm : J₁ < m := by
    exact_mod_cast lt_of_mul_lt_mul_left (hTJ.trans_le hT2m) (by positivity)
  have hprob := h.prob
  -- the lines
  have hle := fun X : Fin n → ℝ => fit_lineErr hfc (hc n X) hm
  have hlm : ∀ i, Measurable fun X => (fitBase (g n X) m i, fitSlope (g n X) m i) := fun i => fit_meas (hg.l2 n).meas m i
  have k1 : T^2*sqDist (nodal m f) f ≤ η/8 := by
    calc _ ≤ (2*y^2*m)^2*sqDist (nodal m f) f :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0.le hT2m 2) (GeneralPilot.sqDist_nonneg _ _)
      _ = (2*y^2)^2*((m:ℝ)^2*sqDist (nodal m f) f) := by ring
      _ ≤ (2*y^2)^2*(η/8/(2*y^2)^2) := mul_le_mul_of_nonneg_left (hJ₁ m hJm.le) (by positivity)
      _ = _ := by field_simp
  have i0 : Integrable (fun X => 6*sqDist (g n X) f + 4*sqDist (nodal m f) f) (sampleLaw f n) :=
    (p1.const_mul _).add (integrable_const _)
  have i1 : Integrable (fun X => lineErr f m (fun i => fitBase (g n X) m i) (fun i => fitSlope (g n X) m i)) (sampleLaw f n) := by
    refine i0.mono' ?_ (Eventually.of_forall fun X => ?_)
    · have : ∀ i ∈ Finset.range m, Measurable fun X => ∫ x in lo m i..lo m (i+1), (f x - lineAt (fitBase (g n X) m i) (fitSlope (g n X) m i) x)^2 := by
        intro i hi
        have hc2 : Continuous fun p : ℝ × ℝ => ∫ x in lo m i..lo m (i+1), (ext f x - lineAt p.1 p.2 x)^2 := by
          have := h.dens.cont
          refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
          unfold lineAt; fun_prop
        have h1 := hc2.measurable.comp (hlm i)
        convert h1 using 1
        funext X
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (lo_lt hm i).le] at hx
        simp only
        rw [ext_eq ⟨(lo_nonneg _ _).trans hx.1, hx.2.trans (lo_le_one (Finset.mem_range.mp hi))⟩]
      exact (Finset.measurable_sum _ this).aestronglyMeasurable
    · have h0 : 0 ≤ lineErr f m (fun i => fitBase (g n X) m i) (fun i => fitSlope (g n X) m i) :=
        Finset.sum_nonneg fun i _ => piece_err_nonneg hm _ _ _ _
      exact (Real.norm_of_nonneg h0).trans_le (hle X)
  have k2 : T^2*∫ X, lineErr f m (fun i => fitBase (g n X) m i) (fun i => fitSlope (g n X) m i) ∂sampleLaw f n ≤ η := by
    have h1 := integral_mono i1 i0 hle
    rw [integral_add (p1.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg T)
    have h3 := p2.trans (min_le_left _ _)
    linarith
  obtain ⟨V, v1, v2, v3⟩ := H m (starts n m) hm (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩) (fun j hj => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      have hk' := List.mem_range.mp hk
      refine ⟨by omega, le_trans (mul_le_mul_of_nonneg_left ?_ hA₀.le) m5⟩
      exact_mod_cast (by omega : 2*k+1 ≤ 2*startNo n m)) (by rw [starts, oddCount_first]; exact m3) m2
    (fun i X => fitBase (g n X) m i) (fun i X => fitSlope (g n X) m i) (fun i => (hlm i).fst) (fun i => (hlm i).snd) i1 k2
  have hoi : Integrable (oracleLoss f) (sampleLaw f n) := by
    have := SharpRisk.ext_integrable h n hn
    rwa [h.law_ext, funext (OracleCount.GeneralPilot.oracleLoss_ext (n := n) f)] at this
  have j1 : Integrable (fun X => (1+3*δ)*V X + 8*(m:ℝ)/n) (sampleLaw f n) := (v1.const_mul _).add (integrable_const _)
  have j2 : Integrable (fun X => κ*sqDist (g n X) f) (sampleLaw f n) := p1.const_mul _
  have j3 : Integrable (fun X => (1+3*δ)*V X + 8*(m:ℝ)/n + κ*sqDist (g n X) f) (sampleLaw f n) := j1.add j2
  refine ⟨fun X => (1+3*δ)*V X + 8*(m:ℝ)/n + κ*sqDist (g n X) f, j3, ?_, ?_⟩
  · rw [integral_sub v1 hoi, mul_sub] at v2
    rw [integral_sub j3 hoi, integral_add j1 j2, integral_add (v1.const_mul _) (integrable_const _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    set EV := ∫ X, V X ∂sampleLaw f n
    set EO := ∫ X, oracleLoss f X ∂sampleLaw f n
    set EE := ∫ X, sqDist (g n X) f ∂sampleLaw f n
    have k1 : 3*δ*(T^2*EV) ≤ ε/4 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hδ2
      rw [hS]; linarith
    have k2 : κ*(T^2*EE) ≤ ε/4 := by
      refine (mul_le_mul_of_nonneg_left (p2.trans (min_le_right _ _)) hκ0.le).trans_eq ?_
      field_simp
    have k3 : T^2*(8*(m:ℝ)/n) ≤ ε/4 := by
      have e : T^2*(8*(m:ℝ)/n) = 8*m/T := by rw [← hT3]; field_simp
      rw [e, div_le_iff₀ hT0]
      have h1 : y^2*m ≤ T := by rwa [le_div_iff₀ hm'] at m1
      have h2 : 32 ≤ ε*y^2 := by
        rw [div_le_iff₀ hε] at y4
        nlinarith [mul_le_mul_of_nonneg_left y1 (mul_pos hε y0).le]
      have h3 := mul_le_mul_of_nonneg_left h1 hε.le
      have h4 := mul_le_mul_of_nonneg_right h2 hm'.le
      linarith
    have e : T^2*((1+3*δ)*EV+8*(m:ℝ)/n+κ*EE-EO) = (T^2*EV-T^2*EO) + 3*δ*(T^2*EV) + T^2*(8*(m:ℝ)/n) + κ*(T^2*EE) := by ring
    rw [e]; linarith
  · filter_upwards [v3, oracle_le h hn] with X hX hXo M H' hfit
    obtain ⟨pick, q1, -, cs, q2, q3, rfl, q4⟩ := hfit
    exact ⟨hXo cs q2, choice_loss hn (hc n X) hfc hm hδ hδ1 (hX (pick m) (q1 m) _ subset_rfl).2 (q4 m hm hmn)⟩

end GreedyRule
