import Greedy.PoolEnvelope
import Greedy.PoolSites
import Greedy.Theorem

/-!
# From the pooled cuts to the comparison with grids

The best cuts may be chosen in any way, also without measurability. The sites of the comparison are
replaced by measurable majorants, and the loss of the pool by a measurable majorant.
-/

open Filter MeasureTheory Set OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk GreedyStuck
  GreedyAffine GreedyLimits GreedyGeometry GreedyCoverage GreedyRounding GreedyRisk GreedySufficiency
  GreedyEmpirical GreedyBridge GreedyMany
open scoped Topology
noncomputable section
namespace GreedyPool

variable {b : ℝ} {js : ℕ → List ℕ}

/-- Greedy rules for every start and every sample. -/
abbrev Rules := ∀ n : ℕ, ∀ X : Fin n → ℝ, ℕ → GreedyStuck.Rule (List.ofFn X)

/-- Rescaled places of the pooled cuts. -/
def places (js : ℕ → List ℕ) (pick : Rules) (n : ℕ) (X : Fin n → ℝ) : Set ℝ :=
  (fun c => scale n * c.x) '' pool (pick n X) (js n)

/-- At every fixed place, the distance to the pool and to 0 has a tail of order u^(-8). -/
def Tail (b : ℝ) (js : ℕ → List ℕ) (pick : Rules) (n : ℕ) (D : ℝ) : Prop :=
  ∀ (x : ℝ) (e : (Fin n → ℝ) → ℝ), 0 ≤ x → x < scale n → (∀ X, e X ≤ x) →
    (∀ X, ∀ t ∈ places js pick n X, e X ≤ |t-x| + 1) → ∀ u : ℝ, 512 ≤ u →
      (sampleLaw (line b) n).real {X | u < e X} ≤ D/u^8

/-- A majorant that satisfies every measurable bound. -/
def Least {n : ℕ} (b : ℝ) (L U : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ h : (Fin n → ℝ) → ℝ, AEMeasurable h (sampleLaw (line b) n) →
    (∀ᵐ X ∂sampleLaw (line b) n, L X ≤ h X) → ∀ᵐ X ∂sampleLaw (line b) n, U X ≤ h X

/-- Almost every sample has no ties and lies in (0,1). -/
theorem ae_reg (hb : 0 ≤ b) (hb' : b ≤ 2) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw (line b) n, Function.Injective X ∧ ∀ i, 0 < X i ∧ X i < 1 := by
  have h := GreedyAffine.density hb hb'
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  filter_upwards [hreg] with X hX
  exact ⟨fun i j hij => hX.inj (by
    change prim (ext (line b)) (X i) = prim (ext (line b)) (X j); rw [hij]), hX.mem⟩

theorem bad_null (hb : 0 ≤ b) (hb' : b ≤ 2) (n : ℕ) :
    (sampleLaw (line b) n).real {X | ¬ Function.Injective X} = 0 := by
  rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
  filter_upwards [ae_reg hb hb' n] with X hX h using h hX.1

/-- One tree has the window moments, with a constant that does not depend on the start. -/
theorem forest_moments (hb : 0 < b) (hb' : b ≤ 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n), 2 ≤ n →
    ∀ (pick : ∀ X : Fin n → ℝ, GreedyStuck.Rule (List.ofFn X)) (hp : ∀ X, Greedy (line b) (pick X))
      (P : (Fin n → ℝ) → Set ℝ),
      GreedyDisplacement.WindowMoments (sampleLaw (line b) n) (forest hb hn pick hp P).rule
        (forest hb hn pick hp P).bad 8 C 512 := by
  obtain ⟨M, hM, hm⟩ := fixed_windows (GreedyAffine.density hb.le hb') 6
  exact ⟨(1/b)^32*M, by positivity, fun n hn hn2 pick hp P =>
    (true_path hb hb' hn forest_graph).moments hn2 (by positivity) hm⟩

/-- Two counted knots differ by at most n + 2 observations. -/
theorem count_bdd (hb : 0 ≤ b) (hb' : b ≤ 2) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    {v w : GreedyDisplacement.Knot} (hv : CountKnot (line b) 1 X v) (hw : CountKnot (line b) 1 X w) :
    |v.z - w.z| ≤ ((n:ℝ)+2)/scale n := by
  have ht := scale_pos hn
  have hc := counts_unit (GreedyAffine.density hb hb') hn X
  have one {v w : GreedyDisplacement.Knot} (hv : CountKnot (line b) 1 X v)
      (hw : CountKnot (line b) 1 X w) (h : v.t ≤ w.t) : |v.z - w.z| ≤ ((n:ℝ)+2)/scale n := by
    simpa using countKnot_diff one_pos hn hv hw hc (div_nonneg hv.1 ht.le) h
      ((div_le_one ht).mpr hw.2.1)
  rcases le_total v.t w.t with h | h
  · exact one hv hw h
  · rw [abs_sub_comm]; exact one hw hv h

theorem aemeasurable_total {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (e : Site)
    (v : Site → ℝ) (t : Ω → ℕ → Site) (G : ℕ) (h : ∀ i < G, AEMeasurable (fun x => v (t x i)) μ) :
    AEMeasurable (fun x => GreedyRisk.total n ((List.range G).map (t x) ++ [e]) v) μ := by
  have key : ∀ G, (∀ i < G, AEMeasurable (fun x => v (t x i)) μ) →
      AEMeasurable (fun x => ((List.range G).map (fun i => v (t x i))).sum) μ := by
    intro G
    induction G with
    | zero => simp
    | succ G ih =>
      intro h
      refine ((ih fun i hi => h i (by omega)).add (h G (by omega))).congr (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
  refine ((((key G h).add_const (v e))).div_const (scale n)).congr (ae_of_all _ fun x => ?_)
  simp [GreedyRisk.total, List.map_append, List.sum_append, Function.comp_def]

theorem total_mono (p : Params) {n : ℕ} (hn : 0 < n) {e e' : Site} (he : charge p e ≤ charge p e')
    {a t : ℕ → Site} (G : ℕ) (h : ∀ i < G, charge p (a i) ≤ charge p (t i)) :
    GreedyRisk.total n ((List.range G).map a ++ [e]) (charge p) ≤
      GreedyRisk.total n ((List.range G).map t ++ [e']) (charge p) := by
  refine div_le_div_of_nonneg_right ?_ (scale_pos hn).le
  simp only [List.map_append, List.sum_append, List.map_map]
  refine add_le_add (List.sum_le_sum fun i hi => h i (List.mem_range.mp hi)) (by simpa using he)

def origin : Site := ⟨0,0,0,0,0⟩

theorem site_conditions (hb : 0 < b) (hb' : b ≤ 2) (hs : Small js) (hd : Diverse js) (pick : Rules)
    (hp : ∀ n X j, Greedy (line b) (pick n X j)) {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ᶠ n in atTop, Tail b js pick n D) {U : Loss}
    (hU : ∀ᶠ n in atTop, Least b (fun X => poolLoss (line b) (pool (pick n X) (js n))) (U n)) :
    SiteConditions (sampleLaw (line b)) (scaled U) (scaledGrid (grid b)) := by
  have hf := GreedyAffine.density hb.le hb'
  have hprob := sampleLaw_prob hf
  obtain ⟨C, hC, hwin⟩ := forest_moments hb hb'
  obtain ⟨M, hM, hm⟩ := fixed_windows hf 12
  intro k
  have hk : (0:ℝ) < (k:ℝ)+2 := by positivity
  refine ⟨b^2/12, 1/((k:ℝ)+2), ((k:ℝ)+3)*(1+M), by positivity, by positivity, ?_⟩
  intro p hpc hpd hpr
  obtain ⟨W, hW, hw⟩ := fixed_windows hf (6*(2+2/p.η))
  -- the sites of every sample
  have h1 : ∀ n (X : Fin n → ℝ), ∃ (a : ℕ → Site) (e : Site) (N : Net p), 0 < n →
      SampleSites b X (pool (pick n X) (js n)) p (cells n k) a e N := by
    intro n X
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ => origin, origin, ⟨∅, fun _ => 0, by simp⟩, fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨a, e, N, h⟩ := exists_sites (X := X) hb.le hb' hn hpc hpr (cells_pos hn k) (by
        rw [hpd, one_div, inv_mul_le_iff₀ hk]
        exact (div_le_iff₀ (scale_pos hn)).mp (density_bound hn k))
        (fun c hc => pool_mem (fun j _ => hp n X j) hc)
      exact ⟨a, e, N, fun _ => h⟩
  choose a e N hsite using h1
  -- the distance to 0 and to the pool
  have hzero {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) {i : ℕ} (hi : i < cells n k) :
      (a n X i).e ≤ (i:ℝ)*scale n/cells n k := by
    obtain ⟨h2, h3⟩ := (hsite n X hn).place i hi
    have := h3.2.2.1 0 (hsite n X hn).zero
    rwa [zero_sub, abs_neg, h2, abs_of_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos hn).le) (Nat.cast_nonneg _))] at this
  have hnear {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) {i : ℕ} (hi : i < cells n k) :
      ∀ t ∈ places js pick n X, (a n X i).e ≤ |t-(a n X i).x| + p.r := by
    rintro _ ⟨c, hc, rfl⟩
    exact displacement p ((hsite n X hn).place i hi).2 (pool := places js pick n X)
      (by rintro _ ⟨c, hc, rfl⟩; exact (hsite n X hn).cover c hc) ⟨c, hc, rfl⟩ le_rfl
  have hplace {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < cells n k) :
      0 ≤ (i:ℝ)*scale n/cells n k ∧ (i:ℝ)*scale n/cells n k < scale n := by
    have hG : (0:ℝ) < cells n k := by exact_mod_cast cells_pos hn k
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos hn).le) hG.le, (div_lt_iff₀ hG).mpr ?_⟩
    rw [mul_comm (scale n)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) (scale_pos hn)
  -- bounds at every site
  have hbound : ∀ᶠ n in atTop, ∀ i < cells n k,
      LocalBound (sampleLaw (line b) n) p (fun X => a n X i) (1+M) ∧
      LargeBound (sampleLaw (line b) n) (fun X => a n X i) (1+W) ∧
      ∀ᵐ X ∂sampleLaw (line b) n, (a n X i).e ≤ scale n + ((n:ℝ)+2)/scale n ∧
        |(a n X i).err| ≤ scale n + ((n:ℝ)+2)/scale n ∧
        |(a n X i).osc| ≤ scale n + ((n:ℝ)+2)/scale n := by
    have ht : Tendsto scale atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
    have ht' := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
    filter_upwards [eventually_ge_atTop 2, ht'.eventually_ge_atTop (1/p.r)] with n hn2 hr i hi
    have hn : 0 < n := by omega
    have hcnt : SiteCounts b p (fun X => a n X i) := by
      filter_upwards [ae_reg hb.le hb' n] with X hX using (hsite n X hn).counts hX.1 i hi
    obtain ⟨h2, h3⟩ := hcnt.windows (fun X => ((hsite n X hn).place i hi).1) hb.le hb' hn
    obtain ⟨h4, h5⟩ := site_windows h2 h3 hf hn2 ((div_le_iff₀ p.hr).mp hr) hm hw
    refine ⟨h4, h5, ?_⟩
    have hT := scale_pos hn
    have hq : 0 ≤ ((n:ℝ)+2)/scale n := by positivity
    filter_upwards [hcnt] with X hX
    obtain ⟨h6, h7, v, h8, -, h9⟩ := hX
    refine ⟨((hzero hn X hi).trans (hplace hn hi).2.le).trans (le_add_of_nonneg_right hq), ?_, ?_⟩
    · exact (count_bdd hb.le hb' hn h7 h6).trans (le_add_of_nonneg_left hT.le)
    · exact (h9.trans (count_bdd hb.le hb' hn h8 h7)).trans (le_add_of_nonneg_left hT.le)
  -- measurable majorants
  have h2 : ∀ n i, ∃ t : (Fin n → ℝ) → Site,
      (LocalBound (sampleLaw (line b) n) p (fun X => a n X i) (1+M) ∧
      LargeBound (sampleLaw (line b) n) (fun X => a n X i) (1+W) ∧
      ∀ᵐ X ∂sampleLaw (line b) n, (a n X i).e ≤ scale n + ((n:ℝ)+2)/scale n ∧
        |(a n X i).err| ≤ scale n + ((n:ℝ)+2)/scale n ∧
        |(a n X i).osc| ≤ scale n + ((n:ℝ)+2)/scale n) →
      SiteWindows (sampleLaw (line b) n) p t (1+M) (1+W) ∧
      (∀ᵐ X ∂sampleLaw (line b) n, charge p (a n X i) ≤ charge p (t X)) ∧
      ∀ u : ℝ, 0 ≤ u → (sampleLaw (line b) n).real {X | u < (t X).e} ≤
        (sampleLaw (line b) n).real {X | u < (a n X i).e} := by
    intro n i
    by_cases h : LocalBound (sampleLaw (line b) n) p (fun X => a n X i) (1+M) ∧
      LargeBound (sampleLaw (line b) n) (fun X => a n X i) (1+W) ∧
      ∀ᵐ X ∂sampleLaw (line b) n, (a n X i).e ≤ scale n + ((n:ℝ)+2)/scale n ∧
        |(a n X i).err| ≤ scale n + ((n:ℝ)+2)/scale n ∧
        |(a n X i).osc| ≤ scale n + ((n:ℝ)+2)/scale n
    · obtain ⟨t, ht⟩ := exists_site h.1 h.2.1 h.2.2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨fun _ => origin, fun h' => absurd h' h⟩
  choose t' htt using h2
  let t (n : ℕ) (X : Fin n → ℝ) (i : ℕ) : Site := t' n i X
  let R := windowCap p D (1+W)
  have hR : 0 ≤ R := windowCap_nonneg p hD (by positivity)
  have hmom : ∀ᶠ n in atTop, ∀ i < cells n k,
      SiteMoments (sampleLaw (line b) n) p (fun X => t n X i) (1+M) R := by
    filter_upwards [hbound, ht, eventually_gt_atTop 0] with n h3 h4 hn i hi
    obtain ⟨h5, -, h6⟩ := htt n i (h3 i hi)
    refine h5.moments hD (by positivity) fun u hu => (h6 u (by linarith)).trans ?_
    refine h4 _ (fun X => (a n X i).e) (hplace hn hi).1 (hplace hn hi).2 (fun X => hzero hn X hi)
      (fun X s hs => ?_) u hu
    have := hnear hn X hi s hs
    rw [((hsite n X hn).place i hi).1] at this
    linarith
  refine ⟨((k:ℝ)+3)*R, fun n X => sites n k (t n) (fun _ => origin) X, ?_, ?_⟩
  · filter_upwards [hmom, hbound, hU, eventually_gt_atTop 0] with n h3 h4 h5 hn
    refine ⟨moments_of_sites hn p (t n) (fun _ => origin) (count_bound hn k) h3
      (SiteMoments.fixed p _ (by positivity) hR (fun _ => by simp [origin, Site.e])
        fun _ => by simp [origin, Site.err]), ?_⟩
    have hq : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    let V (X : Fin n → ℝ) := factor p * scaledGrid (grid b) n (cells n k) X +
      2 * GreedyRisk.total n (sites n k (t n) (fun _ => origin) X) (charge p)
    have hVm : AEMeasurable V (sampleLaw (line b) n) := by
      refine (((h1_integrable_gridLoss hf hn (cells_pos hn k)).const_mul _).aemeasurable.const_mul
        _).add ((aemeasurable_total origin (charge p) (t n) _ fun i hi => ?_).const_mul _)
      refine (h3 i hi).envInt.aemeasurable.sqrt.congr (ae_of_all _ fun X => ?_)
      exact Real.sqrt_sq (charge_nonneg p _)
    have hle : ∀ᵐ X ∂sampleLaw (line b) n,
        poolLoss (line b) (pool (pick n X) (js n)) ≤ V X / (n:ℝ)^(2/3:ℝ) := by
      have h6 : ∀ᵐ X ∂sampleLaw (line b) n, ∀ i < cells n k, charge p (a n X i) ≤ charge p (t n X i) :=
        ae_all_iff.mpr fun i => by
          by_cases hi : i < cells n k
          · exact (htt n i (h4 i hi)).2.1.mono fun X hX _ => hX
          · exact ae_of_all _ fun X h => absurd h hi
      filter_upwards [ae_reg hb.le hb' n, h6] with X hX hX'
      rw [le_div_iff₀ hq, mul_comm]
      have hS := hsite n X hn
      refine ((hS.paths fun i => (hX.2 i).2).majorizes.le hn).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (total_mono p hn ?_ _ hX') (by norm_num))
      have h7 : ¬ 2*p.r < 0 := by linarith [p.hr]
      have h8 : bad p (e n X) = 0 := by rw [bad, hS.fixed.1, ite_eq_right h7]
      have h9 : bad p origin = 0 := by simp [bad, h7, origin, Site.e]
      rw [charge, charge, h8, h9, hS.fixed.2]
      simp [origin, Site.err]
    filter_upwards [h5 _ (hVm.div_const _) hle] with X hX
    rwa [le_div_iff₀ hq, mul_comm] at hX
  · refine expected_miss_tendsto (sampleLaw (line b)) (fun n => cells n k) p t (fun _ _ => origin)
      ((eventually_gt_atTop 0).mono fun _ hn => cells_pos hn k)
      ((eventually_gt_atTop 0).mono fun _ hn => density_bound hn k)
      (Eventually.of_forall fun _ _ => by simp [origin, Site.e])
      (hmom.mono fun n h i hi => (h i hi).farMeas) ?_
    intro δ hδ
    obtain ⟨L, d, hL, hd2, hmsh, hdisp⟩ := tolerances p hδ C (q := 8) (by decide)
    refine ⟨missed js k d L, missed_limit hs hd k hd2 (by linarith), ?_⟩
    filter_upwards [hbound, hs L (by linarith), eventually_ge_atTop 2] with n h3 hj hn2 i hi hi'
    have hn : 0 < n := by omega
    refine ((htt n i (h3 i hi)).2.2 _ (by have := p.hr; positivity)).trans ?_
    obtain ⟨j, hjm, hji⟩ : ∃ j ∈ js n,
        i ∉ GreedyNominal.farSites d (cells n k) ([j].map (GreedyStarts.bandCount (band n L))) := by
      by_contra! hall
      refine hi' (List.mem_filter.mpr ⟨List.mem_range.mpr hi, List.all_eq_true.mpr fun m hm => ?_⟩)
      obtain ⟨j, hjm, rfl⟩ := List.mem_map.mp hm
      exact List.all_eq_true.mp (List.mem_filter.mp (hall j hjm)).2 _ (by simp)
    refine one_site (F := forest hb hn (fun X => pick n X j) (fun X => hp n X j) (places js pick n))
      hn hL hd2 (by decide) hC (hwin n hn hn2 _ _ _)
      (forest_grows fun X c hc => ⟨c, ⟨j, hjm, hc⟩, rfl⟩)
      (fun X x hx => ⟨((hsite n X hn).place x hx).1, hnear hn X hx⟩)
      (fun j' hj' => by obtain rfl := List.mem_singleton.mp hj'; exact hj _ hjm) hi hji hmsh hdisp ?_
    exact (bad_null hb.le hb' n).trans_lt (half_pos hδ)

end GreedyPool
