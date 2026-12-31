import RandomCuts.CartCost

/-! # Little is lost to bins whose candidates leave a gap

The candidates of a bin are independent of the bin. So a bin of length r fails with probability at
most `gapBound`, times (100L/r)² for long bins (`fail_prob`). Along a branch the lengths fall by at
least L/100 per cut, and the sum of these bounds along a branch is finite. `lost_mean`: for every path
the mean length that is lost is at most 40001 `gapBound` times the length of the root. -/

open MeasureTheory ProbabilityTheory Set Filter GrownNoise
open scoped ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)

variable {M : ℕ} {w : ℝ → ℝ} {a c u v l L N : ℝ}

/-! ### Measurability -/

theorem place_meas {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Fin M → ℝ} {f g : Ω → ℝ} (hU : Measurable U)
    (hf : Measurable f) (hg : Measurable g) (i : Fin M) : Measurable fun o => place (f o) (g o) (U o i) :=
  hf.add ((hg.sub hf).mul ((measurable_pi_apply i).comp hU))

theorem seen_meas {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Path} {f g h : Ω → ℝ} (hW : Measurable W)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun o => seen (W o) (f o) (g o) (h o) := by
  have ev {f : Ω → ℝ} (hf : Measurable f) : Measurable fun o => f o^2/2 + W o (f o) :=
    ((hf.pow_const 2).div_const 2).add (BrownianRange.eval_joint.comp (hf.prodMk hW))
  exact ((((ev hh).sub (ev hf)).pow_const 2).div (hh.sub hf)).add
    ((((ev hg).sub (ev hh)).pow_const 2).div (hg.sub hh)) |>.sub ((((ev hg).sub (ev hf)).pow_const 2).div (hg.sub hf))

theorem loud_meas {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Path} {U : Ω → Fin M → ℝ} {f g : Ω → ℝ}
    (hW : Measurable W) (hU : Measurable U) (hf : Measurable f) (hg : Measurable g) (i : Fin M) :
    MeasurableSet {o | Loud (W o) (f o) (g o) (U o) i} := by
  have e : {o | Loud (W o) (f o) (g o) (U o) i} = ⋂ j, {o | seen (W o) (f o) (g o) (place (f o) (g o) (U o j)) ≤
      seen (W o) (f o) (g o) (place (f o) (g o) (U o i))} := by ext o; simp [Loud]
  rw [e]
  exact MeasurableSet.iInter fun j => measurableSet_le (seen_meas hW hf hg (place_meas hU hf hg j))
    (seen_meas hW hf hg (place_meas hU hf hg i))

theorem fail_meas {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Fin M → ℝ} {f g : Ω → ℝ} (hU : Measurable U)
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {o | Fail L N (f o) (g o) (U o)} := by
  have hp := place_meas hU hf hg
  have hr : Measurable fun o => reach L (g o - f o) := by unfold reach; fun_prop
  have le {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y) : Measurable fun o => x o ≤ y o :=
    measurableSet_setOfPred.mp (measurableSet_le hx hy)
  have lt {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y) : Measurable fun o => x o < y o :=
    measurableSet_setOfPred.mp (measurableSet_lt hx hy)
  refine measurableSet_setOfPred.mpr ?_
  unfold Fail Dense
  refine Measurable.or ?_ ?_
  · exact (lt measurable_const (hg.sub hf)).and
      (Measurable.forall fun j => ((le (hf.add hr) (hp j)).and (le (hp j) (hg.sub hr))).not)
  · refine (le (hg.sub hf) measurable_const).and (Measurable.not (Measurable.forall fun k => ?_))
    exact (le hf measurable_const).imp ((le measurable_const hg).imp
      (Measurable.exists fun j => (le measurable_const (hp j)).and (le (hp j) measurable_const)))

theorem parts_meas {Ω : Type*} [MeasurableSpace Ω] {f g h : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) : MeasurableSet {o | Parts L (f o) (g o) (h o)} :=
  (measurableSet_le measurable_const (hh.sub hf)).inter (measurableSet_le measurable_const (hg.sub hh))

theorem lost_meas (d : ℕ) {Ω : Type} [MeasurableSpace Ω] : ∀ {W : Ω → Path} {V : Ω → Tree (Fin M → ℝ)}
    {f g : Ω → ℝ}, Measurable W → Measurable V → Measurable f → Measurable g →
    Measurable fun o => lost L N (W o) d (V o) (f o) (g o) := by
  classical
  induction d with
  | zero => intro W V f g _ _ _ _; exact measurable_const
  | succ d ih =>
    intro W V f g hW hV hf hg
    have hU : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hp := place_meas hU hf hg
    refine Measurable.ite (measurableSet_lt (hg.sub hf) measurable_const) measurable_const
      (Measurable.ite (fail_meas hU hf hg) (hg.sub hf) (atBest_meas (loud_meas hW hU hf hg) (fun i =>
        Measurable.ite (parts_meas hf hg (hp i)) ?_ measurable_const) measurable_const))
    exact (ih hW ((below_meas _).comp hV) hf (hp i)).add (ih hW ((below_meas _).comp hV) (hp i) hg)

theorem pruned_meas (d : ℕ) {Ω : Type} [MeasurableSpace Ω] : ∀ {W : Ω → Path} {V : Ω → Tree (Fin M → ℝ)}
    {f g : Ω → ℝ}, Measurable W → Measurable V → Measurable f → Measurable g →
    Measurable fun o => pruned (W o) d (V o) (f o) (g o) := by
  induction d with
  | zero => intro W V f g hW _ hf hg; exact cost_meas hW hf hg
  | succ d ih =>
    intro W V f g hW hV hf hg
    have hU : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hp := place_meas hU hf hg
    exact (cost_meas hW hf hg).min (atBest_meas (loud_meas hW hU hf hg)
      (fun i => (ih hW ((below_meas _).comp hV) hf (hp i)).add (ih hW ((below_meas _).comp hV) (hp i) hg))
      (cost_meas hW hf hg))

/-! ### The chance of a gap -/

/-- All M candidates miss a set of fractions. -/
theorem miss (S : Set ℝ) : (Measure.pi fun _ : Fin M => uniform).real {U | ∀ j, U j ∈ S} = uniform.real S^M := by
  have : {U : Fin M → ℝ | ∀ j, U j ∈ S} = Set.pi univ fun _ => S := by ext U; simp
  rw [this, Measure.real, Measure.pi_pi, Finset.prod_const, ENNReal.toReal_pow]; simp [Measure.real]

theorem uniform_compl {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    uniform.real (Icc x y)ᶜ = 1 - (y-x) := by
  rw [probReal_compl_eq_one_sub measurableSet_Icc, uniform, measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc hx hy), Real.volume_real_Icc_of_le hxy]

/-- The chance that a bin of length at most 100L fails. -/
def gapBound (M : ℕ) (L N : ℝ) : ℝ := (1/2)^M + (100*L*N+1)*Real.exp (-(M/(100*L*N)))

theorem mid_prob (hL : 0 < L) (hac : L < c-a) (hM : 2 ≤ M) :
    (Measure.pi fun _ : Fin M => uniform).real
      {U | ∀ j, ¬(a + reach L (c-a) ≤ place a c (U j) ∧ place a c (U j) ≤ c - reach L (c-a))} ≤
      (1/2)^M*min 1 ((100*L/(c-a))^2) := by
  have hr : 0 < c-a := by linarith
  set D := reach L (c-a) with hD
  have D0 : 0 < D := lt_min (by linarith) (by linarith)
  have D1 : D ≤ (c-a)/4 := min_le_left _ _
  have e : {U : Fin M → ℝ | ∀ j, ¬(a + D ≤ place a c (U j) ∧ place a c (U j) ≤ c - D)} =
      {U | ∀ j, U j ∈ (Icc (D/(c-a)) (1-D/(c-a)))ᶜ} := by
    ext U
    refine forall_congr' fun j => not_congr (and_congr ?_ ?_)
    · rw [div_le_iff₀ hr, place]; constructor <;> intro h <;> linarith
    · rw [show (U j ≤ 1-D/(c-a) ↔ D/(c-a) ≤ 1 - U j) from le_sub_comm, div_le_iff₀ hr, place]; constructor <;> intro h <;> linarith
  have q1 : D/(c-a) ≤ 1/4 := by rw [div_le_iff₀ hr]; linarith
  rw [e, miss, uniform_compl (by positivity) (by linarith) (by linarith [div_pos D0 hr])]
  have e2 : 1 - (1-D/(c-a) - D/(c-a)) = 1/2*(4*D/(c-a)) := by ring
  rw [e2, mul_pow]
  have x0 : 0 ≤ 4*D/(c-a) := by positivity
  have x1 : 4*D/(c-a) ≤ 1 := by rw [div_le_one hr]; linarith
  have x2 : 4*D/(c-a) ≤ 100*L/(c-a) := by
    have : D ≤ 25*L := min_le_right _ _
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  gcongr
  exact le_min (pow_le_one₀ x0 x1) ((pow_le_pow_of_le_one x0 x1 hM).trans (by gcongr))

theorem dense_prob (hN : 0 < N) (hL : 0 < L) (ha : 0 ≤ a) (hac : a < c) (h : c-a ≤ 100*L) :
    (Measure.pi fun _ : Fin M => uniform).real {U | ¬Dense N a c U} ≤
      (100*L*N+1)*Real.exp (-(M/(100*L*N))) := by
  have hr : 0 < c-a := by linarith
  let K : Finset ℕ := (Finset.Icc ⌈a*N⌉₊ ⌊c*N⌋₊).filter fun k : ℕ => a ≤ k/N ∧ ((k:ℝ)+1)/N ≤ c
  let S (k : ℕ) : Set ℝ := (Icc ((k/N-a)/(c-a)) (((k+1)/N-a)/(c-a)))ᶜ
  have hsub : {U : Fin M → ℝ | ¬Dense N a c U} ⊆ ⋃ k ∈ K, {U | ∀ j, U j ∈ S k} := by
    intro U hU
    simp only [mem_ofPred_eq, Dense, not_forall, not_exists] at hU
    obtain ⟨k, k1, k2, hk⟩ := hU
    have hk' : (k:ℝ) ≤ c*N := by
      have := (le_div_iff₀ hN).mp (le_refl (((k:ℝ)+1)/N)); rw [div_le_iff₀ hN] at k2; linarith
    simp only [mem_iUnion]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by rwa [le_div_iff₀ hN] at k1),
      Nat.le_floor hk'⟩, k1, k2⟩, fun j hj => hk j ⟨?_, ?_⟩⟩
    · have := (div_le_iff₀ hr).mp hj.1; unfold place; linarith
    · have := (le_div_iff₀ hr).mp hj.2; unfold place; linarith
  have one (k : ℕ) (hk : k ∈ K) : (Measure.pi fun _ : Fin M => uniform).real {U | ∀ j, U j ∈ S k} ≤
      Real.exp (-(M/(100*L*N))) := by
    obtain ⟨-, k1, k2⟩ := Finset.mem_filter.mp hk
    have b1 : (k:ℝ)/N ≤ (k+1)/N := by gcongr; linarith
    rw [miss, uniform_compl (div_nonneg (by linarith) hr.le) (by gcongr) (by rw [div_le_one hr]; linarith)]
    have e : ((k+1)/N-a)/(c-a) - (k/N-a)/(c-a) = 1/(N*(c-a)) := by field_simp; ring
    have b2 : 1/(100*L*N) ≤ 1/(N*(c-a)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_; nlinarith
    have b3 : 1/(N*(c-a)) ≤ 1 := by
      have : 1/N ≤ c-a := by rw [add_div] at k2; linarith
      rw [div_le_one (by positivity)]; rwa [div_le_iff₀ hN, mul_comm] at this
    rw [e]
    calc (1 - 1/(N*(c-a)))^M ≤ (Real.exp (-(1/(100*L*N))))^M := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          linarith [Real.add_one_le_exp (-(1/(100*L*N)))]
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have card : (K.card:ℝ) ≤ 100*L*N+1 := by
    have c1 : K.card ≤ ⌊c*N⌋₊ + 1 - ⌈a*N⌉₊ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc])
    have c2 : (⌊c*N⌋₊:ℝ) ≤ c*N := Nat.floor_le (mul_nonneg (by linarith) hN.le)
    have c3 : a*N ≤ ⌈a*N⌉₊ := Nat.le_ceil _
    have c4 : (c-a)*N ≤ 100*L*N := by gcongr
    rcases le_total ⌈a*N⌉₊ (⌊c*N⌋₊+1) with h' | h'
    · have : (K.card:ℝ) ≤ ((⌊c*N⌋₊+1-⌈a*N⌉₊ : ℕ):ℝ) := by exact_mod_cast c1
      rw [Nat.cast_sub h'] at this; push_cast at this; linarith
    · have : K.card = 0 := by omega
      rw [this]; push_cast; positivity
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum one).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

theorem fail_prob (hN : 0 < N) (hL : 0 < L) (ha : 0 ≤ a) (hac : a < c) (hM : 2 ≤ M) :
    (Measure.pi fun _ : Fin M => uniform).real {U | Fail L N a c U} ≤
      gapBound M L N*min 1 ((100*L/(c-a))^2) := by
  have hr : 0 < c-a := by linarith
  have hsub : {U : Fin M → ℝ | Fail L N a c U} ⊆ {U | L < c-a ∧ ∀ j, ¬(a + reach L (c-a) ≤ place a c (U j) ∧
      place a c (U j) ≤ c - reach L (c-a))} ∪ {U | c-a ≤ 100*L ∧ ¬Dense N a c U} := fun U h => h
  rw [gapBound, add_mul]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · by_cases h : L < c-a
    · simpa [h] using mid_prob hL h hM
    · simp only [h, false_and, ofPred_false, measureReal_empty]; positivity
  · by_cases h : c-a ≤ 100*L
    · have : 1 ≤ (100*L/(c-a))^2 := one_le_pow₀ (by rwa [le_div_iff₀ hr, one_mul])
      rw [min_eq_left this, mul_one]
      simpa [h] using dense_prob hN hL ha hac h
    · simp only [h, false_and, ofPred_false, measureReal_empty]
      have : 0 ≤ (100*L*N+1)*Real.exp (-(M/(100*L*N))) := by positivity
      positivity

/-! ### The mean -/

/-- A bound for the sum of the chances along a branch that starts with length r. -/
def branch (L r : ℝ) : ℝ := 1 + 40000 - 4000000*L/(r+100*L)

theorem branch_mono (hL : 0 < L) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : branch L r ≤ branch L s := by
  unfold branch
  have : 4000000*L/(s+100*L) ≤ 4000000*L/(r+100*L) := by gcongr
  linarith

theorem branch_nonneg (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ branch L r := by
  have : 4000000*L/(r+100*L) ≤ 40000 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold branch; linarith

theorem branch_step (hL : 0 < L) {r : ℝ} (hr : L/100 ≤ r) :
    min 1 ((100*L/r)^2) + branch L (r-L/100) ≤ branch L r := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < r-L/100+100*L := by linarith
  have h2 : 0 < r+100*L := by linarith
  have e : 4000000*L/(r-L/100+100*L) - 4000000*L/(r+100*L) = 40000*L^2/((r-L/100+100*L)*(r+100*L)) := by
    generalize hx : r+100*L = x at *
    have hy : r-L/100+100*L = x-L/100 := by rw [← hx]; ring
    rw [hy] at h1 ⊢
    rw [div_sub_div _ _ h1.ne' h2.ne']; congr 1; ring
  have h3 : min 1 ((100*L/r)^2) ≤ 40000*L^2/(r+100*L)^2 := by
    rcases le_total r (100*L) with h | h
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (r+100*L)^2 ≤ (2*r)^2 := by gcongr; linarith
      nlinarith [pow_pos hL 2]
  have h4 : 40000*L^2/(r+100*L)^2 ≤ 40000*L^2/((r-L/100+100*L)*(r+100*L)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [sq]; gcongr; linarith
  unfold branch
  linarith

theorem lost_mean (hN : 0 < N) (hL : 0 < L) (hM : 2 ≤ M) (W : Path) (d : ℕ) : ∀ {a c : ℝ}, 0 ≤ a → a < c →
    ∫⁻ V : Tree (Fin M → ℝ), ENNReal.ofReal (lost L N W d V a c) ∂cutLaw M ≤
      ENNReal.ofReal ((c-a)*(gapBound M L N*branch L (c-a))) := by
  classical
  have hg : 0 ≤ gapBound M L N := by unfold gapBound; positivity
  induction d with
  | zero => intro a c _ _; simp [lost]
  | succ d ih =>
    intro a c ha hac
    have hr : 0 < c-a := by linarith
    by_cases hs : c-a < L/100
    · simp [lost, hs]
    have hs' := not_lt.mp hs
    set ν : Measure (Fin M → ℝ) := Measure.pi fun _ => uniform
    set F := {U : Fin M → ℝ | Fail L N a c U}
    have hF : MeasurableSet F := fail_meas measurable_id measurable_const measurable_const
    have hm : Measurable fun V : Tree (Fin M → ℝ) => ENNReal.ofReal (lost L N W (d+1) V a c) :=
      (lost_meas (d+1) (W := fun _ => W) measurable_const measurable_id measurable_const measurable_const).ennreal_ofReal
    have mb {a c : ℝ} : Measurable fun V : Tree (Fin M → ℝ) => ENNReal.ofReal (lost L N W d V a c) :=
      (lost_meas d (W := fun _ => W) measurable_const measurable_id measurable_const measurable_const).ennreal_ofReal
    have e : ∫⁻ V, ENNReal.ofReal (lost L N W (d+1) V a c) ∂cutLaw M =
        ∫⁻ U, ∫⁻ q : Tree (Fin M → ℝ) × Tree (Fin M → ℝ), ENNReal.ofReal (lost L N W (d+1) (join (U, q)) a c)
          ∂(cutLaw M).prod (cutLaw M) ∂ν := by
      rw [cutLaw, ← (split ν).lintegral_comp hm]
      exact lintegral_prod _ (hm.comp join_meas).aemeasurable
    have hdr : 0 ≤ branch L (c-a-L/100) := by
      linarith [branch_nonneg hL (show 0 ≤ c-a-L/100 by linarith)]
    have inner : ∀ᵐ U ∂ν, ∫⁻ q : Tree (Fin M → ℝ) × Tree (Fin M → ℝ),
        ENNReal.ofReal (lost L N W (d+1) (join (U, q)) a c) ∂(cutLaw M).prod (cutLaw M) ≤
        F.indicator (fun _ => ENNReal.ofReal (c-a)) U +
          ENNReal.ofReal ((c-a)*(gapBound M L N*branch L (c-a-L/100))) := by
      filter_upwards [root_ae] with U hU
      by_cases hUF : Fail L N a c U
      · have h1 (q : Tree (Fin M → ℝ) × Tree (Fin M → ℝ)) : lost L N W (d+1) (join (U, q)) a c = c-a := by
          rw [lost, ite_eq_right hs, join_root, ite_eq_left hUF]
        simp only [h1, lintegral_const, measure_univ, mul_one]
        rw [indicator_of_mem (show U ∈ F from hUF)]
        exact le_self_add
      rw [indicator_of_notMem (show U ∉ F from hUF), zero_add]
      rcases atBest_cases (Loud W a c U) with ⟨i, _, e⟩ | ⟨_, e⟩
      swap
      · have h1 (q : Tree (Fin M → ℝ) × Tree (Fin M → ℝ)) : lost L N W (d+1) (join (U, q)) a c = 0 := by
          rw [lost, ite_eq_right hs, join_root, ite_eq_right hUF, e]
        simp [h1]
      have hp := place_mem hac (hU i)
      set u := place a c (U i)
      by_cases hpar : Parts L a c u
      swap
      · have h1 (q : Tree (Fin M → ℝ) × Tree (Fin M → ℝ)) : lost L N W (d+1) (join (U, q)) a c = 0 := by
          rw [lost, ite_eq_right hs, join_root, ite_eq_right hUF, e, ite_eq_right hpar]
        simp [h1]
      have h1 (q : Tree (Fin M → ℝ) × Tree (Fin M → ℝ)) : ENNReal.ofReal (lost L N W (d+1) (join (U, q)) a c) ≤
          ENNReal.ofReal (lost L N W d q.1 a u) + ENNReal.ofReal (lost L N W d q.2 u c) := by
        rw [lost, ite_eq_right hs, join_root, ite_eq_right hUF, e, ite_eq_left hpar, join_false, join_true]
        exact ENNReal.ofReal_add_le
      refine (lintegral_mono h1).trans ?_
      have s1 := (measurePreserving_fst (μ := cutLaw M) (ν := cutLaw M)).lintegral_comp (mb (a := a) (c := u))
      have s2 := (measurePreserving_snd (μ := cutLaw M) (ν := cutLaw M)).lintegral_comp (mb (a := u) (c := c))
      refine (le_of_eq (lintegral_add_left (mb.comp measurable_fst) _)).trans ?_
      refine (le_of_eq (congrArg₂ (· + ·) s1 s2)).trans ?_
      refine (add_le_add (ih ha hp.1) (ih (ha.trans hp.1.le) hp.2)).trans ?_
      have u1 := sub_pos.mpr hp.1
      have u2 := sub_pos.mpr hp.2
      have b1 := branch_nonneg hL u1.le
      have b2 := branch_nonneg hL u2.le
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have m1 := branch_mono hL u1.le (show u-a ≤ c-a-L/100 by linarith [hpar.2])
      have m2 := branch_mono hL u2.le (show c-u ≤ c-a-L/100 by linarith [hpar.1])
      calc _ ≤ (u-a)*(gapBound M L N*branch L (c-a-L/100)) + (c-u)*(gapBound M L N*branch L (c-a-L/100)) := by gcongr
        _ = _ := by ring
    rw [e]
    refine (lintegral_mono_ae inner).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hF, lintegral_const, measure_univ, mul_one,
      ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f1 := fail_prob (M := M) hN hL ha hac hM
    have f2 := branch_step hL hs'
    calc _ ≤ (c-a)*(gapBound M L N*min 1 ((100*L/(c-a))^2)) + (c-a)*(gapBound M L N*branch L (c-a-L/100)) := by gcongr
      _ = (c-a)*(gapBound M L N*(min 1 ((100*L/(c-a))^2) + branch L (c-a-L/100))) := by ring
      _ ≤ _ := by gcongr

end OracleCount.RandomCuts
