module

public import GridPilot.Tame

/-! # Events that survive a small change of the costs

If U is an open event of the lattice model, then with nearly its probability the costs of the window
lie in U together with all costs within some δ of them. The costs of a pilot are of this kind. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {f f' : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {l x a : ℝ} {o L : ℕ} {U : Set (ℕ → ℕ → ℝ)}

/-- The costs agree up to r on all steps up to L. -/
def CloseTo (L : ℕ) (r : ℝ) (c c' : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, i < j → j ≤ L → |c' i j - c i j| < r

/-- The event only sees the costs of steps up to L. -/
def Sees (U : Set (ℕ → ℕ → ℝ)) (L : ℕ) : Prop :=
  ∀ c c', (∀ i j, i < j → j ≤ L → c i j = c' i j) → c ∈ U → c' ∈ U

/-- Costs that stay in U under changes by a bit more than 1/(m+1). -/
def core (U : Set (ℕ → ℕ → ℝ)) (L m : ℕ) : Set (ℕ → ℕ → ℝ) :=
  {c | ∃ r > 1/((m:ℝ)+1), ∀ c', CloseTo L r c c' → c' ∈ U}

theorem closeTo_open (L : ℕ) (r : ℝ) (c : ℕ → ℕ → ℝ) : IsOpen {c' | CloseTo L r c c'} := by
  have h : {c' | CloseTo L r c c'} = ⋂ i ∈ Finset.range L, ⋂ j ∈ Finset.range (L+1),
      {c' : ℕ → ℕ → ℝ | i < j → |c' i j - c i j| < r} := by
    ext c'
    simp only [CloseTo, mem_ofPred_eq, mem_iInter, Finset.mem_range]
    exact ⟨fun h i _ j hj hij => h i j hij (by omega), fun h i j hij hj => h i (by omega) j
      (by omega) hij⟩
  rw [h]
  refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => ?_
  by_cases h : i < j
  · simp only [h, forall_const]
    exact isOpen_lt (by fun_prop) continuous_const
  · simp only [h, false_imp_iff]; exact isOpen_univ

theorem core_open (U : Set (ℕ → ℕ → ℝ)) (L m : ℕ) : IsOpen (core U L m) := by
  refine isOpen_iff_mem_nhds.2 fun c ⟨r, hr, h⟩ => ?_
  have h0 : 0 < (r - 1/((m:ℝ)+1))/2 := half_pos (sub_pos.2 hr)
  refine mem_of_superset ((closeTo_open L ((r - 1/((m:ℝ)+1))/2) c).mem_nhds
    (fun i j _ _ => by rwa [sub_self, abs_zero])) fun c₁ h1 => ⟨r - (r - 1/((m:ℝ)+1))/2, by linarith,
      fun c' h2 => h c' fun i j hij hj => ?_⟩
  linarith [abs_sub_le (c' i j) (c₁ i j) (c i j), h1 i j hij hj, h2 i j hij hj]

theorem core_mono (U : Set (ℕ → ℕ → ℝ)) (L : ℕ) : Monotone (core U L) := by
  rintro m m' hm c ⟨r, hr, h⟩
  exact ⟨r, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hm)) hr, h⟩

theorem core_union (hU : IsOpen U) (hL : Sees U L) : ⋃ m, core U L m = U := by
  refine Subset.antisymm (iUnion_subset fun m c ⟨r, hr, h⟩ => h c fun i j _ _ => ?_) fun c hc => ?_
  · rw [sub_self, abs_zero]; exact lt_trans (by positivity) hr
  let T (y : Fin (L+1) × Fin (L+1) → ℝ) (i j : ℕ) : ℝ :=
    if h : i < L+1 ∧ j < L+1 then y (⟨i, h.1⟩, ⟨j, h.2⟩) else c i j
  have hT : Continuous T := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases h : i < L+1 ∧ j < L+1
    · simp only [T, dite_eq_left h]; fun_prop
    · simp only [T, dite_eq_right h]; fun_prop
  have h0 : T (fun p => c p.1 p.2) = c := by
    funext i j; simp [T]
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hU.preimage hT) (fun p => c p.1 p.2)
    (by rw [mem_preimage, h0]; exact hc)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  refine mem_iUnion.2 ⟨m, r, hm, fun c' h => ?_⟩
  have h1 : (fun p : Fin (L+1) × Fin (L+1) => if (p.1:ℕ) < p.2 then c' p.1 p.2 else c p.1 p.2) ∈
      Metric.ball (fun p : Fin (L+1) × Fin (L+1) => c p.1 p.2) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro p
    by_cases hp : (p.1:ℕ) < p.2
    · rw [ite_eq_left hp, Real.dist_eq]; exact h _ _ hp (by omega)
    · rw [ite_eq_right hp, dist_self]; exact hr
  refine hL _ _ (fun i j hij hj => ?_) (hb h1)
  simp only [T, dite_eq_left (show i < L+1 ∧ j < L+1 by omega), ite_eq_left hij]

theorem winCost_measurable (hf : Continuous f) (n G o : ℕ) (x : Fin 1 → ℝ) :
    Measurable fun X : Fin n → ℝ => winCost f G o x X := by
  refine Measurable.of_eval fun s => Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [winCost, cellCost]
  refine measurable_const.mul ?_
  rcases lt_or_ge (pt (gp G (winStart G o (x s))) (1/G) i) (pt (gp G (winStart G o (x s))) (1/G) j)
    with h | h
  · simp only [binLossOf_bias hf _ h, massErr]
    exact measurable_const.add ((((measurable_sampleMass n _ _).sub_const _).pow_const 2).div_const _)
  · have h0 (X : Fin n → ℝ) : sampleHeight X (pt (gp G (winStart G o (x s))) (1/G) i)
        (pt (gp G (winStart G o (x s))) (1/G) j) = 0 := by
      rw [sampleHeight, sampleMass, Finset.sum_eq_zero, zero_div, zero_div]
      exact fun k _ => ite_eq_right fun hk => (h.trans hk.1).not_gt hk.2
    simp only [binLossOf, h0]; exact measurable_const

/-- **Joint limit of the costs of a window**, for open events and all costs nearby. -/
theorem window_robust (hD : Dens f f') (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt f a x) (o L : ℕ) (hU : IsOpen U) (hL : Sees U L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ E : ∀ n : ℕ, Set (Fin n → ℝ), (∀ n, MeasurableSet (E n)) ∧
      (∀ n, ∀ X ∈ E n, ∀ c', CloseTo L δ (cellCost f X (gp (G n) (winStart (G n) o x)) (1/G n)) c' →
        c' ∈ U) ∧
      ∀ᶠ n in atTop, gaussLaw.real {ξ | modelCost a (f x) (1/l) ξ ∈ U} - ε <
        (iidLaw (densLaw f) n).real (E n) := by
  have h1 : Tendsto (fun m => gaussLaw {ξ | modelCost a (f x) (1/l) ξ ∈ core U L m}) atTop
      (𝓝 (gaussLaw {ξ | modelCost a (f x) (1/l) ξ ∈ U})) := by
    have h2 := tendsto_measure_iUnion_atTop (μ := gaussLaw)
      (s := fun m => {ξ | modelCost a (f x) (1/l) ξ ∈ core U L m})
      fun m m' hm ξ hξ => core_mono U L hm hξ
    have h3 : ⋃ m, {ξ | modelCost a (f x) (1/l) ξ ∈ core U L m} =
        {ξ | modelCost a (f x) (1/l) ξ ∈ U} := by
      conv_rhs => rw [← core_union hU hL]
      ext ξ; simp
    rwa [h3] at h2
  have h1' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  obtain ⟨m, hm⟩ := (h1'.eventually_const_lt (show gaussLaw.real
    {ξ | modelCost a (f x) (1/l) ξ ∈ U} - ε/2 < _ from sub_lt_self _ (half_pos hε))).exists
  let W : Set (Fin 1 → ℕ → ℕ → ℝ) := {c | c 0 ∈ core U L m}
  have hW : IsOpen W := (core_open U L m).preimage (continuous_apply 0)
  have hWL : SeesUpTo W L := fun c c' h ⟨r, hr, h2⟩ => ⟨r, hr, fun d hd => h2 d fun i j hij hj => by
    rw [h 0 i j hij hj]; exact hd i j hij hj⟩
  have hw := window_lower (N := 1) (x := fun _ => x) (a := fun _ => a) hD hl hG (fun _ => hx)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hd) o L hW hWL (half_pos hε)
  refine ⟨1/((m:ℝ)+1), by positivity, fun n => {X | winCost f (G n) o (fun _ : Fin 1 => x) X ∈ W},
    fun n => winCost_measurable hD.cont n (G n) o _ hW.measurableSet, ?_, ?_⟩
  · rintro n X ⟨r, hr, h2⟩ c' hc
    exact h2 c' fun i j hij hj => (hc i j hij hj).trans hr
  · have h8 : {ξ | winModel f (fun _ : Fin 1 => x) (fun _ => a) (1/l) L ξ ∈ W} =
        {ξ | modelCost a (f x) (1/l) ξ ∈ core U L m} := by
      ext ξ
      simp only [W, winModel, mem_ofPred_eq, Fin.val_zero, mul_zero, zero_add]
    rw [h8] at hw
    filter_upwards [hw] with n hn
    have hm : gaussLaw.real {ξ | modelCost a (f x) (1/l) ξ ∈ U} - ε/2 <
      gaussLaw.real {ξ | modelCost a (f x) (1/l) ξ ∈ core U L m} := hm
    linarith

end OracleCount.GridPilot
