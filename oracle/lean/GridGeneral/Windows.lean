module

public import GridGeneral.CellLimit
public import GridGeneral.LongProb

/-! # Windows of L cells around finitely many points

Step 1 of Proposition B4, for N distinct points at once. The cost matrices of the windows converge
jointly in law to independent copies of the Gaussian lattice model. So an open event has, in the
limit, at least its probability in the model. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n N L o : ℕ} {G : ℕ → ℕ} {l δ : ℝ} {x a : Fin N → ℝ}

/-- First cell of the window in which the point x has the index o. -/
def winStart (G o : ℕ) (x : ℝ) : ℕ := ⌊(G:ℝ)*x⌋₊ - o

/-- The window lies in [0,1], and its site o is the grid point below x. -/
theorem win_ok (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (o L : ℕ) : ∀ᶠ n in atTop, 0 < G n ∧
      winStart (G n) o x + o = ⌊(G n:ℝ)*x⌋₊ ∧ winStart (G n) o x + L ≤ G n := by
  have h1 := sub_pos.2 hx.2
  filter_upwards [crit_pos hl hG, (crit_atTop hl hG).eventually_ge_atTop ((o+1)/x),
    (crit_atTop hl hG).eventually_ge_atTop (L/(1-x))] with n h2 h3 h4
  have hG' : (0:ℝ) < G n := by exact_mod_cast h2
  rw [div_le_iff₀ hx.1] at h3
  rw [div_le_iff₀ h1] at h4
  have h5 := Nat.floor_le (mul_nonneg hG'.le hx.1.le)
  have h6 := Nat.lt_floor_add_one ((G n:ℝ)*x)
  have h7 : o ≤ ⌊(G n:ℝ)*x⌋₊ := Nat.le_floor (by linarith)
  have h8 : ⌊(G n:ℝ)*x⌋₊ + L ≤ G n := by
    have : (⌊(G n:ℝ)*x⌋₊:ℝ) + L ≤ G n := by linarith
    exact_mod_cast this
  unfold winStart
  exact ⟨h2, by omega, by omega⟩

theorem win_near (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (o L : ℕ) : NearBlock x (o+L+1) L
      (fun n => gp (G n) (winStart (G n) o x)) (fun n => 1 / (G n:ℝ)) := by
  have h0 := win_ok hl hG hx o L
  refine ⟨by positivity, h0.mono fun n h => by have := h.1; positivity,
    Eventually.of_forall fun n => gp_nonneg _ _, h0.mono fun n h => (pt_grid_mem h.1 h.2.2).2,
    h0.mono fun n h y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h
  have hG' : (0:ℝ) < G n := by exact_mod_cast h1
  have h4 := site_near h1 hx.1.le
  have h5 : gp (G n) ⌊(G n:ℝ)*x⌋₊ = gp (G n) (winStart (G n) o x) + o * (1/(G n:ℝ)) := by
    rw [← h2]; unfold gp; push_cast; ring
  rw [h5] at h4
  have h6 : (0:ℝ) < 1/(G n:ℝ) := by positivity
  have h7 : (0:ℝ) ≤ o * (1/(G n:ℝ)) := by positivity
  have h8 : (0:ℝ) ≤ L * (1/(G n:ℝ)) := by positivity
  have h9 := hy.2
  unfold pt at h9
  rw [add_mul, add_mul, one_mul, abs_le]
  constructor <;> linarith [hy.1, h4.1, h4.2]

/-- The cost matrices of N windows. -/
def winCost (f : ℝ → ℝ) (G o : ℕ) (x : Fin N → ℝ) (X : Fin n → ℝ) (s : Fin N) : ℕ → ℕ → ℝ :=
  cellCost f X (gp G (winStart G o (x s))) (1/G)

/-- Copy s of the lattice model. It uses the cells from L s on. -/
def winModel (f : ℝ → ℝ) (x a : Fin N → ℝ) (δ : ℝ) (L : ℕ) (ξ : ℕ → ℝ) (s : Fin N) :
    ℕ → ℕ → ℝ := modelCost (a s) (f (x s)) δ fun l => ξ (L*s + l)

/-- An event that only sees the costs of steps up to L. -/
def SeesUpTo (U : Set (Fin N → ℕ → ℕ → ℝ)) (L : ℕ) : Prop :=
  ∀ c c' : Fin N → ℕ → ℕ → ℝ, (∀ s i j, i < j → j ≤ L → c s i j = c' s i j) → c ∈ U → c' ∈ U

/-- **Joint limit of the costs of the windows**, for open events. -/
theorem window_lower (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
    (hx : ∀ s, x s ∈ Ioo (0:ℝ) 1) (hinj : Function.Injective x)
    (hd : ∀ s, HasDerivAt f (a s) (x s)) (o L : ℕ) {U : Set (Fin N → ℕ → ℕ → ℝ)} (hU : IsOpen U)
    (hL : SeesUpTo U L) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      gaussLaw.real {ξ | winModel f x a (1/l) L ξ ∈ U} - ε <
        (iidLaw (densLaw f) n).real {X | winCost f (G n) o x X ∈ U} := by
  classical
  have := hD.prob
  have hδ := one_div_pos.2 hl
  set δ := 1/l
  let D (n : ℕ) : ℝ := 1 / (G n:ℝ)
  let z (s : Fin N) (n : ℕ) : ℝ := gp (G n) (winStart (G n) o (x s))
  have hb (s : Fin N) : NearBlock (x s) (o+L+1) L (z s) D := win_near hl hG (hx s) o L
  have hD0 : ∀ᶠ n in atTop, 0 < D n := (crit_pos hl hG).mono fun n h => by
    simp only [D]; positivity
  have hD3 : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3)) := crit_width hl hG
  have hw := width_tendsto hD0 hD3
  -- the joint count vector
  let ap (n : ℕ) (p : Fin N × Fin L) : ℝ := pt (z p.1 n) (D n) p.2
  let e (p : Fin N × Fin L) : ℕ := L * p.1 + p.2
  have he : Function.Injective e := by
    rintro ⟨s, l⟩ ⟨s', l'⟩ h
    have hL0 : 0 < L := l.pos
    have h1 := congrArg (· / L) h
    have h2 := congrArg (· % L) h
    simp only [e, Nat.mul_add_div hL0, Nat.div_eq_of_lt l.isLt, Nat.div_eq_of_lt l'.isLt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt, Nat.mod_eq_of_lt l'.isLt, add_zero] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hap (p : Fin N × Fin L) : Tendsto (ap · p) atTop (𝓝 (x p.1)) :=
    (hb p.1).point hw p.2.isLt.le
  have hsep (p q : Fin N × Fin L) (h : x p.1 < x q.1) : ∀ᶠ n in atTop,
      ap n p + D n ≤ ap n q := by
    have h1 := (hap p).add hw
    rw [add_zero] at h1
    exact (h1.eventually_lt (hap q) h).mono fun n h => h.le
  have hc : ∀ᶠ n in atTop, Cells (ap n) (D n) := by
    have h1 : ∀ᶠ n in atTop, ∀ p q : Fin N × Fin L, x p.1 < x q.1 → ap n p + D n ≤ ap n q :=
      eventually_all.2 fun p => eventually_all.2 fun q => by
        by_cases h : x p.1 < x q.1
        · exact (hsep p q h).mono fun n h _ => h
        · exact Eventually.of_forall fun n h' => absurd h' h
    have h2 : ∀ᶠ n in atTop, ∀ s : Fin N, Cells (fun l : Fin L => pt (z s n) (D n) l) (D n) :=
      eventually_all.2 fun s => by
        filter_upwards [(hb s).pos, (hb s).left, (hb s).right] with n a b c using cells_pt a b c
    filter_upwards [h1, h2, hD0] with n h1 h2 h3
    refine ⟨h3, fun p => (h2 p.1).left p.2, fun p => (h2 p.1).right p.2, fun p q hpq => ?_⟩
    by_cases hs : p.1 = q.1
    · have h4 := (h2 p.1).disj p.2 q.2 fun h => hpq (Prod.ext hs h)
      simp only [ap, ← hs]
      exact h4
    · rcases lt_or_gt_of_ne fun h => hs (hinj h) with h | h
      · exact Or.inl (h1 p q h)
      · exact Or.inr (h1 q p h)
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin N × Fin L)) :=
    ⟨(iidLaw (densLaw f) n).map (famVec f (ap n) (D n)), inferInstance⟩
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin N × Fin L)) :=
    ⟨gaussLaw.map (famLimit (fun p => f (x p.1)) e), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := famVec_tendsto hD (x := fun p => x p.1) he hc hap hw
    (mass_tendsto hδ hD0 hD3) (fun _ => rfl) rfl
  -- the deterministic error of the costs
  let u (n : ℕ) (s : Fin N) (i j : ℕ) : ℝ := if i < j ∧ j ≤ L then
    n * SharpRisk.bias f (pt (z s n) (D n) i) (pt (z s n) (D n) j) -
      a s ^ 2 * (((j:ℝ)-i) * δ)^3 / 12 else 0
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    by_cases h : i < j ∧ j ≤ L
    · simp only [u, ite_eq_left h]
      exact (hb s).bias hD.cont (hd s) hD3 h.1 h.2
    · simp only [u, ite_eq_right h]; exact tendsto_const_nhds
  let sub (s : Fin N) (ξ : EuclideanSpace ℝ (Fin N × Fin L)) :
    EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 fun l => ξ (s, l)
  have hsub (s : Fin N) : Continuous (sub s) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => by fun_prop)
  let Φ (q : EuclideanSpace ℝ (Fin N × Fin L) × (Fin N → ℕ → ℕ → ℝ)) (s : Fin N) (i j : ℕ) : ℝ :=
    vecCost (a s) δ (sub s q.1) i j + q.2 s i j
  have hΦ : Continuous Φ := continuous_pi fun s => continuous_pi fun i => continuous_pi fun j =>
    ((vecCost_continuous _ _ i j).comp ((hsub s).comp continuous_fst)).add (by fun_prop)
  have key := open_lower hμν hu (hU.preimage hΦ)
  have m1 (v : Fin N → ℕ → ℕ → ℝ) :
      MeasurableSet {ξ : EuclideanSpace ℝ (Fin N × Fin L) | (ξ, v) ∈ Φ ⁻¹' U} :=
    ((hU.preimage hΦ).preimage (Continuous.prodMk_left v)).measurableSet
  have e1 : (ν : Measure _) {ξ | (ξ, 0) ∈ Φ ⁻¹' U} =
      gaussLaw {ξ | winModel f x a δ L ξ ∈ U} := by
    change gaussLaw.map _ _ = _
    rw [Measure.map_apply (famLimit_measurable _ _) (m1 0)]
    congr 1
    ext ξ
    have h1 (s : Fin N) (i j : ℕ) (hij : i < j) (hj : j ≤ L) :
        Φ (famLimit (fun p : Fin N × Fin L => f (x p.1)) e ξ, 0) s i j =
          winModel f x a δ L ξ s i j := by
      have : sub s (famLimit (fun p : Fin N × Fin L => f (x p.1)) e ξ) =
        limitVec (f (x s)) L fun l => ξ (L*s + l) := rfl
      simp only [Φ, this, Pi.zero_apply, add_zero]
      exact vecCost_limit _ _ (hD.nonneg _) _ hj
    exact ⟨hL _ _ h1, hL _ _ fun s i j a b => (h1 s i j a b).symm⟩
  have e2 : ∀ᶠ n in atTop, (μ n : Measure _) {ξ | (ξ, u n) ∈ Φ ⁻¹' U} =
      iidLaw (densLaw f) n {X | winCost f (G n) o x X ∈ U} := by
    filter_upwards [hD0, eventually_gt_atTop 0] with n h1 hn
    change (iidLaw (densLaw f) n).map _ _ = _
    rw [Measure.map_apply (famVec_measurable _ _ _) (m1 _)]
    congr 1
    ext X
    have h2 (s : Fin N) (i j : ℕ) (hij : i < j) (hj : j ≤ L) :
        Φ (famVec f (ap n) (D n) X, u n) s i j = winCost f (G n) o x X s i j := by
      have h3 : sub s (famVec f (ap n) (D n) X) =
        famVec f (fun l : Fin L => pt (z s n) (D n) l) (D n) X := rfl
      have h4 := cellCost_eq hD.cont X hn (z s n) h1 (a s) δ hij hj
      simp only [Φ, h3, u, ite_eq_left (show i < j ∧ j ≤ L from ⟨hij, hj⟩), ← h4]
      exact add_sub_cancel _ _
    exact ⟨hL _ _ h2, hL _ _ fun s i j a b => (h2 s i j a b).symm⟩
  rw [e1] at key
  rcases le_or_gt (gaussLaw.real {ξ | winModel f x a δ L ξ ∈ U}) (ε/2) with h0 | h0
  · filter_upwards with n
    exact lt_of_lt_of_le (by linarith) measureReal_nonneg
  have h1 : ENNReal.ofReal (gaussLaw.real {ξ | winModel f x a δ L ξ ∈ U} - ε/2) <
      liminf (fun n => (μ n : Measure _) {ξ | (ξ, u n) ∈ Φ ⁻¹' U}) atTop := by
    refine lt_of_lt_of_le ?_ key
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)]
    exact sub_lt_self _ (half_pos hε)
  filter_upwards [eventually_lt_of_lt_liminf h1, e2] with n h2 h3
  rw [h3, ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)] at h2
  exact lt_trans (by linarith) h2

end OracleCount.GridGeneral
