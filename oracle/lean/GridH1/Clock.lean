module

public import GridH1.StepTotal
public import GridCounts.Walk

/-! # Cells of an increasing clock

`Clock τ n G c₁ c₂` says that the cells [τ a, τ b) have expected counts between c₁ and c₂ times
n(b-a)/G. For a density with values in [c₁, c₂] this holds for τ a = F(a/G). `dirCell` is a cell
counted from the grid point o, to the right or to the left. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

structure Clock (τ : ℕ → ℝ) (n G : ℕ) (c₁ c₂ : ℝ) : Prop where
  npos : 0 < n
  gpos : 0 < G
  pos : 0 < c₁
  mono : Monotone τ
  mem : ∀ a ≤ G, τ a ∈ Icc (0:ℝ) 1
  low : ∀ a b, a ≤ b → b ≤ G → c₁*((n:ℝ)/G*((b:ℝ)-a)) ≤ n*(τ b - τ a)
  high : ∀ a b, a ≤ b → b ≤ G → n*(τ b - τ a) ≤ c₂*((n:ℝ)/G*((b:ℝ)-a))

/-- The cells y, ..., y'-1 counted from the grid point o, to the right or to the left. -/
def dirCell (τ : ℕ → ℝ) (dir : Bool) (o y y' : ℕ) : Set ℝ :=
  if dir then Ico (τ (o+y)) (τ (o+y')) else Ico (τ (o-y')) (τ (o-y))

/-- The expected count in `dirCell`. -/
def dirRate (τ : ℕ → ℝ) (n : ℕ) (dir : Bool) (o y y' : ℕ) : ℝ :=
  if dir then n*(τ (o+y') - τ (o+y)) else n*(τ (o-y) - τ (o-y'))

/-- The first z cells from o in direction dir stay inside the grid. -/
def Inside (G : ℕ) (dir : Bool) (o z : ℕ) : Prop := if dir then o+z ≤ G else z ≤ o ∧ o ≤ G

variable {τ : ℕ → ℝ} {n G o y y' y'' z : ℕ} {dir : Bool} {c₁ c₂ : ℝ}

theorem dirCell_meas (τ : ℕ → ℝ) (dir : Bool) (o y y' : ℕ) :
    MeasurableSet (dirCell τ dir o y y') := by
  unfold dirCell; split <;> exact measurableSet_Ico

theorem ico_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (w : Batch) :
    countIn (Ico a c) w = countIn (Ico a b) w + countIn (Ico b c) w := by
  unfold countIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_Ico]
  split_ifs <;> grind

theorem dirCell_split (hτ : Monotone τ) (h1 : y ≤ y') (h2 : y' ≤ y'') (w : Batch) :
    countIn (dirCell τ dir o y y'') w =
      countIn (dirCell τ dir o y y') w + countIn (dirCell τ dir o y' y'') w := by
  cases dir
  · change countIn (Ico (τ (o-y'')) (τ (o-y))) w = countIn (Ico (τ (o-y')) (τ (o-y))) w +
      countIn (Ico (τ (o-y'')) (τ (o-y'))) w
    rw [ico_split (b := τ (o-y')) (hτ (by omega)) (hτ (by omega)), add_comm]
  · exact ico_split (hτ (by omega)) (hτ (by omega)) w

theorem dirCell_subset (hτ : Monotone τ) {t t' : ℕ} (h1 : y ≤ t) (h2 : t' ≤ y') :
    dirCell τ dir o t t' ⊆ dirCell τ dir o y y' := by
  cases dir
  · exact Ico_subset_Ico (hτ (by omega)) (hτ (by omega))
  · exact Ico_subset_Ico (hτ (by omega)) (hτ (by omega))

theorem dirCell_disjoint (hτ : Monotone τ) (h : y' ≤ y'') :
    Disjoint (dirCell τ dir o y y') (dirCell τ dir o y'' z) := by
  have key {a b c d : ℕ} (hbc : b ≤ c) : Disjoint (Ico (τ a) (τ b)) (Ico (τ c) (τ d)) :=
    disjoint_left.mpr fun _ hx hx' => (hx.2.trans_le (hτ hbc)).not_ge hx'.1
  cases dir
  · exact (key (by omega)).symm
  · exact key (by omega)

theorem dirRate_bounds (h : Clock τ n G c₁ c₂) (h1 : y ≤ y') (h2 : y' ≤ z)
    (hf : Inside G dir o z) :
    c₁*((n:ℝ)/G*((y':ℝ)-y)) ≤ dirRate τ n dir o y y' ∧
      dirRate τ n dir o y y' ≤ c₂*((n:ℝ)/G*((y':ℝ)-y)) := by
  cases dir
  · obtain ⟨h3, h4⟩ := hf
    have i1 := h.low (o-y') (o-y) (by omega) (by omega)
    have i2 := h.high (o-y') (o-y) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : y ≤ o), Nat.cast_sub (by omega : y' ≤ o),
      show (o:ℝ)-y-(o-y') = y'-y by ring] at i1 i2
    exact ⟨i1, i2⟩
  · have h3 : o+z ≤ G := hf
    have i1 := h.low (o+y) (o+y') (by omega) (by omega)
    have i2 := h.high (o+y) (o+y') (by omega) (by omega)
    push_cast at i1 i2
    rw [show (o:ℝ)+y'-(o+y) = y'-y by ring] at i1 i2
    exact ⟨i1, i2⟩

theorem ico_law (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ r : ℝ≥0, (r:ℝ) = n*(b-a) ∧ ∀ k : ℕ,
      (poissonSample uniformTime n).real {w | countIn (Ico a b) w = k} =
        (poissonMeasure r).real {k} := by
  refine ⟨(n:ℝ≥0)*(ENNReal.ofReal (b-a)).toNNReal, ?_, fun k => ?_⟩
  · rw [NNReal.coe_mul, NNReal.coe_natCast]
    congr 1
    exact Real.coe_toNNReal _ (sub_nonneg.mpr hab)
  · have hm : uniformTime (Ico a b) = ENNReal.ofReal (b-a) := by
      unfold uniformTime
      rw [measure_congr Ico_ae_eq_Ioc, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb), Real.volume_Ioc]
    have e : {w | countIn (Ico a b) w = k} = countIn (Ico a b) ⁻¹' {k} := rfl
    rw [measureReal_def, e, ← Measure.map_apply (measurable_countIn measurableSet_Ico)
      (measurableSet_singleton k), countIn_law uniformTime n measurableSet_Ico, hm]
    rfl

theorem dirCell_law (h : Clock τ n G c₁ c₂) (h1 : y ≤ y') (h2 : y' ≤ z) (hf : Inside G dir o z) :
    ∃ r : ℝ≥0, (r:ℝ) = dirRate τ n dir o y y' ∧ ∀ k : ℕ,
      (poissonSample uniformTime n).real {w | countIn (dirCell τ dir o y y') w = k} =
        (poissonMeasure r).real {k} := by
  cases dir
  · obtain ⟨h3, h4⟩ := hf
    exact ico_law n (h.mem _ (by omega)).1 (h.mono (by omega)) (h.mem _ (by omega)).2
  · have h3 : o+z ≤ G := hf
    exact ico_law n (h.mem _ (by omega)).1 (h.mono (by omega)) (h.mem _ (by omega)).2

/-- No count of a cell has probability above C/√(c₁ n (y'-y)/G). -/
theorem dirCell_atom : ∃ C : ℝ, 1 ≤ C ∧ ∀ {τ : ℕ → ℝ} {n G : ℕ} {c₁ c₂ : ℝ}, Clock τ n G c₁ c₂ →
    ∀ (dir : Bool) (o y y' z : ℕ), y < y' → y' ≤ z → Inside G dir o z → ∀ k : ℕ,
    (poissonSample uniformTime n).real {w | countIn (dirCell τ dir o y y') w = k} ≤
      C/(√c₁*(√((n:ℝ)/G)*√((y':ℝ)-y))) := by
  obtain ⟨C, hC, h⟩ := poisson_atom_sup
  refine ⟨C, hC, fun {τ n G c₁ c₂} hτ dir o y y' z h1 h2 hf k => ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast hτ.npos
  have hG : (0:ℝ) < G := by exact_mod_cast hτ.gpos
  have hy : (0:ℝ) < (y':ℝ)-y := sub_pos.mpr (by exact_mod_cast h1)
  have hc := hτ.pos
  obtain ⟨r, hr, hlaw⟩ := dirCell_law hτ h1.le h2 hf
  have hb := (dirRate_bounds hτ h1.le h2 hf).1
  rw [← hr] at hb
  have hr0 : 0 < r := by
    rw [← NNReal.coe_pos]; exact lt_of_lt_of_le (by positivity) hb
  rw [hlaw]
  refine (h r hr0 k).trans ?_
  rw [← sqrt_mul (by positivity), ← sqrt_mul hc.le]
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) (sqrt_le_sqrt hb)

/-- The clock of a density with values in [lam, hi] on [0,1]. -/
theorem gridClock {f g : ℝ → ℝ} {lam hi : ℝ} (hf : PosDens f g lam)
    (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi) (hn : 0 < n) (hG : 0 < G) :
    Clock (gridTime f G) n G lam hi := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  refine ⟨hn, hG, hf.pos, gridTime_mono hf.toDens G, fun a ha => gridTime_mem hf.toDens hG ha,
    fun a b hab hb => ?_, fun a b hab hb => ?_⟩
  · have := mul_le_mul_of_nonneg_left (hf.mass_ge (grid_le G hab)) hn'.le
    refine le_trans (le_of_eq ?_) this
    ring
  · have h0 : (0:ℝ) ≤ (a:ℝ)/G := by positivity
    have h1 : (b:ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb)
    have h2 : prim f ((b:ℝ)/G) - prim f ((a:ℝ)/G) ≤ hi*((b:ℝ)/G - (a:ℝ)/G) := by
      rw [prim_sub hf.cont]
      have := intervalIntegral.integral_mono_on (μ := volume) (grid_le G hab)
        (hf.cont.intervalIntegrable _ _) (intervalIntegrable_const (c := hi))
        (fun z hz => hhi z ⟨h0.trans hz.1, hz.2.trans h1⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    refine (mul_le_mul_of_nonneg_left h2 hn'.le).trans (le_of_eq ?_)
    ring

end OracleCount.GridH1
