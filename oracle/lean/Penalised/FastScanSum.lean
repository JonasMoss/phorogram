module
public import Penalised.FastScanTail
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Summing pinned scan probabilities over a trimmed side. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSum
open MeasureTheory ProbabilityTheory Set Real ScanBlocks ScanTail ScanRadial
open ScanPin ScanBessel ScanLocal OracleCount.Penalised.Local

variable {A B T : ℝ}

theorem root_step (h : 1 ≤ A) : 1/(√A)^3 ≤ 6*(1/√A - 1/√(A+1)) := by
  have hp := zero_lt_one.trans_le h
  have h₁ := sqrt_pos.mpr hp
  have h₂ : 0 < √(A+1) := by positivity
  have he : √(A+1) ≤ 2*√A := by
    nlinarith [sq_sqrt hp.le,sq_sqrt (by positivity : 0 ≤ A+1)]
  have hf : √(A+1)*(√(A+1)+√A) ≤ 6*(√A)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right he h₁.le, sq_sqrt hp.le,
      sq_sqrt (by positivity : 0 ≤ A+1)]
  have hne : √(A+1)+√A ≠ 0 := by positivity
  have hg : 1/√A-1/√(A+1) = 1/(√A*√(A+1)*(√(A+1)+√A)) := by
    field_simp
    nlinarith [sq_sqrt hp.le,sq_sqrt (by positivity : 0 ≤ A+1)]
  rw [hg]
  field_simp
  nlinarith [sq_sqrt hp.le,sq_sqrt (by positivity : 0 ≤ A+1)]

def pot (T u : ℝ) := 6*(1/√(T-u+1) - 1/√u)

theorem decay (ha : 1 ≤ A) (hb : 1 ≤ T-A) :
    1/(√(min A (T-A)))^3 ≤ pot T (A+1) - pot T A := by
  have h : 1/(√(min A (T-A)))^3 ≤ 1/(√A)^3 + 1/(√(T-A))^3 := by
    rcases le_total A (T-A) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  refine h.trans ((add_le_add (root_step ha) (root_step hb)).trans_eq ?_)
  unfold pot
  rw [show T-(A+1)+1 = T-A by ring]
  ring

theorem sum_decay (ha : 1 ≤ A) (hb : 1 ≤ B) {N : ℕ} (hn : A+N ≤ T-B+1) :
    (∑ i ∈ Finset.range N, 1/(√(min (A+i) (T-(A+i))))^3) ≤
      6*(1/√A+1/√B) := by
  let f := fun i : ℕ => pot T (A+i)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (f (i+1) - f i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have he : (i:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
      simp only [f,Nat.cast_add,Nat.cast_one,← add_assoc]
      exact decay (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)
    _ ≤ _ := by
      rw [Finset.sum_range_sub]
      have h := one_div_le_one_div_of_le (sqrt_pos.mpr (zero_lt_one.trans_le hb))
        (sqrt_le_sqrt (show B ≤ T-(A+N)+1 by linarith))
      simp only [f,pot,Nat.cast_zero,add_zero]
      linarith [show 0 ≤ 1/√(T-A+1) by positivity,show 0 ≤ 1/√(A+N) by positivity]

def orient (forward : Bool) (u : ℝ) := if forward then u else -u

def start (forward : Bool) (z L j : ℝ) :=
  if forward then z+j/L else z-(j+1)/L

def atTime (forward : Bool) (j t : ℝ) := if forward then j+t else j+(1-t)

def unitPath (forward : Bool) (c T j : ℝ) (v : Triple) (X : Paths) : Local.Path :=
  ⟨fun t => c * ray X (ScanPin.slope T v X) (atTime forward j t),by
    cases forward <;> simp only [atTime, Bool.false_eq_true, ↓reduceIte]
    all_goals unfold ray radius ScanRadial.sq sample incr; fun_prop⟩

theorem path_meas (forward : Bool) (c T j : ℝ) (v : Triple) :
    Measurable (unitPath forward c T j v) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [unitPath,ContinuousMap.coe_mk]
  unfold ray radius ScanRadial.sq ScanPin.slope sample incr
  apply Continuous.measurable
  fun_prop

/-- The start coordinate u measures scaled distance outwards from z. -/
def side (forward : Bool) (L x z c T : ℝ) (v : Triple) (A B : ℝ) :
    Set (Paths × Local.Path) :=
  {p | ∃ u ∈ Icc A (T-B), ∃ d ∈ Icc (width L) (1/L^6),
    let a := z + orient forward u/L
    threshold L x (c * ray p.1 (ScanPin.slope T v p.1) u) <
      (p.2 (a+d) - p.2 a)^2/d}

def unit (forward : Bool) (L x z c T : ℝ) (v : Triple) (j : ℝ) :=
  joint L x (start forward z L j) 1 (unitPath forward c T j v)

theorem unit_hit (forward : Bool) (z L j u : ℝ) (hu : u ∈ Icc j (j+1)) :
    ∃ t ∈ Icc (0:ℝ) 1, atTime forward j t = u ∧
      start forward z L j + t/L = z + orient forward u/L := by
  cases forward
  · refine ⟨j+1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
    simp [start,atTime,orient]
    constructor <;> ring
  refine ⟨u-j,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
  simp [start,atTime,orient]
  ring


variable {L x z k c : ℝ} {v : Triple}

theorem unit_bound (h : Ready L x) (forward : Bool) {j : ℝ}
    (hs : 0 ≤ start forward z L j) (hj : 0 < j) (hd : 2 ≤ T-j)
    (hk : 0 < k) (hc : 12*k ≤ c) (hv : ‖v‖ ≤ T-j) :
    (law.prod wiener).real (unit forward L x z c T v j) ≤
      factor k * rare x / (√(min j (T-j)))^3 := by
  have hi : HasLaw (id : Paths → Paths) law law := ⟨measurable_id.aemeasurable,Measure.map_id⟩
  refine pinned_unit h hs hj hd hk hc hv hi (path_meas ..) ?_
  intro X t ht
  rw [add_sub_cancel]
  cases forward
  · exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,le_rfl⟩
  exact ⟨t,ht,le_rfl⟩

theorem cover (forward : Bool) :
    side forward L x z c T v A B ⊆
      ⋃ i ∈ Finset.range (⌊T-B-A⌋₊+1), unit forward L x z c T v (A+i) := by
  rintro p ⟨u,hu,d,hd,he⟩
  let i := ⌊u-A⌋₊
  have hi : i ∈ Finset.range (⌊T-B-A⌋₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hu.2])))
  have hu' : u ∈ Icc (A+i) (A+i+1) := by
    dsimp only [i]
    exact ⟨by linarith [Nat.floor_le (sub_nonneg.mpr hu.1)],by linarith [Nat.lt_floor_add_one (u-A)]⟩
  obtain ⟨t,ht,h₁,h₂⟩ := unit_hit forward z L _ _ hu'
  refine mem_iUnion₂.mpr ⟨i,hi,t,ht,d,hd,?_⟩
  simp only [unitPath,ContinuousMap.coe_mk,h₁,h₂]
  exact he

theorem away (h : Ready L x) (forward : Bool)
    (hs : ∀ j ∈ Icc A (T-B), 0 ≤ start forward z L j)
    (ha : 1 ≤ A) (hb : 2 ≤ B) (hk : 0 < k) (hc : 12*k ≤ c) (hv : ‖v‖ ≤ B) :
    (law.prod wiener).real (side forward L x z c T v A B) ≤
      factor k * rare x * (6*(1/√A + 1/√B)) := by
  have hp := mul_pos (factor_pos hk) (show 0 < rare x from exp_pos _)
  by_cases hab : A ≤ T-B
  · let N := ⌊T-B-A⌋₊ + 1
    have hn : A+N ≤ T-B+1 := by
      simp only [N,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (sub_nonneg.mpr hab)]
    refine (measureReal_mono (cover forward) (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le (Finset.range N)
        (fun i => unit forward L x z c T v (A+i))).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_decay ha (by linarith : 1 ≤ B) hn) hp.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have he : (i:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
    have hi' : A+i ∈ Icc A (T-B) := ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
    rw [mul_one_div]
    exact unit_bound h forward (hs _ hi') (by linarith [hi'.1]) (by linarith)
      hk hc (by linarith)
  have he : side forward L x z c T v A B = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro p ⟨u,hu,_⟩
    exact hab (hu.1.trans hu.2)
  rw [he,measureReal_empty]
  exact mul_nonneg hp.le (by positivity)


theorem side_meas (forward : Bool) (L x z c T : ℝ) (v : Triple) (A B : ℝ) :
    MeasurableSet (side forward L x z c T v A B) := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro p ⟨u,hu,d,hd,he⟩
  let a := z + orient forward u/L
  exact ⟨{p : Paths × Local.Path | threshold L x (c*ray p.1 (ScanPin.slope T v p.1) u) <
      (p.2 (a+d) - p.2 a)^2/d},fun p hp => ⟨u,hu,d,hd,hp⟩,
    isOpen_lt (by unfold threshold ray radius ScanRadial.sq ScanPin.slope sample incr; fun_prop)
      (by fun_prop),he⟩

end OracleCount.Penalised.Extreme.Fast.ScanSum
