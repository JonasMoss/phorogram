module
public import HistogramAIC.LikelihoodCellSchedule
public import HistogramAIC.LikelihoodInsertion
import Mathlib.Tactic

/-! Boundary exceptions for the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid MeasureTheory Broad

variable {n E D : ℕ} {u x : ℝ}

def strip (x u : ℝ) := Ioc (max 0 (x-u)) (min 1 (x+u))

theorem strip_bound (x : ℝ) (hu : 0 ≤ u) : linearLaw.real (strip x u) ≤ 4*u := by
  let l := max 0 (x-u)
  let r := min 1 (x+u)
  change linearLaw.real (Ioc l r) ≤ _
  by_cases h : l ≤ r
  · have hl : 0 ≤ l := le_max_left _ _
    have hr : r ≤ 1 := min_le_left _ _
    rw [affine_mass hl h hr]
    unfold density
    nlinarith [show x-u ≤ l from le_max_right _ _,show r ≤ x+u from min_le_right _ _]
  rw [Ioc_eq_empty_of_le (le_of_not_ge h),measureReal_empty]
  positivity

abbrev Index (n E : ℕ) := Fin (Pair.joins n+1) × Fin (pieces n E)

def boundary (n E : ℕ) (u : ℝ) :=
  ⋃ p : Index n E, strip (lower E p.1 p.2) u ∪ strip (upper E p.1 p.2) u

theorem boundary_meas (n E : ℕ) (u : ℝ) : MeasurableSet (boundary n E u) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioc.union measurableSet_Ioc

theorem Scale.cells (h : Scale n E) : (Fintype.card (Index n E):ℝ) ≤ n / size n E := by
  have hn := h.base.pos
  have hb := (Sizes.length_mem n).1
  have hs := h.size_pos
  simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have ht : (pieces n E:ℝ) ≤ n*Broad.block n/size n E := Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (Pair.joins n:ℝ)+1)).trans_eq ?_
  unfold Broad.block Pair.width
  field_simp

theorem Scale.boundary_mass (h : Scale n E) (hu : 0 ≤ u) :
    linearLaw.real (boundary n E u) ≤ n / size n E * (8*u) := by
  let B := fun p : Index n E => strip (lower E p.1 p.2) u ∪ strip (upper E p.1 p.2) u
  have he : boundary n E u = ⋃ p ∈ Finset.univ, B p := by simp [boundary,B]
  rw [he]
  apply (measureReal_biUnion_finset_le _ B).trans
  calc
    _ ≤ ∑ _p : Index n E, 8*u := by
      apply Finset.sum_le_sum
      intro p _
      apply (measureReal_union_le _ _).trans
      linarith [strip_bound (lower E p.1 p.2) hu,strip_bound (upper E p.1 p.2) hu]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      exact mul_le_mul_of_nonneg_right h.cells (by positivity)


def collar (n E D : ℕ) := boundary n E (10*size n (D+4)/n)
def price (n C : ℕ) := Pair.center n - C*log (log n)
def bad (n E D C : ℕ) :=
  Insert.pairs n (collar n E D) ⌊size n (D+2)⌋₊ (size n (D+2)) (price n C)

variable {C : ℕ}

theorem Scale.price_bound (h : Scale n E) (C : ℕ) :
    (n:ℝ)*exp (-price n C) ≤ scale n * log n * size n C := by
  have hn := h.base.pos
  have hl : 1 ≤ log n := by linarith [h.base.logLarge]
  have hp : 0 < log n := by linarith
  have hf : 0 < factor n := by unfold factor; positivity
  have hu : factor n ≤ log n := by
    unfold factor
    exact (Real.rpow_le_self_of_one_le (by linarith [h.base.logLarge]) (by norm_num)).trans
      (by linarith)
  rw [show -price n C = -Pair.center n + C*log (log n) by unfold price; ring,
    exp_add,exp_natCast_mul,exp_log hp,← mul_assoc,Pair.root_exp (by exact_mod_cast hn)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp.le _)
  unfold scale
  rw [div_mul_eq_mul_div,le_div_iff₀ hf]
  exact mul_le_mul_of_nonneg_left hu (by unfold root; positivity)



theorem Scale.boundary_bound (h : Scale n E) {q : ℕ}
    (large : C + 5*D + 13 + q ≤ E) (t : ℝ) :
    t * (iid n).real {X | t ≤ bad n E D C X} ≤ ∫ X, bad n E D C X ∂iid n ∧
    (∫ X, bad n E D C X ∂iid n) ≤ 1280 * scale n / size n q := by
  have hn := h.base.pos
  have hl : 1 ≤ log n := by linarith [h.base.logLarge]
  have hp (k : ℕ) : 0 < size n k := pow_pos (by linarith : 0 < log n) _
  have hs : 0 ≤ scale n := by
    have : 0 < log n := by linarith
    unfold scale root factor
    positivity
  let M := size n (D+2)
  let U := size n (D+4)
  have hm : 1 ≤ M := one_le_pow₀ hl
  have hm' := hp (D+2)
  have hu := hp (D+4)
  have he := hp E
  have hk : (⌊M⌋₊:ℝ) ≤ M := Nat.floor_le hm'.le
  obtain ⟨a,b⟩ := Insert.pairs_bound n (boundary_meas n E (10*U/n)) hm hk (price n C) t
  refine ⟨a,b.trans ?_⟩
  have hb := h.boundary_mass (show 0 ≤ 10*U/n by unfold U; positivity)
  unfold Insert.cost
  calc
    _ ≤ (n:ℝ)^2 * (n / size n E * (8*(10*U/n)) * (2*(2*M/n)) *
        (M*(2*M)^2*exp (-price n C))) := by
      have : 0 < M := hm'
      gcongr
    _ = 1280 * (n*exp (-price n C)) * U * M^4 / size n E := by field_simp; ring
    _ ≤ 1280 * (scale n * log n * size n C) * U * M^4 / size n E := by
      have : 0 < M := hm'
      have : 0 < U := hu
      gcongr 1280 * ?_ * U * M^4 / size n E
      exact h.price_bound C
    _ ≤ _ := by
      rw [div_le_div_iff₀ he (hp q)]
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl large)
        (show 0 ≤ 1280*scale n by positivity)
      unfold U M size
      convert ht using 1
      rw [show C+5*D+13+q = 1+C+(D+4)+(D+2)*4+q by omega]
      simp only [pow_add,pow_mul,pow_one]
      ring


theorem Scale.locate (h : Scale n E) {i : Fin (Pair.joins n+1)}
    (hl : start i ≤ x) (hr : x < stop i) :
    ∃ j, lower E i j ≤ x ∧ x < upper E i j := by
  have hp : 0 < (pieces n E:ℝ) := by linarith [h.count]
  have hb := (Sizes.length_mem n).1
  have hs : 0 < step n E := div_pos hb hp
  have hw : stop i-start i = Broad.block n := Pair.block_width i
  have he : (pieces n E:ℝ)*step n E = Broad.block n := mul_div_cancel₀ _ hp.ne'
  let y := (x-start i)/step n E
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hs.le
  have hu : y < pieces n E := (div_lt_iff₀ hs).mpr (by linarith)
  have hj : ⌊y⌋₊ < pieces n E := by exact_mod_cast (Nat.floor_le hy).trans_lt hu
  refine ⟨⟨_,hj⟩,?_,?_⟩
  · change start i + (⌊y⌋₊:ℝ)*step n E ≤ x
    linarith [(le_div_iff₀ hs).mp (Nat.floor_le hy)]
  change x < start i + ((⌊y⌋₊:ℝ)+1)*step n E
  linarith [(div_lt_iff₀ hs).mp (Nat.lt_floor_add_one y)]

theorem Scale.interior (h : Scale n E) {i : Fin (Pair.joins n+1)} {y : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hl : start i ≤ x) (hr : x < stop i)
    (short : (n:ℝ)*(y-x) ≤ size n (D+4)/4) (out : x ∉ collar n E D) :
    ∃ j, 7*size n (D+4) ≤ n*(x-lower E i j) ∧ 7*size n (D+4) ≤ n*(upper E i j-y) := by
  obtain ⟨j,hj,hk⟩ := h.locate hl hr
  have hn := h.base.pos
  let U := size n (D+4)
  have hu : 0 < U := pow_pos (by linarith [h.base.logLarge] : 0 < log n) _
  let v := 10*U/n
  have hv : 0 < v := by unfold v; positivity
  have no : x ∉ strip (lower E i j) v ∪ strip (upper E i j) v :=
    fun ha => out (mem_iUnion.mpr ⟨(i,j),ha⟩)
  have a : v ≤ x-lower E i j := by
    by_contra! hh
    exact no (Or.inl ⟨max_lt hx.1 (by linarith),le_min hx.2.le (by linarith)⟩)
  have b : v ≤ upper E i j-x := by
    by_contra! hh
    exact no (Or.inr ⟨max_lt hx.1 (by linarith),le_min hx.2.le (by linarith)⟩)
  refine ⟨j,?_,?_⟩ <;> change 7*U ≤ _ <;>
    linarith [(div_le_iff₀ hn).mp a,(div_le_iff₀ hn).mp b,show (n:ℝ)*(y-x) ≤ U/4 from short]


theorem Scale.exceptions [NeZero n] (h : Scale n E) (hD : 1 ≤ D)
    {X : Sample n} (hx : Regular X) {i : Fin (Pair.joins n+1)}
    (w : Window X (start i) (stop i) (scanLevel n)) {a b : Fin n}
    (hl : start i ≤ X a) (hr : X b ≤ stop i) (e : Bin X (X a) (X b))
    (tiny : Rate.mass n (X a) (X b) ≤ size n D) (high : price n C ≤ excess X (X a) (X b)) :
    X ∈ Insert.witness a b (collar n E D) ⌊size n (D+2)⌋₊ (size n (D+2)) (price n C) ∨
    ∃ j, 7*size n (D+4) ≤ n*(X a-lower E i j) ∧ 7*size n (D+4) ≤ n*(upper E i j-X b) := by
  obtain ⟨hk,hw⟩ := h.small_pair hD w hl hr e tiny
  by_cases ht : X a ∈ collar n E D
  · exact Or.inl (Insert.mem_witness hx ht e (tiny.trans (pow_le_pow_right₀
      (by linarith [h.base.logLarge] : 1 ≤ log n) (by omega))) hk high)
  exact Or.inr (h.interior (hx.inside a) hl (e.lt.trans_le hr) hw ht)

theorem Scale.tail (h : Scale n E) (large : C + 5*D + 21 ≤ E) :
    (iid n).real {X | scale n / size n 4 ≤ bad n E D C X} ≤ 1280 / size n 4 := by
  have hl : 0 < log n := by linarith [h.base.logLarge]
  have hn := h.base.pos
  have hs : 0 < scale n := by unfold scale root factor; positivity
  have hp : 0 < size n 4 := pow_pos hl _
  obtain ⟨a,b⟩ := h.boundary_bound (C:=C) (D:=D) (q:=8) (by omega) (scale n / size n 4)
  apply le_of_mul_le_mul_left _ (div_pos hs hp)
  apply (a.trans b).trans_eq
  rw [show size n 8 = size n 4 * size n 4 by exact pow_add (log n) 4 4]
  ring

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
