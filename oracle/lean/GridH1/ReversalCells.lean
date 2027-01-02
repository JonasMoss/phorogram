module

public import GridH1.RunCount
public import GridH1.RunVisits

/-! Group whole bins in a dyadic cell by the variation lost to reversals.
A bin crossing the right boundary gets a separate label. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {f g : ℝ → ℝ} {n G m N i j : ℕ} {X : Fin n → ℝ} {P : Bins}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {A B a w η l r x y : ℝ} {O : Set ℝ}

def reversal (f g : ℝ → ℝ) (l r : ℝ) :=
  (∫ z in l..r, |g z|) - |f r - f l|

theorem reversal_nonneg (hf : Dens f g) (hlr : l ≤ r) : 0 ≤ reversal f g l r := by
  unfold reversal
  rw [hf.ftc]
  exact sub_nonneg.mpr (intervalIntegral.abs_integral_le_integral_abs hlr)

/-- A common floor bounds the reversal on the intervening span. -/
theorem reversal_bucket (hf : Dens f g) (hη : 0 < η) (hl : l ≤ x)
    (same : ⌊reversal f g l x / η⌋₊ = ⌊reversal f g l y / η⌋₊) :
    reversal f g x y < η := by
  have hx := Nat.floor_le (div_nonneg (reversal_nonneg hf hl) hη.le)
  have hy := Nat.lt_floor_add_one (reversal f g l y / η)
  rw [← same] at hy
  have h : reversal f g l y < reversal f g l x + η := by
    rw [← div_lt_div_iff_of_pos_right hη,add_div,div_self hη.ne']
    linarith
  unfold reversal at *
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.int l x).abs (hf.int x y).abs] at h
  linarith only [h,abs_sub_le (f y) (f x) (f l)]

/-- The near certificate of just one selected site controls variation
on the span of all the complete bins under consideration. -/
theorem calm_variation (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hl : A ≤ l) (hlr : l ≤ r) (hr : r ≤ B)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc A B) (ho : y ∉ O) (hw : |y-x| ≤ w) :
    (∫ z in l..r, |g z|) ≤ |a| *((r-l)+(r-l+w)/8) := by
  have h := intervalIntegral.integral_mono_on hlr (hf.int l r).abs
    ((hf.dev_int a l r).add (intervalIntegrable_const (c := |a|))) (fun z _ => by
      simpa using abs_sub_le (g z) a 0)
  rw [intervalIntegral.integral_add (hf.dev_int a l r) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at h
  have d := (intervalIntegral.integral_mono_interval (min_le_left l y) hlr (le_max_left r y)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.dev_int a _ _)).trans
      (calm y ho _ _ (le_min hl hy.1) (min_le_right _ _) (le_max_right _ _) (max_le hr hy.2))
  have len : max r y - min l y ≤ r-l+w := by
    have := abs_le.mp hw
    rcases hx with ⟨h1,h2⟩
    rcases le_total y l with h3|h3
    · rw [min_eq_right h3,max_eq_left (h3.trans hlr)]
      linarith
    rw [min_eq_left h3,sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  linarith only [h,d,mul_le_mul_of_nonneg_left len (abs_nonneg a)]

def knotCell (G N : ℕ) (s : ℕ → ℕ) (i : ℕ) := cellOf N ((s i:ℝ)/G)

def runLabel (f g : ℝ → ℝ) (G N : ℕ) (s : ℕ → ℕ) (u : ℕ → ℝ) (η : ℝ) (i : ℕ) : ℕ :=
  let z := knotCell G N s i
  Nat.pair z (if (s (i+1):ℝ)/G ≤ right N z then
    ⌊reversal f g (left N z) (u i) / η⌋₊ + 1 else 0)

def cellSlots (f g : ℝ → ℝ) (N : ℕ) (η : ℝ) (z : ℕ) : ℕ :=
  2 + ⌊reversal f g (left N z) (right N z) / η⌋₊

def patchCells (P : Bins) (N : ℕ) (A B : ℝ) :=
  ((posKnots P).image (cellOf N)).filter fun z =>
    A - width N ≤ left N z ∧ right N z ≤ B + width N

def runSlots (f g : ℝ → ℝ) (P : Bins) (N : ℕ) (η A B : ℝ) : Finset ℕ :=
  (patchCells P N A B).biUnion fun z =>
    (Finset.range (cellSlots f g N η z)).image (Nat.pair z)

theorem runSlots_card :
    (runSlots f g P N η A B).card ≤
      ∑ z ∈ patchCells P N A B, cellSlots f g N η z := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => ?_)
  exact Finset.card_image_le.trans (Finset.card_range _).le

theorem runLabel_mem (p : RunPoints f G m s u) (seq : GridSeq P G m s) (hf : Dens f g) (hη : 0 < η)
    (hi : i < m) (hp : 0 < (s i:ℝ)/G) (hloc : (s i:ℝ)/G ∈ Icc A B) :
    runLabel f g G N s u η i ∈ runSlots f g P N η A B := by
  have hz : knotCell G N s i ∈ (posKnots P).image (cellOf N) :=
    Finset.mem_image_of_mem _ (Finset.mem_image.mpr
      ⟨_,Finset.mem_filter.mpr ⟨seq.mem i hi,hp⟩,rfl⟩)
  have mem : (s i:ℝ)/G ∈ Ioc (left N (knotCell G N s i)) (right N (knotCell G N s i)) :=
    cellOf_mem hp
  have inside : knotCell G N s i ∈ patchCells P N A B := by
    refine Finset.mem_filter.mpr ⟨hz,?_⟩
    have len := right_sub_left N (knotCell G N s i)
    constructor <;> linarith [mem.1,mem.2,hloc.1,hloc.2]
  refine Finset.mem_biUnion.mpr ⟨_,inside,Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr ?_,rfl⟩⟩
  unfold cellSlots
  split
  · next h =>
    have h1 := Nat.floor_mono (div_le_div_of_nonneg_right
      (reversal_mono hf (le_refl (left N (knotCell G N s i))) ((p i hi).1.2.le.trans h)) hη.le)
    unfold reversal
    omega
  · omega

/-- Distinct bins with a common label are both complete. Their span
has length at most one cell, even if intervening bins are unselected. -/
theorem label_span (p : RunPoints f G m s u) (seq : GridSeq P G m s)
    (hf : Dens f g) (hη : 0 < η) (hij : i < j) (hj : j < m)
    (hi0 : 0 < (s i:ℝ)/G) (hj0 : 0 < (s j:ℝ)/G)
    (same : runLabel f g G N s u η i = runLabel f g G N s u η j) :
    (s (j+1):ℝ)/G - (s i:ℝ)/G ≤ width N ∧ reversal f g (u i) (u j) < η := by
  have hi : (s i:ℝ)/G ∈ Ioc (left N (knotCell G N s i)) (right N (knotCell G N s i)) :=
    cellOf_mem hi0
  have hmem : (s j:ℝ)/G ∈ Ioc (left N (knotCell G N s j)) (right N (knotCell G N s j)) :=
    cellOf_mem hj0
  unfold runLabel at same
  obtain ⟨eq,lab⟩ := Nat.pair_eq_pair.mp same
  rw [← eq] at lab hmem
  have h1 := (grid_le G (seq.le_of_le (show i+1 ≤ j from hij) hj.le)).trans hmem.2
  rw [ite_eq_left h1] at lab
  split at lab
  · next h =>
    refine ⟨?_,reversal_bucket hf hη (hi.1.trans (p i (hij.trans hj)).1.1).le
      (Nat.add_right_cancel lab)⟩
    exact (sub_le_sub h hi.1.le).trans_eq (right_sub_left _ _)
  · omega

end OracleCount.GridH1
