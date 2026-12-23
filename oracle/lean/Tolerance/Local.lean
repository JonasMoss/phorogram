module

public import Tolerance.Regions
public import Tolerance.Union
public import Tolerance.Gain
import Mathlib.Tactic

/-! # From the path to the windows of a partition

The gap at a mesh point is the path minus the fitted curve. So the windows of the stopping rule for
a level curve that is close to the fitted curve contain all observations with a small gap in good
cells (`near_count`). A window with the pattern, without a knot and with a fitted curve that moves
little, allows three new knots (`pattern_gain`). -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T lo hi l r η δ s : ℝ} {M N : ℕ}
  {x : ℕ → ℝ} {y z : ℝ}

/-- The centered fitted count. -/
def fitAt (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  n*((∫ z in (0:ℝ)..x, histogram X B z) - prim f x)

theorem fit_curve (hD : Dens f g) (hB : FreePartition B) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hx : y ∈ Icc (0:ℝ) 1) (hf : 0 < f y) :
    √(n:ℝ) * timeCurve f X B T (prim f y) = fitAt f X B y := by
  have h3 : 0 < √T := Real.sqrt_pos.mpr hT
  rw [fitAt, timeCurve, place_eq hD hB hx hf, sqrt_cube hT hn]
  field_simp
  rw [hn]; ring

/-- The number of observations before y is a count of times. -/
theorem left_count (hD : Dens f g) (hr : Reg f X) (hf : 0 < f y) :
    n*leftCDF X y = countIn (Ico 0 (prim f y)) (times f X) := by
  have h1 (i : Fin n) : prim f (X i) ∈ Ico 0 (prim f y) ↔ X i < y :=
    ⟨fun h => lt_of_not_ge fun hle => (hD.mono hle).not_gt h.2, fun h =>
      ⟨(hr.tmem i).1.le, hD.prim_lt h (.inr hf)⟩⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : countIn (Ico 0 (prim f y)) (times f X) = 0 :=
      Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [this]; simp
  · unfold leftCDF countIn times draw
    simp only [h1]
    push_cast
    field_simp

/-- The gap is the path minus the fitted curve. -/
theorem gap_path (hD : Dens f g) (hr : Reg f X) (hf : 0 < f y) :
    gap X B y = pathAt n (prim f y) (times f X) - fitAt f X B y := by
  rw [gap, pathAt, ← left_count hD hr hf, fitAt]; ring

theorem countIn_split (w : Batch) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    countIn (Ico a c) w = countIn (Ico a b) w + countIn (Ico b c) w := by
  unfold countIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.2 i < b
  · have h2 : w.2 i ∉ Ico b c := fun h => h.1.not_gt h1
    have h3 : w.2 i ∈ Ico a c ↔ w.2 i ∈ Ico a b :=
      ⟨fun h => ⟨h.1, h1⟩, fun h => ⟨h.1, h1.trans_le hbc⟩⟩
    by_cases h4 : w.2 i ∈ Ico a b <;> simp [h2, h3, h4]
  · have h2 : w.2 i ∉ Ico a b := fun h => h1 h.2
    have h3 : w.2 i ∈ Ico a c ↔ w.2 i ∈ Ico b c :=
      ⟨fun h => ⟨not_lt.mp h1, h.2⟩, fun h => ⟨hab.trans h.1, h.2⟩⟩
    by_cases h4 : w.2 i ∈ Ico b c <;> simp [h2, h3, h4]

theorem path_diff (n : ℕ) (w : Batch) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pathAt n b w - pathAt n a w = countIn (Ico a b) w - n*(b-a) := by
  rw [pathAt, pathAt, countIn_split w ha hab]; push_cast; ring

/-- Two observations in one fine cell are excluded. -/
def Spread (f : ℝ → ℝ) (X : Fin n → ℝ) (η : ℝ) : Prop :=
  ∀ i j, i ≠ j → η ≤ |prim f (X i) - prim f (X j)|

/-- The observations with a small gap in good cells are in the stopping windows. -/
theorem near_count (hD : Dens f g) (hr : Reg f X) (sp : Spot f lo hi l r)
    (k : Threshold.Cuts f l r η N x) (hη : 0 < η) (hM : 0 < M)
    (hnη : n*η ≤ 1) (hs : 4 ≤ s) (hsp : Spread f X η) {v : ℕ → ℝ}
    (hv : ∀ j < N, |fitAt f X B (x j) - v j| ≤ 3/2*s)
    (hfit : ∀ j < N, ∀ y ∈ Icc (x j) (x (j+1)), |fitAt f X B y - fitAt f X B (x j)| ≤ 1)
    {Good : ℕ → Prop} {S E : Set ℝ} (hE : Icc (x N) r ⊆ E)
    (hG : ∀ j < N, ∀ y ∈ Icc (x j) (x (j+1)), y ∈ S → y ∉ E → Good j) :
    Set.ncard {i | X i ∈ (S ∩ Icc l r) \ E ∧ |gap X B (X i)| ≤ s} ≤
      ∑ j ∈ winSet n (prim f l) η (3*s) Good M N v (times f X),
        countIn (Ico (meshPt (prim f l) η j) (meshPt (prim f l) η j + M*η)) (times f X) := by
  classical
  let A := winSet n (prim f l) η (3*s) Good M N v (times f X)
  let I (j : ℕ) : Set ℝ := Ico (meshPt (prim f l) η j) (meshPt (prim f l) η j + M*η)
  have hcard (j : ℕ) : countIn (I j) (times f X) =
      (Finset.univ.filter fun i => prim f (X i) ∈ I j).card := by
    unfold countIn times draw
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by congr
  have key : {i | X i ∈ (S ∩ Icc l r) \ E ∧ |gap X B (X i)| ≤ s} ⊆
      (A.biUnion fun j => Finset.univ.filter fun i => prim f (X i) ∈ I j : Finset (Fin n)) := by
    rintro i ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have p0 := hD.mono h2.1
    have p1 := hD.mono h2.2
    -- the cell of the observation
    obtain ⟨j, hj⟩ : ∃ j, j = ⌊(prim f (X i) - prim f l)/η⌋₊ := ⟨_, rfl⟩
    have e0 : 0 ≤ (prim f (X i) - prim f l)/η := div_nonneg (by linarith) hη.le
    have e1 : prim f l + j*η ≤ prim f (X i) := by
      have := Nat.floor_le e0
      rw [← hj, le_div_iff₀ hη] at this; linarith
    have e2 : prim f (X i) < prim f l + (j+1)*η := by
      have := Nat.lt_floor_add_one ((prim f (X i) - prim f l)/η)
      rw [← hj, div_lt_iff₀ hη] at this; linarith
    have hf := sp.fpos h2
    have hjN : j < N := by
      by_contra! hjN
      refine h3 (hE ⟨?_, h2.2⟩)
      by_contra! h5
      have h6 := (hD.lt_iff (sp.fpos (k.mem N le_rfl))).mpr h5
      rw [k.time N le_rfl] at h6
      have : (N:ℝ) ≤ j := by exact_mod_cast hjN
      nlinarith
    have t0 := k.time j hjN.le
    have t1 := k.time (j+1) hjN
    have c1 : X i ∈ Icc (x j) (x (j+1)) := by
      constructor
      · by_contra! h5
        have h6 := (hD.lt_iff (sp.fpos (k.mem j hjN.le))).mpr h5
        linarith
      · by_contra! h5
        have h6 := (hD.lt_iff hf).mpr h5
        rw [t1] at h6; push_cast at h6; linarith
    have hgood := hG j hjN _ c1 h1 h3
    -- the path at the left end of the cell
    have hl0 : 0 ≤ prim f l := by
      have := (hD.mono sp.left); rwa [prim_zero] at this
    have hm0 : 0 ≤ prim f l + j*η := by positivity
    have c2 : countIn (Ico (prim f l + j*η) (prim f (X i))) (times f X) = 0 := by
      unfold countIn times draw
      refine Finset.sum_eq_zero fun i' _ => ite_eq_right fun h5 => ?_
      have h5 : prim f (X i') ∈ Ico (prim f l + j*η) (prim f (X i)) := h5
      have h6 : i' ≠ i := fun h => by rw [h] at h5; exact lt_irrefl _ h5.2
      have h7 := hsp i' i h6
      rw [abs_of_nonpos (by linarith [h5.2])] at h7
      linarith [h5.1]
    have c3 := path_diff n (times f X) hm0 e1
    rw [c2, Nat.cast_zero] at c3
    have c4 : 0 ≤ (n:ℝ)*(prim f (X i) - (prim f l + j*η)) :=
      mul_nonneg (Nat.cast_nonneg n) (by linarith)
    have c5 : (n:ℝ)*(prim f (X i) - (prim f l + j*η)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)).trans hnη
    rw [gap_path hD hr hf] at h4
    have d1 := abs_le.mp h4
    have d2 := abs_le.mp (hv j hjN)
    have d3 := abs_le.mp (hfit j hjN _ c1)
    have hcl : Close n (prim f l) η (3*s) Good v j (times f X) := by
      refine ⟨hgood, ?_⟩
      unfold meshPt
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨a, ha, ha1, ha2⟩ := stops_cover (M := M) hM (k := N) (j := 0) hcl (Nat.zero_le _)
      (by omega)
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_, ?_⟩⟩)
    · refine le_trans (mesh_mono hη.le ha1) e1
    · rw [← mesh_add]
      refine lt_of_lt_of_le e2 (le_trans (le_of_eq ?_) (mesh_mono hη.le (show j+1 ≤ a+M by omega)))
      unfold meshPt; push_cast; ring
  calc _ ≤ (A.biUnion fun j => Finset.univ.filter fun i => prim f (X i) ∈ I j).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard key (Finset.finite_toSet _)
    _ ≤ ∑ j ∈ A, (Finset.univ.filter fun i => prim f (X i) ∈ I j).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl fun j _ => (hcard j).symm

end OracleCount.Tolerance
