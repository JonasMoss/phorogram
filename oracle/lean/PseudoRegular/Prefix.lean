module

public import Count.Bernstein
public import Count.Jump
public import Count.Limit
public import Count.Splitting
import Mathlib.Tactic

/-! A maximal inequality on a deterministic grid, with unequal Poisson rates. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

def residual (μ : Measure ℝ) (n : ℕ) (w : Batch) (a b : ℝ) :=
  (countIn (Ico a b) w : ℝ) - n * μ.real (Ico a b)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b c : ℝ}

theorem count_split (w : Batch) (hab : a ≤ b) (hbc : b ≤ c) :
    countIn (Ico a c) w = countIn (Ico a b) w + countIn (Ico b c) w := by
  unfold countIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_Ico]
  split_ifs <;> grind

theorem mass_split (μ : Measure ℝ) [IsProbabilityMeasure μ] (hab : a ≤ b) (hbc : b ≤ c) :
    μ.real (Ico a c) = μ.real (Ico a b) + μ.real (Ico b c) := by
  rw [← Ico_union_Ico_eq_Ico hab hbc,measureReal_union Ico_disjoint_Ico_same measurableSet_Ico]

theorem residual_split (n : ℕ) (w : Batch) (hab : a ≤ b) (hbc : b ≤ c) :
    residual μ n w a c = residual μ n w a b + residual μ n w b c := by
  unfold residual
  rw [count_split w hab hbc,mass_split μ hab hbc,Nat.cast_add]
  ring

theorem prefix_grid (n m : ℕ) {z : ℕ → ℝ} (hz : Monotone z) {v x : ℝ}
    (hv : 0 < v) (hx : 0 < x) (hm : n * μ.real (Ico (z 0) (z m)) ≤ v) :
    (poissonSample μ n).real {w | ∃ k ≤ m,
      boundary 1 v x ≤ |residual μ n w (z 0) (z k)|} ≤ 2 * exp (-x) := by
  let S (i : ℕ) := Ico (z i) (z (i+1))
  let X (i : ℕ) := countIn (S i)
  let r (i : ℕ) := (n:ℝ≥0) * (μ (S i)).toNNReal
  have hr (i) : (r i : ℝ) = n * μ.real (S i) := by
    simp only [r,NNReal.coe_mul,NNReal.coe_natCast]; rfl
  have hi : iIndepFun (fun i : Fin m => X i.val) (poissonSample μ n) := by
    apply countIn_independent μ n (S := fun i : Fin m => S i.val) (fun _ => measurableSet_Ico)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ico_disjoint_Ico.mpr ((min_le_left _ _).trans ((hz h).trans (le_max_right _ _)))
    · exact (Ico_disjoint_Ico.mpr ((min_le_left _ _).trans ((hz h).trans (le_max_right _ _)))).symm
  let p : Policy := fun _ _ => 1
  have hp := poisson_max_bernstein (r := r) (X := X) (a := p)
    (fun _ _ => measurable_countIn measurableSet_Ico)
    (fun _ _ => countIn_law μ n measurableSet_Ico) hi
    (fun _ _ _ => (abs_one : |(1:ℝ)| = 1).le) zero_le_one hv hx
  refine (measureReal_mono ?_).trans hp
  rintro w ⟨k,hk,hw⟩
  have hsum (j : ℕ) : compensated r p X j w = residual μ n w (z 0) (z j) ∧
      varianceSum r p X j w = n * μ.real (Ico (z 0) (z j)) := by
    induction j with
    | zero => simp [compensated,varianceSum,residual,countIn]
    | succ j ih =>
      unfold compensated varianceSum at *
      rw [Finset.sum_range_succ,Finset.sum_range_succ,ih.1,ih.2,hr,
        residual_split n w (hz (Nat.zero_le j)) (hz (Nat.le_succ j)),
        mass_split μ (hz (Nat.zero_le j)) (hz (Nat.le_succ j)),mul_add]
      simp [p,S,X,residual]
  refine ⟨k,hk,by rwa [(hsum k).1],?_⟩
  rw [(hsum k).2]
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (Ico_subset_Ico le_rfl (hz hk))) (Nat.cast_nonneg n)) hm


open Filter

def gridPoint (a b : ℝ) (m k : ℕ) := a + ((k:ℝ) / m) * (b-a)

theorem grid_mono (hab : a ≤ b) (m : ℕ) : Monotone (gridPoint a b m) := by
  intro i j hij
  unfold gridPoint
  have := sub_nonneg.mpr hab
  gcongr

@[simp] theorem grid_zero (a b : ℝ) (m : ℕ) : gridPoint a b m 0 = a := by
  simp [gridPoint]

theorem grid_end (a b : ℝ) {m : ℕ} (hm : 0 < m) : gridPoint a b m m = b := by
  simp [gridPoint,hm.ne']

/-- A strict crossing at any real endpoint is eventually detected on every fine grid. -/
theorem prefix_detect {n : ℕ} {w : Batch} {t u M : ℝ}
    (hm : ∀ l r, a ≤ l → l ≤ r → r ≤ b → μ.real (Ico l r) ≤ M*(r-l))
    (ht : t ∈ Ioc a b) (hu : u < |residual μ n w a t|) :
    ∀ᶠ m : ℕ in atTop, ∃ k ≤ m, u ≤ |residual μ n w a (gridPoint a b m k)| := by
  have hab := ht.1.trans_le ht.2
  have hd := sub_pos.mpr hab
  have hlim : Tendsto (fun m : ℕ => u + (n:ℝ)*(M*((b-a)/m))) atTop (nhds u) := by
    simpa using (tendsto_const_nhds (x := u)).add
      ((tendsto_const_nhds (x := b-a) |>.div_atTop tendsto_natCast_atTop_atTop).const_mul M
        |>.const_mul (n:ℝ))
  filter_upwards [eventually_gt_atTop 0,hlim.eventually_lt_const hu] with m hm' hgap
  let j := meshTag m ((t-a)/(b-a))
  obtain ⟨hj,hl,hr⟩ := meshTag_spec hm' (show (t-a)/(b-a) ∈ Ioc (0:ℝ) 1 from
    ⟨div_pos (sub_pos.mpr ht.1) hd,(div_le_one hd).mpr (by linarith [ht.2])⟩)
  let l := gridPoint a b m j
  let r := gridPoint a b m (j+1)
  have hlt : l ≤ t := by
    unfold l gridPoint j
    linarith [(lt_div_iff₀ hd).mp hl]
  have htr : t ≤ r := by
    unfold r gridPoint j
    push_cast
    linarith [(div_le_iff₀ hd).mp hr]
  have hal : a ≤ l := by simpa using grid_mono hab.le m (Nat.zero_le j)
  have hrb : r ≤ b := by simpa [grid_end a b hm'] using grid_mono hab.le m hj
  have hdiff : r-l = (b-a)/m := by unfold r l gridPoint; push_cast; ring
  have hmass := hm l r hal (hlt.trans htr) hrb
  rw [hdiff] at hmass
  have h1 := measureReal_mono (μ := μ) (Ico_subset_Ico (le_refl l) htr)
  have h2 := measureReal_mono (μ := μ) (Ico_subset_Ico hlt (le_refl r))
  rcases lt_abs.mp hgap with h | h
  · refine ⟨j+1,hj,le_trans ?_ (le_abs_self _)⟩
    change u ≤ residual μ n w a r
    rw [residual_split n w ht.1.le htr]
    unfold residual at *
    linarith only [h,mul_le_mul_of_nonneg_left (h2.trans hmass) (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) (countIn (Ico t r) w)]
  · refine ⟨j,hj.le,le_trans ?_ (neg_le_abs _)⟩
    change u ≤ -residual μ n w a l
    rw [residual_split n w hal hlt] at h
    unfold residual at *
    linarith only [h,mul_le_mul_of_nonneg_left (h1.trans hmass) (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) (countIn (Ico l t) w)]


/-- One probability bound for all real prefix lengths, with no mesh factor. -/
theorem prefix_real (n : ℕ) {v x M : ℝ} (hab : a ≤ b)
    (hm : ∀ l r, a ≤ l → l ≤ r → r ≤ b → μ.real (Ico l r) ≤ M*(r-l))
    (hv : 0 < v) (hx : 0 < x) (hμ : n * μ.real (Ico a b) ≤ v) :
    (poissonSample μ n).real {w | ∃ t ∈ Icc a b, boundary 1 v x <
      |residual μ n w a t|} ≤ 2 * exp (-x) := by
  let E (m : ℕ) := {w | ∃ k ≤ m, boundary 1 v x ≤ |residual μ n w a (gridPoint a b m k)|}
  have he (m : ℕ) : (poissonSample μ n).real (E m) ≤ 2 * exp (-x) := by
    by_cases hm' : 0 < m
    · have hb := prefix_grid n m (grid_mono hab m) hv hx
        (μ := μ) (by rwa [grid_zero,grid_end a b hm'])
      rwa [grid_zero] at hb
    · have hb := prefix_grid n m (grid_mono hab m) hv hx (μ := μ)
        (by simp [Nat.eq_zero_of_not_pos hm',hv.le])
      rwa [grid_zero] at hb
  refine measureReal_eventually_le E (by positivity) he (ae_of_all _ ?_)
  rintro w ⟨t,ht,hu⟩
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simp [residual,countIn] at hu
    unfold boundary at hu
    exact False.elim ((not_lt_of_ge (by positivity)) hu)
  · exact prefix_detect hm ⟨h,ht.2⟩ hu

end OracleCount.PseudoRegular
