module
public import HaarRisk.ShiftBins
import Mathlib.Tactic

/-! The Haar expansion on a shifted dyadic grid with an arbitrary finite set of kept
coefficients. Cells are cut at 0 and 1, and splits with an empty side are dropped. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot

variable {θ : ℝ} {n : ℕ}

/-- The two sides of a split. The label `none` splits [0,1) at the grid point θ mod 1.
The label (j,k) splits the cell (j,k) at its middle. Both are cut to [0,1). -/
def splitSides (θ : ℝ) : Option (ℕ × ℤ) → Set ℝ × Set ℝ
  | none => (Ico 0 (Int.fract θ), Ico (Int.fract θ) 1)
  | some (j,k) => (gridCell θ (j+1,2*k) ∩ Ico 0 1, gridCell θ (j+1,2*k+1) ∩ Ico 0 1)

/-- The normalized Haar function ψ of a split with sides L and R:
√(|L||R|/(|L|+|R|)) (1_L/|L| - 1_R/|R|). It is zero if a side is empty. -/
def haarFun (L R : Set ℝ) (x : ℝ) : ℝ :=
  √(volume.real L * volume.real R / (volume.real L + volume.real R)) *
    (L.indicator (fun _ => 1/volume.real L) x - R.indicator (fun _ => 1/volume.real R) x)

/-- The empirical coefficient of ψ, the average of ψ over the sample. -/
def empCoef (X : Fin n → ℝ) (ψ : ℝ → ℝ) : ℝ := (∑ i, ψ (X i)) / n

/-- Keep the empirical coefficients of the splits in S, drop the others. -/
def haarFit (θ : ℝ) (X : Fin n → ℝ) (S : Finset (Option (ℕ × ℤ))) (x : ℝ) : ℝ :=
  1 + ∑ c ∈ S, empCoef X (haarFun (splitSides θ c).1 (splitSides θ c).2) *
    haarFun (splitSides θ c).1 (splitSides θ c).2 x

private theorem side_measurable (θ : ℝ) (c : Option (ℕ × ℤ)) :
    MeasurableSet (splitSides θ c).1 ∧ MeasurableSet (splitSides θ c).2 := by
  cases c with
  | none => exact ⟨measurableSet_Ico, measurableSet_Ico⟩
  | some c => exact ⟨measurableSet_Ico.inter measurableSet_Ico,
      measurableSet_Ico.inter measurableSet_Ico⟩

/-- The mass of the set A is the same in both halves of [l,r). -/
private def Even (A : Set ℝ) (l r : ℝ) : Prop :=
  volume.real (A ∩ Ico l ((l+r)/2)) = volume.real (A ∩ Ico ((l+r)/2) r)

private theorem even_of {A : Set ℝ} {l r : ℝ} (hlr : l < r)
    (h : Ico l r ⊆ A ∨ Disjoint (Ico l r) A) : Even A l r := by
  have s1 : Ico l ((l+r)/2) ⊆ Ico l r := Ico_subset_Ico_right (by linarith)
  have s2 : Ico ((l+r)/2) r ⊆ Ico l r := Ico_subset_Ico_left (by linarith)
  unfold Even
  rcases h with h | h
  · rw [inter_eq_self_of_subset_right (s1.trans h), inter_eq_self_of_subset_right (s2.trans h),
      Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Ico_of_le (by linarith)]
    ring
  · rw [(h.symm.mono_right s1).inter_eq, (h.symm.mono_right s2).inter_eq]

private theorem haarFun_int {L R : Set ℝ} (hL : MeasurableSet L) (hR : MeasurableSet R)
    (l r : ℝ) : IntervalIntegrable (haarFun L R) volume l r := by
  have h (A : Set ℝ) (hA : MeasurableSet A) (c : ℝ) :
      IntervalIntegrable (A.indicator fun _ => c) volume l r := by
    rw [intervalIntegrable_iff, uIoc]
    exact (integrable_const c).indicator hA
  exact ((h L hL _).sub (h R hR _)).const_mul _

private theorem haarFun_coef {L R : Set ℝ} (hL : MeasurableSet L) (hR : MeasurableSet R)
    {l r : ℝ} (hlr : l < r) : haarCoef (haarFun L R) l r =
      √(volume.real L * volume.real R / (volume.real L + volume.real R)) *
        ((volume.real (L ∩ Ico l ((l+r)/2)) - volume.real (L ∩ Ico ((l+r)/2) r)) / volume.real L -
        (volume.real (R ∩ Ico l ((l+r)/2)) - volume.real (R ∩ Ico ((l+r)/2) r)) / volume.real R) := by
  have h (A : Set ℝ) (hA : MeasurableSet A) (c : ℝ) {u v : ℝ} (huv : u ≤ v) :
      IntervalIntegrable (A.indicator fun _ => c) volume u v ∧
      ∫ x in u..v, A.indicator (fun _ => c) x = volume.real (A ∩ Ico u v) * c := by
    constructor
    · rw [intervalIntegrable_iff, uIoc]
      exact (integrable_const c).indicator hA
    · have := step_integral (S := {()}) (P := fun _ => A) (h := fun _ => c) (fun _ _ => hA) huv
      simpa using this
  have e {u v : ℝ} (huv : u ≤ v) : ∫ x in u..v, haarFun L R x =
      √(volume.real L * volume.real R / (volume.real L + volume.real R)) *
        (volume.real (L ∩ Ico u v) * (1/volume.real L) -
          volume.real (R ∩ Ico u v) * (1/volume.real R)) := by
    unfold haarFun
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h L hL _ huv).1 (h R hR _ huv).1,
      (h L hL _ huv).2, (h R hR _ huv).2]
  unfold haarCoef
  rw [e (by linarith), e (by linarith)]
  ring

private theorem coef_even {L R : Set ℝ} (hL : MeasurableSet L) (hR : MeasurableSet R)
    {l r : ℝ} (hlr : l < r) (h1 : Even L l r) (h2 : Even R l r) :
    haarCoef (haarFun L R) l r = 0 := by
  rw [haarFun_coef hL hR hlr, h1, h2]; simp

private theorem coef_inside {L R : Set ℝ} (hL : MeasurableSet L) (hR : MeasurableSet R)
    {l r : ℝ} (hlr : l < r) (h : (L ⊆ Ico l ((l+r)/2) ∧ R ⊆ Ico l ((l+r)/2)) ∨
      (L ⊆ Ico ((l+r)/2) r ∧ R ⊆ Ico ((l+r)/2) r)) :
    haarCoef (haarFun L R) l r = 0 := by
  have hd : Disjoint (Ico l ((l+r)/2)) (Ico ((l+r)/2) r) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact absurd h1.2 (not_lt.mpr h2.1)
  rw [haarFun_coef hL hR hlr]
  by_cases hl : volume.real L = 0
  · simp [hl]
  by_cases hr : volume.real R = 0
  · simp [hr]
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [inter_eq_self_of_subset_left h1, inter_eq_self_of_subset_left h2,
      (hd.mono_left h1).inter_eq, (hd.mono_left h2).inter_eq]
    simp [hl, hr]
  · rw [inter_eq_self_of_subset_left h1, inter_eq_self_of_subset_left h2,
      (hd.symm.mono_left h1).inter_eq, (hd.symm.mono_left h2).inter_eq]
    simp [hl, hr]

private theorem side_mono {A C I : Set ℝ} (hI : I ⊆ Ico 0 1) (h : I ⊆ C ∨ Disjoint I C)
    (hA : A = C ∩ Ico 0 1) : I ⊆ A ∨ Disjoint I A := by
  subst hA
  exact h.imp (fun h => subset_inter h hI) fun h => h.mono_right inter_subset_left

private theorem other_coef {j : ℕ} {k : ℤ} {l r : ℝ} (hlr : l < r)
    (e : Ico l r = gridCell θ (j,k)) (e1 : Ico l ((l+r)/2) = gridCell θ (j+1,2*k))
    (e2 : Ico ((l+r)/2) r = gridCell θ (j+1,2*k+1)) (hI : Ico l r ⊆ Ico 0 1)
    {c : Option (ℕ × ℤ)} (hc : c ≠ some (j,k)) :
    haarCoef (haarFun (splitSides θ c).1 (splitSides θ c).2) l r = 0 := by
  obtain ⟨mL,mR⟩ := side_measurable θ c
  have even (h1 : Ico l r ⊆ (splitSides θ c).1 ∨ Disjoint (Ico l r) (splitSides θ c).1)
      (h2 : Ico l r ⊆ (splitSides θ c).2 ∨ Disjoint (Ico l r) (splitSides θ c).2) :=
    coef_even mL mR hlr (even_of hlr h1) (even_of hlr h2)
  match c with
  | none =>
    -- the cell lies on one side of the grid point θ mod 1
    have hx {x : ℝ} : x < Int.fract θ ↔ (x-θ)*2^j < ((-⌊θ⌋*2^j : ℤ):ℝ) := by
      have hp : (0:ℝ) < 2^j := by positivity
      push_cast
      rw [mul_lt_mul_iff_left₀ hp, Int.fract]
      constructor <;> intro h <;> linarith
    by_cases hk : k < -⌊θ⌋*2^j
    · have h (x) (hxI : x ∈ Ico l r) : x < Int.fract θ := by
        rw [hx]
        have h1 := hxI
        rw [e, mem_gridCell] at h1
        have : (k:ℝ)+1 ≤ ((-⌊θ⌋*2^j : ℤ):ℝ) := by exact_mod_cast hk
        linarith
      exact even (.inl fun x hxI => ⟨(hI hxI).1, h x hxI⟩)
        (.inr (Set.disjoint_left.mpr fun x hxI hx' => absurd (h x hxI) (not_lt.mpr hx'.1)))
    · have h (x) (hxI : x ∈ Ico l r) : Int.fract θ ≤ x := by
        rw [← not_lt, hx, not_lt]
        have h1 := hxI
        rw [e, mem_gridCell] at h1
        have : ((-⌊θ⌋*2^j : ℤ):ℝ) ≤ k := by exact_mod_cast not_lt.mp hk
        linarith
      exact even (.inr (Set.disjoint_left.mpr fun x hxI hx' => absurd hx'.2 (not_lt.mpr (h x hxI))))
        (.inl fun x hxI => ⟨h x hxI, (hI hxI).2⟩)
  | some (j',k') =>
    rcases lt_trichotomy j' j with h | h | h
    · exact even (side_mono hI (by rw [e]; exact cell_dich h) rfl)
        (side_mono hI (by rw [e]; exact cell_dich h) rfl)
    · subst h
      have hd : Disjoint (gridCell θ (j',k)) (gridCell θ (j',k')) := by
        rw [Set.disjoint_left]
        intro x h1 h2
        rw [mem_gridCell] at h1 h2
        have a1 : (k:ℝ) < k'+1 := by linarith
        have a2 : (k':ℝ) < k+1 := by linarith
        have a1' : k < k'+1 := by exact_mod_cast a1
        have a2' : k' < k+1 := by exact_mod_cast a2
        exact hc (by rw [show k' = k by omega])
      rw [cell_halves θ j' k', disjoint_union_right] at hd
      exact even (side_mono hI (by rw [e]; exact .inr hd.1) rfl)
        (side_mono hI (by rw [e]; exact .inr hd.2) rfl)
    · have hs : (splitSides θ (some (j',k'))).1 ⊆ gridCell θ (j',k') ∧
          (splitSides θ (some (j',k'))).2 ⊆ gridCell θ (j',k') := by
        rw [cell_halves θ j' k']
        exact ⟨inter_subset_left.trans subset_union_left, inter_subset_left.trans subset_union_right⟩
      rcases cell_nest (θ := θ) (k := k') (k' := k) h with h | h | h
      · exact coef_inside mL mR hlr (.inl (by rw [e1]; exact ⟨hs.1.trans h, hs.2.trans h⟩))
      · exact coef_inside mL mR hlr (.inr (by rw [e2]; exact ⟨hs.1.trans h, hs.2.trans h⟩))
      · exact even (.inr (by rw [e]; exact (h.mono_left hs.1).symm))
          (.inr (by rw [e]; exact (h.mono_left hs.2).symm))

private theorem same_coef {j : ℕ} {k : ℤ} {l r : ℝ} (hlr : l < r)
    (e1 : Ico l ((l+r)/2) = gridCell θ (j+1,2*k))
    (e2 : Ico ((l+r)/2) r = gridCell θ (j+1,2*k+1)) (hl : 0 ≤ l) (hr : r ≤ 1) (X : Fin n → ℝ) :
    empCoef X (haarFun (splitSides θ (some (j,k))).1 (splitSides θ (some (j,k))).2) *
      haarCoef (haarFun (splitSides θ (some (j,k))).1 (splitSides θ (some (j,k))).2) l r =
      sampleCoef X l r := by
  have eL : (splitSides θ (some (j,k))).1 = Ico l ((l+r)/2) := by
    rw [e1]; exact inter_eq_self_of_subset_left (e1 ▸ Ico_subset_Ico hl (by linarith))
  have eR : (splitSides θ (some (j,k))).2 = Ico ((l+r)/2) r := by
    rw [e2]; exact inter_eq_self_of_subset_left (e2 ▸ Ico_subset_Ico (by linarith) hr)
  have hd : Disjoint (Ico l ((l+r)/2)) (Ico ((l+r)/2) r) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact absurd h1.2 (not_lt.mpr h2.1)
  have hw : 0 < r-l := sub_pos.mpr hlr
  have v1 : volume.real (Ico l ((l+r)/2)) = (r-l)/2 := by
    rw [Real.volume_real_Ico_of_le (by linarith)]; ring
  have v2 : volume.real (Ico ((l+r)/2) r) = (r-l)/2 := by
    rw [Real.volume_real_Ico_of_le (by linarith)]; ring
  rw [eL, eR, haarFun_coef measurableSet_Ico measurableSet_Ico hlr, inter_self, inter_self,
    hd.inter_eq, hd.symm.inter_eq, v1, v2]
  have he : empCoef X (haarFun (Ico l ((l+r)/2)) (Ico ((l+r)/2) r)) =
      √((r-l)/2*((r-l)/2)/((r-l)/2+(r-l)/2)) * (2/(r-l) * sampleCoef X l r) := by
    unfold empCoef haarFun sampleCoef
    rw [v1, v2, ← Finset.mul_sum, mul_div_assoc, freq_Ico, freq_Ico]
    congr 1
    unfold freq
    rw [← sub_div, ← Finset.sum_sub_distrib, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [indicator, Pi.one_apply]
    split_ifs <;> field_simp <;> ring
  rw [he]
  have hs := Real.mul_self_sqrt (show 0 ≤ (r-l)/2*((r-l)/2)/((r-l)/2+(r-l)/2) by positivity)
  have : ∀ a b : ℝ, a*(2/(r-l)*b)*(a*((((r-l)/2-volume.real (∅:Set ℝ))/((r-l)/2)) -
      ((volume.real (∅:Set ℝ)-(r-l)/2)/((r-l)/2)))) = (a*a)*(4/(r-l))*b := by
    intro a b
    rw [measureReal_empty]
    field_simp
    ring
  rw [this, hs]
  field_simp
  ring

theorem haarFit_keepOrDrop (θ : ℝ) (X : Fin n → ℝ) (S : Finset (Option (ℕ × ℤ))) :
    KeepOrDrop θ X (haarFit θ X S) := by
  intro l r hc hl hr
  have hlr := hc.lt
  obtain ⟨j,k,e,e1,e2⟩ := hc.eq
  let ψ c := haarFun (splitSides θ c).1 (splitSides θ c).2
  have hi c (u v : ℝ) : IntervalIntegrable (fun x => empCoef X (ψ c) * ψ c x) volume u v :=
    (haarFun_int (side_measurable θ c).1 (side_measurable θ c).2 u v).const_mul _
  have hsum : haarCoef (haarFit θ X S) l r = ∑ c ∈ S, empCoef X (ψ c) * haarCoef (ψ c) l r := by
    have h (u v : ℝ) : ∫ x in u..v, haarFit θ X S x =
        (v-u) + ∑ c ∈ S, empCoef X (ψ c) * ∫ x in u..v, ψ c x := by
      unfold haarFit
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (by simpa [Finset.sum_fn] using IntervalIntegrable.sum S fun c _ => hi c u v),
        intervalIntegral.integral_finsetSum fun c _ => hi c u v, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      simp only [intervalIntegral.integral_const_mul]
    unfold haarCoef
    rw [h, h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsum]
  have h0 c (h : c ≠ some (j,k)) : empCoef X (ψ c) * haarCoef (ψ c) l r = 0 := by
    rw [show haarCoef (ψ c) l r = 0 from other_coef hlr e e1 e2 (Ico_subset_Ico hl hr) h, mul_zero]
  by_cases hS : some (j,k) ∈ S
  · right
    rw [Finset.sum_eq_single_of_mem _ hS fun c _ h => h0 c h]
    exact same_coef hlr e1 e2 hl hr X
  · left
    exact Finset.sum_eq_zero fun c hc' => h0 c fun h => hS (h ▸ hc')

theorem haarFit_memLp (θ : ℝ) (X : Fin n → ℝ) (S : Finset (Option (ℕ × ℤ))) :
    MemLp (haarFit θ X S) 2 (volume.restrict (Ioc 0 1)) := by
  refine (memLp_const 1).add (memLp_finsetSum _ fun c _ => ?_)
  obtain ⟨hL,hR⟩ := side_measurable θ c
  exact ((((memLp_const _).indicator hL.nullMeasurableSet).sub
    ((memLp_const _).indicator hR.nullMeasurableSet)).const_mul _).const_mul _

/-- Least squared error over all origins and all finite sets of kept Haar coefficients. -/
def bestHaarFit (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (θ : ℝ) (S : Finset (Option (ℕ × ℤ))), ENNReal.ofReal (sqDist (haarFit θ X S) f)

/-- **Haar series on the best shifted grid with the best set of kept coefficients.** -/
theorem haarFit_floor {f : ℝ → ℝ} (hf : H1Density f) :
    ENNReal.ofReal (haarK * J f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, bestHaarFit f X ∂sampleLaw f n) atTop :=
  shift_floor_mono hf fun _ X => le_iInf₂ fun θ S =>
    bestShift_le (haarFit_keepOrDrop θ X S) (haarFit_memLp θ X S)

end OracleCount.HaarRisk
