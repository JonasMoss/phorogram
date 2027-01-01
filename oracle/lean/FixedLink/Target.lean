import FactorFour.LikeDefs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # The best partitions of a density: the common part

`gain φ f t` is Σ (width) φ(average of f) over the bins of t. A bin of width zero contributes zero.
The best partitions for least squares maximize it for φ(x) = x², and those for likelihood for
φ(x) = x log x. For any strictly convex φ and any density f in H¹[0,1] that is not constant,
all bins of a maximizer have positive width (`Target.wide`), neighbouring averages differ
(`Target.differ`), and f at a cut solves the equation of `Target.stationary`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot
variable {k : ℕ} {f φ : ℝ → ℝ} {t : Fin (k+1) → ℝ} {l x r : ℝ}

/-- The part of the bin [l,r]. Division by zero gives zero, so an empty bin has part zero. -/
def cell (φ f : ℝ → ℝ) (l r : ℝ) : ℝ := (r-l) * φ ((prim (ext f) r - prim (ext f) l)/(r-l))

/-- The sum over the bins. -/
def gain (φ f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : ℝ := ∑ i, width t i * φ (height f t i)

/-- The cuts t with 0 = t 0 ≤ t 1 ≤ … ≤ t k = 1 are best for f and φ. Bins may be empty. -/
structure Target (φ f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : Prop where
  mem : t ∈ Cuts k 0
  best : ∀ u ∈ Cuts k 0, gain φ f u ≤ gain φ f t

theorem mass_prim (h : H1Density f) (ht : t ∈ Cuts k 0) (i : Fin k) :
    mass f t i = prim (ext f) (t i.succ) - prim (ext f) (t i.castSucc) := by
  have hm := mono le_rfl ht (Fin.castSucc_le_succ i)
  rw [mass, prim_sub h.dens.cont]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hm] at hx
  exact (ext_eq ⟨(mem01 le_rfl ht _).1.trans hx.1, hx.2.trans (mem01 le_rfl ht _).2⟩).symm

theorem gain_cell (h : H1Density f) (ht : t ∈ Cuts k 0) :
    gain φ f t = ∑ i : Fin k, cell φ f (t i.castSucc) (t i.succ) :=
  Finset.sum_congr rfl fun i _ => by rw [height, mass_prim h ht]; rfl

theorem cell_self (φ f : ℝ → ℝ) (l : ℝ) : cell φ f l l = 0 := by simp [cell]

/-- The average of f over [l,r]. -/
def avg (f : ℝ → ℝ) (l r : ℝ) : ℝ := (prim (ext f) r - prim (ext f) l)/(r-l)

theorem avg_nonneg (h : H1Density f) (hlr : l ≤ r) : 0 ≤ avg f l r :=
  div_nonneg (sub_nonneg.2 (h.dens.mono hlr)) (sub_nonneg.2 hlr)

theorem avg_split (hlx : l < x) (hxr : x < r) :
    avg f l r = (x-l)/(r-l) * avg f l x + (r-x)/(r-l) * avg f x r := by
  have h1 := (sub_pos.2 hlx).ne'
  have h2 := (sub_pos.2 hxr).ne'
  have h3 := (sub_pos.2 (hlx.trans hxr)).ne'
  unfold avg; field_simp; ring

/-- Splitting a bin gains, unless the two averages agree. -/
theorem cell_split (hφ : StrictConvexOn ℝ (Ici 0) φ) (h : H1Density f) (hlx : l < x) (hxr : x < r) :
    (avg f l x = avg f x r → cell φ f l x + cell φ f x r = cell φ f l r) ∧
    (avg f l x ≠ avg f x r → cell φ f l r < cell φ f l x + cell φ f x r) := by
  have h1 := sub_pos.2 hlx
  have h2 := sub_pos.2 hxr
  have h3 := sub_pos.2 (hlx.trans hxr)
  have hs := avg_split (f := f) hlx hxr
  have e1 : (x-l)/(r-l) + (r-x)/(r-l) = 1 := by field_simp; ring
  change (_ → (x-l) * φ (avg f l x) + (r-x) * φ (avg f x r) = (r-l) * φ (avg f l r)) ∧
    (_ → (r-l) * φ (avg f l r) < (x-l) * φ (avg f l x) + (r-x) * φ (avg f x r))
  constructor
  · intro he
    rw [he, ← add_mul, e1, one_mul] at hs
    rw [hs, he]; ring
  · intro hne
    have := hφ.2 (avg_nonneg h hlx.le) (avg_nonneg h hxr.le) hne (div_pos h1 h3) (div_pos h2 h3) e1
    simp only [smul_eq_mul] at this
    rw [← hs] at this
    have h4 := mul_lt_mul_of_pos_left this h3
    refine h4.trans_eq ?_
    field_simp

/-- If no cut of [l,r] gains, f is constant on it. -/
theorem const_of_split (hφ : StrictConvexOn ℝ (Ici 0) φ) (h : H1Density f)
    (hs : ∀ x ∈ Icc l r, cell φ f l x + cell φ f x r ≤ cell φ f l r) :
    ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ext f x = ext f y := by
  intro x hx y hy
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hlr
  · rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
  have hc := h.dens.cont
  -- the distribution function is linear
  have hlin : ∀ z ∈ Ioo l r, prim (ext f) z = prim (ext f) l + avg f l r * (z-l) := by
    intro z hz
    have h1 := cell_split hφ h hz.1 hz.2
    have h2 : avg f l z = avg f z r := by
      by_contra hne
      exact absurd (hs z ⟨hz.1.le,hz.2.le⟩) (not_le.2 (h1.2 hne))
    have h3 := avg_split (f := f) hz.1 hz.2
    have h4 := sub_pos.2 hz.1
    have h5 := sub_pos.2 hlr
    rw [← h2, ← add_mul, ← add_div] at h3
    have e : (z-l + (r-z))/(r-l) = 1 := by rw [show z-l+(r-z) = r-l by ring, div_self h5.ne']
    rw [e, one_mul] at h3
    rw [h3, avg, div_mul_cancel₀ _ h4.ne']; ring
  have hin : ∀ z ∈ Ioo l r, ext f z = avg f l r := by
    intro z hz
    have h1 : HasDerivAt (prim (ext f)) (ext f z) z := prim_deriv hc z
    have h2 : HasDerivAt (fun z => prim (ext f) l + avg f l r * (z-l)) (avg f l r) z := by
      simpa using (((hasDerivAt_id' z).sub_const l).const_mul (avg f l r)).const_add (prim (ext f) l)
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with z' hz'
    exact hlin z' hz'
  have hcl : ∀ z ∈ Icc l r, ext f z = avg f l r := by
    intro z hz
    have h1 : IsClosed {z | ext f z = avg f l r} := isClosed_eq hc continuous_const
    have h2 : closure (Ioo l r) ⊆ {z | ext f z = avg f l r} := h1.closure_subset_iff.2 hin
    rw [closure_Ioo hlr.ne] at h2
    exact h2 hz
  rw [hcl x hx, hcl y hy]

/-- Move the cut between the bins i and i'. -/
theorem move (h : H1Density f) (ht : t ∈ Cuts k 0) {i i' : Fin k} (hi : i'.castSucc = i.succ)
    (hx : x ∈ Icc (t i.castSucc) (t i'.succ)) :
    Function.update t i.succ x ∈ Cuts k 0 ∧
    gain φ f (Function.update t i.succ x) + (cell φ f (t i.castSucc) (t i.succ) +
      cell φ f (t i.succ) (t i'.succ)) =
      gain φ f t + (cell φ f (t i.castSucc) x + cell φ f x (t i'.succ)) := by
  have hne : i ≠ i' := by
    rintro rfl
    exact absurd hi (Fin.castSucc_lt_succ (i := i)).ne
  have n1 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have n2 : i'.succ ≠ i.succ := fun h => hne (Fin.succ_injective _ h).symm
  have u1 : ∀ j, j ≠ i.succ → Function.update t i.succ x j = t j := fun j hj =>
    Function.update_of_ne hj _ _
  have us : Function.update t i.succ x i.succ = x := Function.update_self _ _ _
  have o1 (j : Fin k) (h1 : j ≠ i) : j.succ ≠ i.succ := fun h => h1 (Fin.succ_injective _ h)
  have o2 (j : Fin k) (h1 : j ≠ i') : j.castSucc ≠ i.succ := fun h =>
    h1 (Fin.castSucc_injective _ (h.trans hi.symm))
  have hm : Function.update t i.succ x ∈ Cuts k 0 := by
    refine ⟨?_, ?_, fun j => ?_⟩
    · rw [u1 _ (Fin.succ_ne_zero i).symm]; exact ht.1
    · rw [u1 _ (by rw [← hi]; exact (Fin.castSucc_lt_last i').ne')]; exact ht.2.1
    · by_cases h1 : j = i
      · subst h1; rw [us, u1 _ n1]; exact sub_nonneg.2 hx.1
      by_cases h2 : j = i'
      · subst h2; rw [u1 _ n2, hi, us]; exact sub_nonneg.2 hx.2
      · rw [u1 _ (o1 j h1), u1 _ (o2 j h2)]; exact ht.2.2 j
  refine ⟨hm, ?_⟩
  rw [gain_cell h hm, gain_cell h ht]
  have sp (g : Fin k → ℝ) : ∑ j, g j = g i + g i' + ∑ j ∈ (Finset.univ.erase i).erase i', g j := by
    have e1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
    have e2 := Finset.add_sum_erase (Finset.univ.erase i) g
      (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ i'⟩)
    linarith
  rw [sp, sp]
  have er : ∑ j ∈ (Finset.univ.erase i).erase i', cell φ f (Function.update t i.succ x j.castSucc)
      (Function.update t i.succ x j.succ) =
      ∑ j ∈ (Finset.univ.erase i).erase i', cell φ f (t j.castSucc) (t j.succ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2 : j ≠ i' := (Finset.mem_erase.mp hj).1
    have h1 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [u1 _ (o1 j h1), u1 _ (o2 j h2)]
  rw [er, u1 _ n1, us, u1 _ n2, hi, us]
  ring

namespace Target

/-- No position of the cut between two bins is better. -/
theorem local_max (hT : Target φ f t) (h : H1Density f) {i i' : Fin k} (hi : i'.castSucc = i.succ)
    (hx : x ∈ Icc (t i.castSucc) (t i'.succ)) :
    cell φ f (t i.castSucc) x + cell φ f x (t i'.succ) ≤
      cell φ f (t i.castSucc) (t i.succ) + cell φ f (t i.succ) (t i'.succ) := by
  obtain ⟨h1, h2⟩ := move (φ := φ) h hT.mem hi hx
  linarith [hT.best _ h1]

/-- An equally good position of a cut gives another target. -/
theorem moved (hT : Target φ f t) (h : H1Density f) {i i' : Fin k} (hi : i'.castSucc = i.succ)
    (hx : x ∈ Icc (t i.castSucc) (t i'.succ))
    (he : cell φ f (t i.castSucc) x + cell φ f x (t i'.succ) =
      cell φ f (t i.castSucc) (t i.succ) + cell φ f (t i.succ) (t i'.succ)) :
    Target φ f (Function.update t i.succ x) := by
  obtain ⟨h1, h2⟩ := move (φ := φ) h hT.mem hi hx
  exact ⟨h1, fun u hu => by linarith [hT.best u hu]⟩

theorem le_cut (hT : Target φ f t) (i : Fin k) : t i.castSucc ≤ t i.succ :=
  mono le_rfl hT.mem (Fin.castSucc_le_succ i)

/-- Right of an empty bin f is constant: the empty bin can wander to the right. -/
theorem const_right (hφ : StrictConvexOn ℝ (Ici 0) φ) (h : H1Density f) (m : ℕ) :
    ∀ (t : Fin (k+1) → ℝ), Target φ f t → ∀ i : Fin k, (i:ℕ) + m + 1 = k →
      t i.castSucc = t i.succ → ∀ x ∈ Icc (t i.succ) 1, ext f x = ext f 1 := by
  induction m with
  | zero =>
    intro t hT i hi _ x hx
    have : i.succ = Fin.last k := Fin.ext (by simp; omega)
    rw [this, hT.mem.2.1] at hx
    rw [le_antisymm hx.2 hx.1]
  | succ m ih =>
    intro t hT i hi he x hx
    let i' : Fin k := ⟨i+1, by omega⟩
    have hi' : i'.castSucc = i.succ := Fin.ext (by simp [i'])
    have hle := hT.le_cut i'
    rw [hi'] at hle
    have hs : ∀ y ∈ Icc (t i.succ) (t i'.succ),
        cell φ f (t i.succ) y + cell φ f y (t i'.succ) ≤ cell φ f (t i.succ) (t i'.succ) := by
      intro y hy
      have := hT.local_max h hi' (x := y) (by rwa [he])
      rwa [he, cell_self, zero_add] at this
    have hc := const_of_split hφ h hs
    have hT' := hT.moved h hi' (x := t i'.succ) (by rw [he]; exact ⟨hle, le_rfl⟩)
      (by rw [he, cell_self, cell_self]; ring)
    have hne : i'.succ ≠ i.succ := fun h => by
      have := congrArg Fin.val h; simp [i'] at this
    have h1 := ih _ hT' i' (by simp [i']; omega) (by
      rw [hi', Function.update_self, Function.update_of_ne hne])
    rw [Function.update_of_ne hne] at h1
    rcases le_total x (t i'.succ) with h2 | h2
    · rw [hc x ⟨hx.1, h2⟩ (t i'.succ) ⟨hle, le_rfl⟩]
      exact h1 _ ⟨le_rfl, (mem01 le_rfl hT.mem _).2⟩
    · exact h1 x ⟨h2, hx.2⟩

/-- Left of an empty bin f is constant. -/
theorem const_left (hφ : StrictConvexOn ℝ (Ici 0) φ) (h : H1Density f) (m : ℕ) :
    ∀ (t : Fin (k+1) → ℝ), Target φ f t → ∀ i : Fin k, (i:ℕ) = m →
      t i.castSucc = t i.succ → ∀ x ∈ Icc 0 (t i.castSucc), ext f x = ext f 0 := by
  induction m with
  | zero =>
    intro t hT i hi _ x hx
    have : i.castSucc = 0 := Fin.ext (by simpa using hi)
    rw [this, hT.mem.1] at hx
    rw [le_antisymm hx.2 hx.1]
  | succ m ih =>
    intro t hT i hi he x hx
    let j : Fin k := ⟨m, by omega⟩
    have hj : i.castSucc = j.succ := Fin.ext (by simp [j, hi])
    have hle := hT.le_cut j
    have he' : t i.succ = t j.succ := by rw [← he, hj]
    have hs : ∀ y ∈ Icc (t j.castSucc) (t j.succ),
        cell φ f (t j.castSucc) y + cell φ f y (t j.succ) ≤
          cell φ f (t j.castSucc) (t j.succ) := by
      intro y hy
      have := hT.local_max h hj (x := y) (by rwa [he'])
      rwa [he', cell_self, add_zero] at this
    have hc := const_of_split hφ h hs
    have hT' := hT.moved h hj (x := t j.castSucc) (by rw [he']; exact ⟨le_rfl, hle⟩)
      (by rw [he', cell_self, cell_self]; ring)
    have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
    have h1 := ih _ hT' j rfl (by rw [Function.update_self, Function.update_of_ne hne])
    rw [Function.update_of_ne hne] at h1
    rw [hj] at hx
    rcases le_total (t j.castSucc) x with h2 | h2
    · rw [hc x ⟨h2, hx.2⟩ (t j.castSucc) ⟨le_rfl, hle⟩]
      exact h1 _ ⟨(mem01 le_rfl hT.mem _).1, le_rfl⟩
    · exact h1 x ⟨hx.1, h2⟩

/-- **All bins of a target have positive width**, if f is not constant. -/
theorem wide (hT : Target φ f t) (hφ : StrictConvexOn ℝ (Ici 0) φ) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (i : Fin k) : t i.castSucc < t i.succ := by
  refine (hT.le_cut i).lt_of_ne fun he => ?_
  have h1 := const_right hφ h (k - i - 1) t hT i (by omega) he
  have h2 := const_left hφ h i t hT i rfl he
  have hz : t i.castSucc ∈ Icc (0:ℝ) 1 := mem01 le_rfl hT.mem _
  have h3 : ∀ x ∈ Icc (0:ℝ) 1, ext f x = ext f 1 := by
    intro x hx
    rcases le_total x (t i.castSucc) with h4 | h4
    · rw [h2 x ⟨hx.1, h4⟩, ← h2 _ ⟨hz.1, le_rfl⟩]
      exact h1 _ ⟨he.ge, hz.2⟩
    · exact h1 x ⟨he ▸ h4, hx.2⟩
  obtain ⟨x, hx, hx1⟩ := hne
  have h4 : (∫ x in (0:ℝ)..1, ext f x) = ext f 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => ext f 1) fun x hx => h3 x (by
      rwa [uIcc_of_le zero_le_one] at hx)]
    simp
  have h5 : (∫ x in (0:ℝ)..1, ext f x) = 1 := h.dens.mass
  apply hx1
  rw [← ext_eq (f := f) hx, h3 x hx, ← h4, h5]

theorem height_avg (hT : Target φ f t) (h : H1Density f) (i : Fin k) :
    height f t i = avg f (t i.castSucc) (t i.succ) := by
  rw [height, mass_prim h hT.mem]; rfl

/-- **Neighbouring heights differ.** -/
theorem differ (hT : Target φ f t) (hφ : StrictConvexOn ℝ (Ici 0) φ) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {i i' : Fin k} (hi : i'.castSucc = i.succ) :
    height f t i ≠ height f t i' := by
  intro he
  rw [hT.height_avg h, hT.height_avg h, hi] at he
  have h1 := hT.wide hφ h hne i
  have h2 := hT.wide hφ h hne i'
  rw [hi] at h2
  have h3 := (cell_split hφ h h1 h2).1 he
  have hT' := hT.moved h hi (x := t i.castSucc) ⟨le_rfl, h1.le.trans h2.le⟩
    (by rw [cell_self, zero_add, h3])
  have h4 := hT'.wide hφ h hne i
  rw [Function.update_self, Function.update_of_ne (Fin.castSucc_lt_succ (i := i)).ne] at h4
  exact lt_irrefl _ h4

theorem cell_deriv_right (h : H1Density f) (hlx : l < x) {d : ℝ} (hd : HasDerivAt φ d (avg f l x)) :
    HasDerivAt (fun y => cell φ f l y) (φ (avg f l x) + d * (ext f x - avg f l x)) x := by
  have h0 := (sub_pos.2 hlx).ne'
  have h1 : HasDerivAt (prim (ext f)) (ext f x) x := prim_deriv h.dens.cont x
  have h2 : HasDerivAt (fun y => y - l) 1 x := (hasDerivAt_id' x).sub_const l
  have h3 := (h1.sub_const (prim (ext f) l)).div h2 h0
  have h4 := h2.mul (HasDerivAt.comp x hd h3)
  refine h4.congr_deriv ?_
  change 1 * φ (avg f l x) + _ = _
  unfold avg; field_simp

theorem cell_deriv_left (h : H1Density f) (hxr : x < r) {d : ℝ} (hd : HasDerivAt φ d (avg f x r)) :
    HasDerivAt (fun y => cell φ f y r) (-(φ (avg f x r) + d * (ext f x - avg f x r))) x := by
  have h0 := (sub_pos.2 hxr).ne'
  have h1 : HasDerivAt (prim (ext f)) (ext f x) x := prim_deriv h.dens.cont x
  have h2 : HasDerivAt (fun y => r - y) (-1) x := (hasDerivAt_id' x).const_sub r
  let N := fun y => avg f y r
  have h3 : HasDerivAt N ((avg f x r - ext f x)/(r-x)) x := by
    refine ((h1.const_sub (prim (ext f) r)).div h2 h0).congr_deriv ?_
    unfold avg; field_simp; ring
  have hd' : HasDerivAt φ d (N x) := hd
  have h4 := h2.mul (hd'.comp x h3)
  refine h4.congr_deriv ?_
  change -1 * φ (avg f x r) + (r-x) * (d * ((avg f x r - ext f x)/(r-x))) = _
  generalize avg f x r = A
  field_simp; ring

/-- **The equation at a cut.** With a, b the heights left and right of the cut and d, e the
derivatives of φ there, f at the cut satisfies φ a + d (f - a) = φ b + e (f - b). -/
theorem stationary (hT : Target φ f t) (hφ : StrictConvexOn ℝ (Ici 0) φ) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {i i' : Fin k} (hi : i'.castSucc = i.succ) {d e : ℝ}
    (hd : HasDerivAt φ d (height f t i)) (he : HasDerivAt φ e (height f t i')) :
    φ (height f t i) + d * (f (t i.succ) - height f t i) =
      φ (height f t i') + e * (f (t i.succ) - height f t i') := by
  have h1 := hT.wide hφ h hne i
  have h2 := hT.wide hφ h hne i'
  rw [hi] at h2
  rw [hT.height_avg h] at hd ⊢
  rw [hT.height_avg h i', hi] at he ⊢
  have h3 := (cell_deriv_right h h1 hd).add (cell_deriv_left h h2 he)
  have h4 : IsLocalMax (fun y => cell φ f (t i.castSucc) y + cell φ f y (t i'.succ)) (t i.succ) := by
    filter_upwards [Icc_mem_nhds h1 h2] with y hy
    exact hT.local_max h hi hy
  have h5 := h4.hasDerivAt_eq_zero h3
  rw [ext_eq (mem01 le_rfl hT.mem _)] at h5
  linarith

end Target
end OracleCount.FactorFour.FixedLink
