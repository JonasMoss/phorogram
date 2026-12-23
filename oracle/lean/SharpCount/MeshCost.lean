module

public import SharpCount.Chains
public import SharpRisk.Model
public import Mathlib.Algebra.Order.Chebyshev

/-! # Cost and tube mass of a path on a mesh

W is any path on ℕ and δ is the cell width. `cst` and `tub` are the cost and the tube mass per
cell. `stepOf_split` is the split identity (4.1). For the Gaussian path, `modelRisk_eq` and
`tiltRisk_eq` identify the expected least totals with the definitions in `Basic.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-! ### The triangular kernel -/

theorem tri_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ tri a x :=
  div_nonneg (le_max_left _ _) ha.le

theorem tri_le {a : ℝ} (ha : 0 < a) (x : ℝ) : tri a x ≤ 1/a := by
  unfold tri
  gcongr
  exact max_le zero_le_one (sub_le_self _ (by positivity))

theorem tri_lip {a : ℝ} (ha : 0 < a) (x y : ℝ) : |tri a x - tri a y| ≤ |x - y| / a^2 := by
  have h1 : |max 0 (1 - |x|/a) - max 0 (1 - |y|/a)| ≤ |(1 - |x|/a) - (1 - |y|/a)| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ 0
  have h2 : (1 - |x|/a) - (1 - |y|/a) = (|y| - |x|)/a := by ring
  have h3 := abs_abs_sub_abs_le_abs_sub y x
  unfold tri
  rw [← sub_div, abs_div, abs_of_pos ha, pow_two, ← div_div]
  rw [h2, abs_div, abs_of_pos ha] at h1
  rw [abs_sub_comm y x] at h3
  gcongr
  exact h1.trans (by gcongr)

theorem tri_continuous (a : ℝ) : Continuous (tri a) := by unfold tri; fun_prop

/-! ### Cost and tube mass per cell -/

/-- Length of the bin from i to j. -/
def wid (δ : ℝ) (i j : ℕ) : ℝ := ((j:ℝ) - i) * δ

/-- Slope of the interpolation on the bin from i to j. -/
def slp (δ : ℝ) (W : ℕ → ℝ) (i j : ℕ) : ℝ := (W j - W i) / wid δ i j

/-- Interpolation on the bin from i to j. -/
def itp (δ : ℝ) (W : ℕ → ℝ) (i j x : ℕ) : ℝ := W i + slp δ W i j * wid δ i x

/-- Cost of the cell x. -/
def cst (δ : ℝ) (W : ℕ → ℝ) (i j _x : ℕ) : ℝ := δ * (slp δ W i j ^ 2 + wid δ i j ^ 2 / 12)

/-- Tube mass of the cell x. -/
def tub (a δ : ℝ) (W : ℕ → ℝ) (i j x : ℕ) : ℝ :=
  δ * tri a (W x - itp δ W i j x - wid δ i x * wid δ x j / 2)

section
variable {a δ : ℝ} {W : ℕ → ℝ} {i j k x : ℕ}

theorem wid_pos (hδ : 0 < δ) (h : i < j) : 0 < wid δ i j :=
  mul_pos (sub_pos.2 (Nat.cast_lt.2 h)) hδ

theorem wid_nonneg (hδ : 0 < δ) (h : i ≤ j) : 0 ≤ wid δ i j :=
  mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)) hδ.le

theorem wid_add (δ : ℝ) (i k j : ℕ) : wid δ i k + wid δ k j = wid δ i j := by unfold wid; ring

theorem wid_self (δ : ℝ) (i : ℕ) : wid δ i i = 0 := by simp [wid]

theorem wid_succ (δ : ℝ) (i : ℕ) : wid δ i (i+1) = δ := by simp [wid]

theorem wid_le (hδ : 0 < δ) {i' j' : ℕ} (h1 : i' ≤ i) (h2 : j ≤ j') : wid δ i j ≤ wid δ i' j' := by
  unfold wid
  have h3 : (i':ℝ) ≤ i := Nat.cast_le.2 h1
  have h4 : (j:ℝ) ≤ j' := Nat.cast_le.2 h2
  exact mul_le_mul_of_nonneg_right (by linarith) hδ.le

theorem card_mul (h : i ≤ j) : ((Finset.Ico i j).card : ℝ) * δ = wid δ i j := by
  rw [Nat.card_Ico, Nat.cast_sub h, wid]

/-- A sum of constants over cells. -/
theorem sum_const_cells (h : i ≤ j) (c : ℝ) : ∑ _x ∈ Finset.Ico i j, δ * c = wid δ i j * c := by
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, card_mul h]

theorem stepOf_cst (hδ : 0 < δ) (h : i < j) :
    stepOf (cst δ W) i j = (W j - W i)^2 / wid δ i j + wid δ i j ^ 3 / 12 := by
  have hw := (wid_pos hδ h).ne'
  unfold stepOf cst
  rw [sum_const_cells h.le, slp]
  field_simp

theorem cst_nonneg (hδ : 0 < δ) : 0 ≤ cst δ W i j x := by unfold cst; positivity

theorem tub_nonneg (ha : 0 < a) (hδ : 0 < δ) : 0 ≤ tub a δ W i j x :=
  mul_nonneg hδ.le (tri_nonneg ha _)

theorem tub_le (ha : 0 < a) (hδ : 0 < δ) : tub a δ W i j x ≤ δ * (1/a) :=
  mul_le_mul_of_nonneg_left (tri_le ha _) hδ.le

/-- The split identity (4.1). A knot at k lowers the cost by αβw/4 - D²w/(αβ). -/
theorem stepOf_split (hδ : 0 < δ) (h1 : i < k) (h2 : k < j) :
    stepOf (cst δ W) i j - stepOf (cst δ W) i k - stepOf (cst δ W) k j =
      wid δ i k * wid δ k j * wid δ i j / 4 -
        (W k - itp δ W i j k)^2 * wid δ i j / (wid δ i k * wid δ k j) := by
  rw [stepOf_cst hδ (h1.trans h2), stepOf_cst hδ h1, stepOf_cst hδ h2, itp, slp]
  have a1 := wid_pos hδ h1
  have a2 := wid_pos hδ h2
  rw [← wid_add δ i k j]
  have a3 := add_pos a1 a2
  field_simp
  ring

/-! ### Interpolation along a partition -/

/-- The interpolation of W at the knots of π. -/
def Itp (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (x : ℕ) : ℝ := itp δ W (lo π x) (hi π x) x

/-- The slope at cell x. -/
def Slp (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (x : ℕ) : ℝ := slp δ W (lo π x) (hi π x)

variable {π : Finset ℕ} {p q : ℕ}

theorem Itp_knot (δ : ℝ) (W : ℕ → ℝ) (h : k ∈ π) : Itp δ W π k = W k := by
  have : lo π k = k := le_antisymm (lo_le π k) (le_lo h le_rfl)
  rw [Itp, this, itp, wid_self, mul_zero, add_zero]

theorem Itp_succ (hδ : 0 < δ) (hq : q ∈ π) (h2 : x < q) :
    Itp δ W π (x+1) = Itp δ W π x + δ * Slp δ W π x := by
  have h3 := lt_hi hq h2
  have h4 := lo_le π x
  have hw := (wid_pos hδ (h4.trans_lt h3)).ne'
  by_cases h : x+1 ∈ π
  · have h5 : hi π x = x+1 := le_antisymm (hi_le h (Nat.lt_succ_self x)) h3
    rw [Itp_knot δ W h, Itp, Slp, itp, h5]
    rw [h5] at hw
    have h6 : wid δ (lo π x) (x+1) = wid δ (lo π x) x + δ := by
      rw [← wid_add δ _ x, wid_succ]
    have h7 : slp δ W (lo π x) (x+1) * wid δ (lo π x) (x+1) = W (x+1) - W (lo π x) := by
      rw [slp, div_mul_cancel₀ _ hw]
    rw [h6] at h7
    linarith
  · obtain ⟨h5, h6⟩ := same_bin (π := π) (Nat.le_succ x) fun k hk h7 => by
      by_contra h8
      exact h (by rwa [show x+1 = k by omega])
    rw [Itp, Itp, Slp, Nat.succ_eq_add_one] at *
    rw [h5, h6, itp, itp, ← wid_add δ (lo π x) x (x+1), wid_succ]
    ring

/-- Increments of the interpolation are integrals of the slope. -/
theorem Itp_sub (hδ : 0 < δ) (hq : q ∈ π) {y : ℕ} (h2 : x ≤ y) (h3 : y ≤ q) :
    Itp δ W π y - Itp δ W π x = ∑ z ∈ Finset.Ico x y, δ * Slp δ W π z := by
  induction y, h2 using Nat.le_induction with
  | base => simp
  | succ y h2 ih =>
    rw [Finset.sum_Ico_succ_top h2, ← ih (by omega), Itp_succ hδ hq (by omega)]
    ring

/-! ### Bounds for totals -/

theorem tot_tub_nonneg (ha : 0 < a) (hδ : 0 < δ) (π : Finset ℕ) (p q : ℕ) :
    0 ≤ tot (tub a δ W) π p q := Finset.sum_nonneg fun _ _ => tub_nonneg ha hδ

theorem tot_tub_le (ha : 0 < a) (hδ : 0 < δ) (π : Finset ℕ) (h : p ≤ q) :
    tot (tub a δ W) π p q ≤ wid δ p q / a := by
  rw [div_eq_mul_one_div, ← sum_const_cells h]
  exact Finset.sum_le_sum fun _ _ => tub_le ha hδ

theorem tot_cst_nonneg (hδ : 0 < δ) (π : Finset ℕ) (p q : ℕ) : 0 ≤ tot (cst δ W) π p q :=
  Finset.sum_nonneg fun _ _ => cst_nonneg hδ

theorem tot_cst (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (p q : ℕ) : tot (cst δ W) π p q =
    ∑ x ∈ Finset.Ico p q, δ * (Slp δ W π x ^ 2 + wid δ (lo π x) (hi π x) ^ 2 / 12) := rfl

/-- The energy of the interpolation is at most the cost. -/
theorem energy_le (hδ : 0 < δ) (π : Finset ℕ) (p q : ℕ) :
    ∑ x ∈ Finset.Ico p q, δ * Slp δ W π x ^ 2 ≤ tot (cst δ W) π p q := by
  rw [tot_cst]
  gcongr
  linarith [sq_nonneg (wid δ (lo π ‹_›) (hi π ‹_›))]

/-- The mean slope over an interval is bounded by the energy. -/
theorem slope_sum_sq (hδ : 0 < δ) (s : ℕ → ℝ) (h : p ≤ q) :
    (∑ x ∈ Finset.Ico p q, δ * |s x|)^2 ≤ wid δ p q * ∑ x ∈ Finset.Ico p q, δ * s x ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico p q) (f := fun x => |s x|)
  simp only [sq_abs] at h1
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← card_mul h, mul_pow]
  calc _ ≤ δ^2 * (((Finset.Ico p q).card : ℝ) * ∑ x ∈ Finset.Ico p q, s x ^ 2) := by gcongr
    _ = _ := by ring

/-- The second difference is at most η times the length over a. -/
theorem gapOf_le (ha : 0 < a) (hδ : 0 < δ) {η : ℝ} (hη : 0 ≤ η) (h : p ≤ q) :
    gapOf (cst δ W) (tub a δ W) η p q ≤ η * (wid δ p q / a) := by
  obtain ⟨π, π', h1, h2, h3, h4, he⟩ := gapOf_eq (cst δ W) (tub a δ W) η h
  have a1 := best_le_tot (G := cst δ W) h1 h2 h
  have a2 := best_le_tot (G := cst δ W) h3 h4 h
  have a3 := tot_tub_le (W := W) ha hδ π h
  have a4 := tot_tub_nonneg (W := W) ha hδ π' p q
  have := mul_le_mul_of_nonneg_left (show tot (tub a δ W) π p q - tot (tub a δ W) π' p q ≤
    wid δ p q / a by linarith) hη
  rw [he]; linarith

end

/-! ### The Gaussian path -/

/-- The partial sums with increments √δ g. -/
def path (δ : ℝ) (g : ℕ → ℝ) (x : ℕ) : ℝ := √δ * ∑ l ∈ Finset.range x, g l

/-- Cost plus η times tube mass. -/
def til (a δ η : ℝ) (W : ℕ → ℝ) (i j x : ℕ) : ℝ := cst δ W i j x + η * tub a δ W i j x

theorem path_sub (δ : ℝ) (g : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    path δ g j - path δ g i = √δ * ∑ l ∈ Finset.Ico i j, g l := by
  rw [path, path, ← mul_sub, Finset.sum_Ico_eq_sub _ h]

theorem path_continuous (δ : ℝ) (x : ℕ) : Continuous fun g => path δ g x := by
  unfold path; fun_prop

theorem path_measurable (δ : ℝ) (x : ℕ) : Measurable fun g => path δ g x :=
  (path_continuous δ x).measurable

theorem modelCost_eq {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    modelCost 1 1 δ g i j = stepOf (cst δ (path δ g)) i j := by
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  rw [stepOf_cst hδ h, path_sub δ g h.le, mul_pow, Real.sq_sqrt hδ.le, modelCost, wid]
  field_simp
  ring

theorem tubeStep_eq (a δ : ℝ) (g : ℕ → ℝ) {i j : ℕ} (hδ : 0 < δ) (h : i < j) :
    tubeStep a 1 1 δ g i j = stepOf (tub a δ (path δ g)) i j := by
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  unfold tubeStep stepOf tub
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h2 := (Finset.mem_Ico.1 hx).1
  have h3 : path δ g x - itp δ (path δ g) i j x = √δ * ((∑ p ∈ Finset.Ico i x, g p) -
      ((x:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, g p) := by
    rw [itp, slp, path_sub δ g h.le, ← sub_sub, path_sub δ g h2, wid, wid]
    field_simp
  rw [h3, one_mul, wid, wid]
  congr 3
  ring

theorem modelRisk_eq {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    modelRisk 1 1 δ m = ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw := by
  unfold modelRisk
  congr 1
  ext g
  rw [best_zero]
  exact le_antisymm (opt_mono fun i j h _ => (modelCost_eq hδ g h).le)
    (opt_mono fun i j h _ => (modelCost_eq hδ g h).ge)

theorem tiltCost_eq {δ : ℝ} (hδ : 0 < δ) (a η : ℝ) (g : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    modelCost 1 1 δ g i j + η * tubeStep a 1 1 δ g i j =
      stepOf (til a δ η (path δ g)) i j := by
  unfold til
  rw [stepOf_add, modelCost_eq hδ g h, tubeStep_eq a δ g hδ h]

theorem tiltRisk_eq {δ : ℝ} (hδ : 0 < δ) (a η : ℝ) (m : ℕ) :
    tiltRisk a 1 1 δ η m = ∫ g, best (til a δ η (path δ g)) 0 m ∂gaussLaw := by
  unfold tiltRisk
  congr 1
  ext g
  rw [best_zero]
  exact le_antisymm (opt_mono fun i j h _ => (tiltCost_eq hδ a η g h).le)
    (opt_mono fun i j h _ => (tiltCost_eq hδ a η g h).ge)

/-! ### Measurability and integrability -/

/-- Least totals are continuous functions of the path. -/
theorem best_continuous {E : Type*} [TopologicalSpace E] {G : E → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i j x, Continuous fun g => G g i j x) (p q : ℕ) : Continuous fun g => best (G g) p q :=
  opt_continuous (fun _ _ => continuous_finsetSum _ fun _ _ => h _ _ _) _

theorem cst_continuous (δ : ℝ) (i j x : ℕ) : Continuous fun W : ℕ → ℝ => cst δ W i j x := by
  unfold cst slp; fun_prop

theorem tub_continuous (a δ : ℝ) (i j x : ℕ) : Continuous fun W : ℕ → ℝ => tub a δ W i j x := by
  unfold tub itp slp
  exact continuous_const.mul ((tri_continuous a).comp (by fun_prop))

theorem til_continuous (a δ η : ℝ) (i j x : ℕ) : Continuous fun W : ℕ → ℝ => til a δ η W i j x :=
  (cst_continuous δ i j x).add (continuous_const.mul (tub_continuous a δ i j x))

theorem path_cont (δ : ℝ) : Continuous (path δ) := continuous_pi fun x => path_continuous δ x

theorem best_cst_continuous (δ : ℝ) (p q : ℕ) :
    Continuous fun W : ℕ → ℝ => best (cst δ W) p q :=
  best_continuous (fun i j x => cst_continuous δ i j x) p q

theorem best_til_continuous (a δ η : ℝ) (p q : ℕ) :
    Continuous fun W : ℕ → ℝ => best (til a δ η W) p q :=
  best_continuous (fun i j x => til_continuous a δ η i j x) p q

theorem best_nonneg {δ : ℝ} (hδ : 0 < δ) (W : ℕ → ℝ) (p q : ℕ) : 0 ≤ best (cst δ W) p q :=
  opt_nonneg (fun _ _ _ => Finset.sum_nonneg fun _ _ => cst_nonneg hδ) _

/-- The tilt changes the least total by at most |η| times the length over a. -/
theorem best_til_near {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (η : ℝ) (W : ℕ → ℝ) {p q : ℕ}
    (h : p ≤ q) : |best (til a δ η W) p q - best (cst δ W) p q| ≤ |η| * (wid δ p q / a) := by
  have key (π : Finset ℕ) : |η * tot (tub a δ W) π p q| ≤ |η| * (wid δ p q / a) := by
    rw [abs_mul, abs_of_nonneg (tot_tub_nonneg ha hδ π p q)]
    exact mul_le_mul_of_nonneg_left (tot_tub_le ha hδ π h) (abs_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨π, h1, h2, h3⟩ := exists_best (cst δ W) h
    have h4 := best_tilt_le (G := cst δ W) (F := tub a δ W) (η := η) h1 h2 h
    have h5 := (abs_le.1 (key π)).2
    unfold til; linarith
  · obtain ⟨π, h1, h2, h3⟩ := exists_best (til a δ η W) h
    have h4 := best_le_tot (G := cst δ W) h1 h2 h
    have h5 := (abs_le.1 (key π)).1
    unfold til at h3 ⊢
    rw [tot_tilt] at h3
    linarith

theorem best_cst_integrable {δ : ℝ} (hδ : 0 < δ) (p q : ℕ) :
    Integrable (fun g => best (cst δ (path δ g)) p q) gaussLaw := by
  rcases le_or_gt q p with h | h
  · simp [best, Nat.sub_eq_zero_of_le h, opt_zero]
  refine Integrable.mono' (g := fun g => modelCost 1 1 δ g p q) (modelCost_integrable 1 1 δ p q)
    ((best_cst_continuous δ p q).comp (path_cont δ)).measurable.aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (best_nonneg hδ _ _ _), modelCost_eq hδ g h]
  exact best_le_step _ h

theorem best_til_integrable {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (η : ℝ) {p q : ℕ} (h : p ≤ q) :
    Integrable (fun g => best (til a δ η (path δ g)) p q) gaussLaw := by
  refine ((best_cst_integrable hδ p q).add
    (integrable_const (|η| * (wid δ p q / a)))).mono'
    ((best_til_continuous a δ η p q).comp (path_cont δ)).measurable.aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  have h1 := best_til_near ha hδ η (path δ g) h
  have h2 := best_nonneg hδ (path δ g) p q
  rw [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_sub_le_iff] at h1
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

end OracleCount.SharpCount.Mesh
