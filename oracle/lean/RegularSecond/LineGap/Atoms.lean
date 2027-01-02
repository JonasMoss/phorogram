module

public import RegularSecond.LineGap.Form
public import RegularSecond.LineGap.Phase
public import RegularSecond.Noise.SlopeFit
public import RegularSecond.Noise.GridForm
public import RegularSecond.Gap.Separate

/-! # Grids on [0,1] whose edges are multiples of 1/M

The atoms are the M equal cells. The difference `same2 β β - same2 β β'` is of order
$h\min(1,|t|+\|\Delta\|)$, from below and from above. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {g g' : ℝ → ℝ} {F h a h' a' : ℝ} {M : ℕ}

/-- The weights of the atoms. -/
def atomP (g : ℝ → ℝ) (M : ℕ) (c : Fin M) : ℝ := pr g M c
/-- The bin of an atom, read off at its right end. -/
def atomB (M : ℕ) (h a : ℝ) (c : Fin M) : ℤ := bin h a ((c + 1) / M)
/-- Each atom is in one bin. -/
def Fits (M : ℕ) (h a : ℝ) : Prop := ∀ c : Fin M, ∀ x ∈ ucell M c, bin h a x = atomB M h a c

theorem atomP_nonneg (hg : UnitH1 g g') (c : Fin M) : 0 ≤ atomP g M c := hg.pr_nonneg M c

theorem atomP_sum (hg : UnitH1 g g') (hM : 0 < M) : ∑ c, atomP g M c = 1 := by
  rw [← hg.sum_pr hM, ← Fin.sum_univ_eq_sum_range]; rfl

theorem sum_atoms (hM : 0 < M) {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
    ∫ x in (0:ℝ)..1, u x = ∑ c : Fin M, ∫ x in ucell M c, u x := by
  rw [Noise.integral_ucells hM hu, ← Fin.sum_univ_eq_sum_range fun j => ∫ x in ucell M j, u x]

theorem atomP_eq (c : Fin M) : atomP g M c = ∫ x in ucell M c, g x := pr_eq g M c

/-- The mass of atoms with a property is at least the mass of a set that only meets such atoms. -/
theorem mass_le_atoms (hg : UnitH1 g g') (hM : 0 < M) {s : Set ℝ} (hs : MeasurableSet s)
    (hs1 : s ⊆ Ioc 0 1) {P : Fin M → Prop} [DecidablePred P]
    (hP : ∀ c : Fin M, ∀ x ∈ ucell M c, x ∈ s → P c) :
    ∫ x in s, g x ≤ ∑ c, if P c then atomP g M c else 0 := by
  have hi := hg.integrable
  have e : ∫ x in s, g x = ∫ x in (0:ℝ)..1, s.indicator g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs,
      inter_eq_self_of_subset_right hs1]
  rw [e, sum_atoms hM (hi.indicator hs).intervalIntegrable]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with h
  · rw [atomP_eq]
    exact integral_mono (hi.indicator hs).integrableOn hi.integrableOn fun x =>
      indicator_le_self' (fun x _ => hg.nonneg x) x
  · rw [setIntegral_congr_fun (g := fun _ => 0) (measurableSet_ucell M c) fun x hx =>
      indicator_of_notMem (fun hxs => h (hP c x hx hxs)) g, integral_zero]

/-- Conversely, if the atoms with the property are inside the set. -/
theorem atoms_le_mass (hg : UnitH1 g g') (hM : 0 < M) {s : Set ℝ} (hs : MeasurableSet s)
    {P : Fin M → Prop} [DecidablePred P] (hP : ∀ c : Fin M, P c → ucell M c ⊆ s) :
    ∑ c, (if P c then atomP g M c else 0) ≤ ∫ x in s ∩ Ioc 0 1, g x := by
  have hi := hg.integrable
  have e : ∫ x in s ∩ Ioc 0 1, g x = ∫ x in (0:ℝ)..1, s.indicator g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, inter_comm]
  rw [e, sum_atoms hM (hi.indicator hs).intervalIntegrable]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with h
  · rw [atomP_eq]
    refine le_of_eq (setIntegral_congr_fun (measurableSet_ucell M c) fun x hx => ?_)
    exact (indicator_of_mem (hP c h hx) g).symm
  · exact integral_nonneg fun x => indicator_nonneg (fun x _ => hg.nonneg x) x

theorem fits_mem (hh : 0 < h) (hfit : Fits M h a) {c : Fin M} {k : ℤ} (hc : atomB M h a c = k) :
    ucell M c ⊆ cell h a k := fun x hx => (bin_eq_iff hh).1 ((hfit c x hx).trans hc)

theorem binP_atoms_le (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hF0 : 0 ≤ F) (hM : 0 < M) (hh : 0 < h)
    (hfit : Fits M h a) (k : ℤ) : binP (atomP g M) (atomB M h a) k ≤ F * h := by
  refine (atoms_le_mass hg hM (measurableSet_cell h a k) fun c hc => fits_mem hh hfit hc).trans ?_
  have h1 := norm_setIntegral_le_of_norm_le_const (f := g) (μ := volume) (C := F)
    (s := cell h a k ∩ Ioc 0 1) ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top)
    fun x _ => by rw [Real.norm_of_nonneg (hg.nonneg x)]; exact hF x
  refine ((le_abs_self _).trans h1).trans ?_
  gcongr
  exact (measureReal_mono inter_subset_left (volume_cell_ne_top k)).trans_eq (volume_cell (a := a) hh k)

/-- **Separation from below.** -/
theorem same2_lower (hg : UnitH1 g g') : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ h₀ > (0:ℝ),
    ∀ {M : ℕ} {h a h' a' : ℝ}, 0 < M → 0 < h → h ≤ h₀ → 0 < h' → Fits M h a → Fits M h' a' →
    h * (c * min 1 (|1 / h' - 1 / h| + nd (a' / h' - a / h)) - C * |1 / h' - 1 / h| * h') ≤
      same2 (atomP g M) (atomB M h a) (atomB M h a) -
        same2 (atomP g M) (atomB M h a) (atomB M h' a') := by
  obtain ⟨b, hb, u, v, hu, huv, hv, hgb⟩ := Gap.exists_block hg
  set w := (v - u) / 4 with hw
  have hw0 : 0 < w := by linarith
  obtain ⟨c, hc, hsep⟩ := phase_lower (u := u + w) (v := v - w) (R := 1) (by linarith) zero_le_one
    fun x hx => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  refine ⟨b ^ 2 * c, by positivity, b ^ 2 * 2, by positivity, w, hw0,
    fun {M h a h' a'} hM hh hhw hh' hfit hfit' => ?_⟩
  set t := 1 / h' - 1 / h
  set d := a' / h' - a / h
  let T (c : Fin M) : ℝ := ∑ c', if atomB M h a c' = atomB M h a c ∧ atomB M h' a' c' ≠ atomB M h' a' c
    then atomP g M c' else 0
  have hT0 (c) : 0 ≤ T c := Finset.sum_nonneg fun c' _ => by
    split_ifs; exacts [atomP_nonneg hg _, le_rfl]
  have hT (c : Fin M) (x) (hx : x ∈ ucell M c) (hx' : x ∈ Ioc (u + w) (v - w)) :
      b * (h * (nd (t * x - d) - 2 * |t| * h')) ≤ T c := by
    obtain ⟨lo, hi, h1, h2⟩ := exists_part hh hh' a a' x
    rcases le_or_gt hi lo with h3 | h3
    · exact (mul_nonpos_of_nonneg_of_nonpos hb.le (h2.trans (by linarith))).trans (hT0 c)
    have hin : ∀ y ∈ Ioc lo hi, y ∈ Ioc (0:ℝ) 1 ∧ y ∈ Icc u v := fun y hy => by
      have := abs_lt.1 (h1 y hy).1
      exact ⟨⟨by linarith [this.1, hx'.1], by linarith [this.2, hx'.2]⟩,
        by linarith [this.1, hx'.1], by linarith [this.2, hx'.2]⟩
    refine le_trans ?_ (mass_le_atoms hg hM (s := Ioc lo hi) measurableSet_Ioc
      (fun y hy => (hin y hy).1) fun c' y hy hy' => ?_)
    · have h4 := setIntegral_mono_on (μ := volume) (f := fun _ => b) (g := g) (s := Ioc lo hi)
        (integrableOn_const (by simp)) hg.integrable.integrableOn measurableSet_Ioc
        fun y hy => hgb y (hin y hy).2
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)] at h4
      calc _ ≤ b * (hi - lo) := by gcongr
        _ ≤ _ := by linarith
    · obtain ⟨-, h5, h6⟩ := h1 y hy'
      rw [← hfit c' y hy, ← hfit c x hx, ← hfit' c' y hy, ← hfit' c x hx]
      exact ⟨h5, h6⟩
  let L (x : ℝ) : ℝ := (Ioc (u + w) (v - w)).indicator
    (fun x => b ^ 2 * h * (nd (t * x - d) - 2 * |t| * h')) x
  have hLi : IntervalIntegrable L volume 0 1 := by
    have : IntegrableOn (fun x => b ^ 2 * h * (nd (t * x - d) - 2 * |t| * h')) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        ((nd_integrable.sub intervalIntegrable_const).const_mul (b ^ 2 * h)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (this.indicator measurableSet_Ioc)
  have hL : ∫ x in (0:ℝ)..1, L x =
      b ^ 2 * h * ((∫ x in (u + w)..(v - w), nd (t * x - d)) - 2 * |t| * h' * (v - w - (u + w))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc (by linarith) (by linarith)),
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub nd_integrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have key : ∫ x in (0:ℝ)..1, L x ≤ ∑ c, atomP g M c * T c := by
    rw [sum_atoms hM hLi]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [atomP_eq, ← integral_mul_const]
    have hsub := ucell_subset hM c.2
    refine setIntegral_mono_on (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      hLi).mono_set hsub) (hg.integrable.mul_const _).integrableOn (measurableSet_ucell M c)
      fun x hx => ?_
    by_cases hx' : x ∈ Ioc (u + w) (v - w)
    · have h1 := hT c x hx hx'
      have h2 := hgb x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      simp only [L, indicator_of_mem hx']
      calc _ = b * (b * (h * (nd (t * x - d) - 2 * |t| * h'))) := by ring
        _ ≤ b * T c := by gcongr
        _ ≤ g x * T c := mul_le_mul_of_nonneg_right h2 (hT0 c)
    · simp only [L, indicator_of_notMem hx']
      exact mul_nonneg (hg.nonneg x) (hT0 c)
  rw [same2_diff]
  refine le_trans ?_ key
  rw [hL]
  have h1 := hsep t d
  have h2 : 2 * |t| * h' * (v - w - (u + w)) ≤ 2 * |t| * h' * 1 := by
    gcongr; linarith
  have h3 : 0 ≤ b ^ 2 * h := by positivity
  nlinarith

/-- The points near an edge have small measure. -/
theorem vol_near (hh : 0 < h) (b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real {x ∈ Ioc (0:ℝ) 1 | nd (x / h - b) ≤ δ} ≤ (1 / h + 2) * (2 * δ * h) := by
  set I := Finset.Icc ⌈-b - 1 / 2⌉ ⌊1 / h - b + 1 / 2⌋
  have hsub : {x ∈ Ioc (0:ℝ) 1 | nd (x / h - b) ≤ δ} ⊆
      ⋃ l ∈ I, Icc ((l + b - δ) * h) ((l + b + δ) * h) := by
    rintro x ⟨⟨x0, x1⟩, hx⟩
    have h1 := abs_le.1 (abs_sub_round (x / h - b))
    have h2 : 0 < x / h := by positivity
    have h3 : x / h ≤ 1 / h := by gcongr
    refine mem_biUnion (x := round (x / h - b)) (Finset.mem_coe.2 (Finset.mem_Icc.2
      ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩)) ?_
    have h4 := abs_le.1 hx
    have e : x = x / h * h := by field_simp
    constructor
    · conv_rhs => rw [e]
      gcongr; linarith
    · conv_lhs => rw [e]
      gcongr; linarith
  have hfin : volume (⋃ l ∈ I, Icc ((l + b - δ) * h) ((l + b + δ) * h)) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun l _ =>
      measure_Icc_lt_top)).ne
  refine (measureReal_mono hsub hfin).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h5 (l : ℤ) : volume.real (Icc ((l + b - δ) * h) ((l + b + δ) * h)) = 2 * δ * h := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith [mul_nonneg hδ hh.le])]
    ring
  simp only [h5, Finset.sum_const, nsmul_eq_mul]
  gcongr
  rw [Int.card_Icc]
  have h6 := Int.floor_le (1 / h - b + 1 / 2)
  have h7 := Int.le_ceil (-b - 1 / 2)
  have h8 : (((⌊1 / h - b + 1 / 2⌋ + 1 - ⌈-b - 1 / 2⌉).toNat : ℤ) : ℝ) ≤ 1 / h + 2 := by
    rw [Int.toNat_eq_max]
    push_cast
    refine max_le (by linarith) (by positivity)
  exact_mod_cast h8

end OracleCount.RegularSecond.LineGap
