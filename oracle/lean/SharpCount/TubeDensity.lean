module

public import SharpCount.Rigidity
public import SharpCount.Refine
public import SharpCount.GridLimit

/-! # The tube density

Lemma 14 and Lemma 15 of the note. For each η the tilted risk per length has a limit along fine and
long grids (`tiltRisk_lim`). By concavity in η, every difference quotient of the limit to the right
of zero is at most every quotient to the left of zero. By `rigidity` the gap between them is zero.
The common value is the tube density ω (`exists_tubeDensity`). `tiltRisk_scale` reduces all slopes
and densities to the normalized problem. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
namespace Mesh

variable {a : ℝ}

/-! ### The tilted risk on one mesh -/

theorem tiltOpt_eq {δ : ℝ} (hδ : 0 < δ) (a η : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    opt (fun i j => modelCost 1 1 δ g i j + η * tubeStep a 1 1 δ g i j) m =
      best (til a δ η (path δ g)) 0 m := by
  rw [best_zero]
  exact le_antisymm (opt_mono fun i j h _ => (tiltCost_eq hδ a η g h).le)
    (opt_mono fun i j h _ => (tiltCost_eq hδ a η g h).ge)

theorem tubeStep_shift (a δ : ℝ) (g : ℕ → ℝ) (m i j : ℕ) :
    tubeStep a 1 1 δ g (m+i) (m+j) = tubeStep a 1 1 δ (fun l => g (m+l)) i j := by
  unfold tubeStep
  rw [add_comm m i, add_comm m j, ← Finset.sum_Ico_add]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_Ico_add g, Finset.sum_Ico_add g, add_comm i m, add_comm l m, add_comm j m]
  push_cast
  simp only [add_sub_add_left_eq_sub]

/-- Subadditivity in the length. -/
theorem tiltRisk_add (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (m m' : ℕ) :
    tiltRisk a 1 1 δ η (m+m') ≤ tiltRisk a 1 1 δ η m + tiltRisk a 1 1 δ η m' := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (m+l) := by fun_prop
  have i1 := best_til_integrable ha hδ η (Nat.zero_le (m+m'))
  have i2 := best_til_integrable ha hδ η (Nat.zero_le m)
  have i3 := best_til_integrable ha hδ η (Nat.zero_le m')
  have i3' := i3
  rw [← gaussLaw_shift m] at i3'
  have e3 : ∫ g, best (til a δ η (path δ g)) 0 m' ∂gaussLaw =
      ∫ g, best (til a δ η (path δ fun l => g (m+l))) 0 m' ∂gaussLaw := by
    conv_lhs => rw [← gaussLaw_shift m]
    exact integral_map hm.aemeasurable i3'.aestronglyMeasurable
  have i4 : Integrable (fun g => best (til a δ η (path δ fun l => g (m+l))) 0 m') gaussLaw :=
    i3'.comp_measurable hm
  rw [tiltRisk_eq hδ, tiltRisk_eq hδ, tiltRisk_eq hδ, e3, ← integral_add i2 i4]
  refine integral_mono i1 (i2.add i4) fun g => ?_
  have h := opt_add (fun i j => modelCost 1 1 δ g i j + η * tubeStep a 1 1 δ g i j) m m'
  simp only [modelCost_shift, tubeStep_shift] at h
  rwa [tiltOpt_eq hδ, tiltOpt_eq hδ, tiltOpt_eq hδ] at h

theorem tiltRisk_zero (a δ η : ℝ) : tiltRisk a 1 1 δ η 0 = 0 := by simp [tiltRisk, opt_zero]

/-- The tilt changes the risk by at most |η| times the length over a. -/
theorem tiltRisk_near (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (m : ℕ) :
    |tiltRisk a 1 1 δ η m - modelRisk 1 1 δ m| ≤ |η|/a*(m*δ) := by
  have i1 := best_til_integrable ha hδ η (Nat.zero_le m)
  have i2 := best_cst_integrable hδ 0 m
  rw [tiltRisk_eq hδ, modelRisk_eq hδ, ← integral_sub i1 i2]
  have h (g : ℕ → ℝ) : ‖best (til a δ η (path δ g)) 0 m - best (cst δ (path δ g)) 0 m‖ ≤
      |η|/a*(m*δ) := by
    refine (best_til_near ha hδ η (path δ g) (Nat.zero_le m)).trans (le_of_eq ?_)
    unfold wid; push_cast; ring
  simpa using norm_integral_le_of_norm_le_const (μ := gaussLaw) (ae_of_all _ h)

/-- The tube mass is nonnegative, so a positive tilt raises the risk. -/
theorem tiltRisk_ge (ha : 0 < a) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (m : ℕ) :
    modelRisk 1 1 δ m ≤ tiltRisk a 1 1 δ η m := by
  rw [tiltRisk_eq hδ, modelRisk_eq hδ]
  refine integral_mono (best_cst_integrable hδ 0 m) (best_til_integrable ha hδ η (Nat.zero_le m))
    fun g => best_mono (Nat.zero_le m) fun i j _ _ _ => Finset.sum_le_sum fun x _ => ?_
  exact le_add_of_nonneg_right (mul_nonneg hη (tub_nonneg ha hδ))

/-- Concavity in η, at zero. -/
theorem tiltRisk_concave (ha : 0 < a) {δ η η' : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (hη' : 0 ≤ η')
    (m : ℕ) : η' * tiltRisk a 1 1 δ η m + η * tiltRisk a 1 1 δ (-η') m ≤
      (η+η') * modelRisk 1 1 δ m := by
  have i1 := best_til_integrable ha hδ η (Nat.zero_le m)
  have i2 := best_til_integrable ha hδ (-η') (Nat.zero_le m)
  rw [tiltRisk_eq hδ, tiltRisk_eq hδ, modelRisk_eq hδ, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_mono ((i1.const_mul _).add (i2.const_mul _))
    ((best_cst_integrable hδ 0 m).const_mul _) fun g => ?_
  obtain ⟨π, h1, h2, h3⟩ := exists_best (cst δ (path δ g)) (Nat.zero_le m)
  have h4 := best_tilt_le (F := tub a δ (path δ g)) (η := η) h1 h2 (Nat.zero_le m)
    (G := cst δ (path δ g))
  have h5 := best_tilt_le (F := tub a δ (path δ g)) (η := -η') h1 h2 (Nat.zero_le m)
    (G := cst δ (path δ g))
  have h6 := mul_le_mul_of_nonneg_left h4 hη'
  have h7 := mul_le_mul_of_nonneg_left h5 hη
  change η' * best (til a δ η (path δ g)) 0 m + η * best (til a δ (-η') (path δ g)) 0 m ≤
    (η+η') * best (cst δ (path δ g)) 0 m
  rw [← h3]
  unfold til
  linarith

/-! ### Continuity in the mesh width -/

theorem tiltRisk_continuousAt (ha : 0 < a) (η : ℝ) (m : ℕ) {D : ℝ} (hD : 0 < D) :
    ContinuousAt (fun δ => tiltRisk a 1 1 δ η m) D := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa only [tiltRisk_zero] using continuousAt_const
  have hev : ∀ᶠ δ in 𝓝 D, 0 < δ ∧ δ < 2*D := Ioo_mem_nhds hD (by linarith)
  refine continuousAt_of_dominated (bound := fun g => modelCost 1 1 (2*D) g 0 m +
    |η|/a*(m*(2*D))) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with δ hδ
    simp only [tiltOpt_eq hδ.1]
    exact (best_til_integrable ha hδ.1 η (Nat.zero_le m)).aestronglyMeasurable
  · filter_upwards [hev] with δ hδ
    refine ae_of_all _ fun g => ?_
    obtain ⟨hδ0, hδ1⟩ := hδ
    rw [tiltOpt_eq hδ0, Real.norm_eq_abs]
    have h1 := best_til_near ha hδ0 η (path δ g) (Nat.zero_le m)
    have h2 := best_nonneg hδ0 (path δ g) 0 m
    have h3 : best (cst δ (path δ g)) 0 m ≤ modelCost 1 1 δ g 0 m := by
      rw [modelCost_eq hδ0 g hm]; exact best_le_step _ hm
    have h4 : modelCost 1 1 δ g 0 m ≤ modelCost 1 1 (2*D) g 0 m := by
      unfold modelCost
      push_cast
      rw [sub_zero]
      gcongr
    have h5 : |η| * (wid δ 0 m / a) ≤ |η|/a*(m*(2*D)) := by
      calc _ = |η|/a*(m*δ) := by unfold wid; push_cast; ring
        _ ≤ _ := by gcongr
    have h6 := abs_le.1 h1
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2]
  · exact (modelCost_integrable 1 1 (2*D) 0 m).add (integrable_const _)
  · refine ae_of_all _ fun g => (opt_continuous (fun i j => ?_) m).continuousAt
    refine Continuous.add ?_ (continuous_const.mul ?_)
    · unfold modelCost; fun_prop
    · unfold tubeStep
      refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun l _ => ?_)
      exact (tri_continuous a).comp (by fun_prop)

theorem modelRisk_tilt (a δ : ℝ) (m : ℕ) : modelRisk 1 1 δ m = tiltRisk a 1 1 δ 0 m := by
  simp [modelRisk, tiltRisk]

theorem tiltUp_continuousAt (ha : 0 < a) (η : ℝ) (m : ℕ) {D : ℝ} (hD : 0 < D) :
    ContinuousAt (fun δ => tiltUp a η δ m) D := by
  have h1 := tiltRisk_continuousAt ha η m hD
  have h2 := tiltRisk_continuousAt ha 0 m hD
  simp only [← modelRisk_tilt] at h2
  unfold tiltUp
  fun_prop

/-! ### The limit for fixed η -/

/-- **The tilted risk per length has a limit.** -/
theorem tiltRisk_lim (ha : 0 < a) (η : ℝ) :
    ∃ A, GridLim (fun δ m => tiltRisk a 1 1 δ η m) A := by
  obtain ⟨δ₀, L, hδ₀, hL, hK⟩ := modelRisk_near (one_pos)
  set K := sharpC + 1
  have hK0 : 0 ≤ K := by linarith [sharpC_nonneg]
  set e := |η|/a with he
  have he0 : 0 ≤ e := by positivity
  suffices h : ∃ A, GridLim (fun δ m => tiltRisk a 1 1 δ η m + e*(m*δ)) A by
    obtain ⟨A, hA⟩ := h
    have h := hA.add (gridLim_length e) 1 (-1)
    refine ⟨1*A + -1*e, fun ε hε => ?_⟩
    obtain ⟨L', δ', h1, h2, h3⟩ := h ε hε
    refine ⟨L', δ', h1, h2, fun δ m h4 h5 h6 => ?_⟩
    have h7 := h3 δ m h4 h5 h6
    simp only at h7 ⊢
    rwa [show 1*(tiltRisk a 1 1 δ η m + e*(m*δ)) + -1*(e*(m*δ)) = tiltRisk a 1 1 δ η m by ring]
      at h7
  refine grid_limit (v := fun δ m => tiltRisk a 1 1 δ η m + e*(m*δ))
    (U := fun δ m => tiltUp a η δ m + e*(m*δ)) (c := |η|/a^2*(1+6*e+3*K+1)) (L₀ := L)
    (δ₀ := min δ₀ 1) (by positivity) (by positivity) hL (fun δ => by simp [tiltRisk_zero])
    (fun δ m hδ => ?_) (fun δ m m' hδ => ?_) (fun R => ?_) (fun δ q m hδ hq => ?_)
    (fun m D hD => ?_) (fun δ m hδ hδ1 hm => ?_)
  · have h1 := (abs_le.1 (tiltRisk_near ha hδ η m)).1
    have h2 := modelRisk_nonneg 1 zero_le_one hδ.le m
    linarith
  · have h := tiltRisk_add ha hδ η m m'
    push_cast
    linarith
  · refine ⟨|R|^3/12 + 1 + 2*(e * |R|), fun δ m hδ hR => ?_⟩
    have h1 := (abs_le.1 (tiltRisk_near ha hδ η m)).2
    have hR' : m*δ ≤ |R| := hR.trans (le_abs_self R)
    have h2 : modelRisk 1 1 δ m ≤ |R|^3/12 + 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [modelRisk_zero]; positivity
      · refine (modelRisk_one_step 1 1 δ hm).trans ?_
        rw [one_pow, one_mul]; gcongr
    have h3 : e*(m*δ) ≤ e * |R| := by gcongr
    linarith
  · have h := tiltRisk_refine ha hδ η hq m
    push_cast
    have : e*(q*m*δ) = e*(m*(q*δ)) := by ring
    linarith
  · have h := tiltUp_continuousAt ha η m hD
    fun_prop
  · have hδ2 : δ ≤ 1 := hδ1.trans (min_le_right _ _)
    have h1 := hK δ m hδ (hδ1.trans (min_le_left _ _)) hm
    have hs : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith)
    have hM : 0 ≤ m*δ := by positivity
    have h2 : δ/a^2*((1+6*e)*(m*δ) + 3*modelRisk 1 1 δ m) + m*(δ*√δ/a^2) ≤
        √δ/a^2*((1+6*e)*(m*δ) + 3*(K*(m*δ))) + √δ/a^2*(m*δ) := by
      have h0 := modelRisk_nonneg 1 zero_le_one hδ.le m
      refine add_le_add (by gcongr) (le_of_eq (by ring))
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg η)
    simp only [tiltUp, ← he]
    have h4 : |η| * (√δ/a^2*((1+6*e)*(m*δ) + 3*(K*(m*δ))) + √δ/a^2*(m*δ)) =
        |η|/a^2*(1+6*e+3*K+1)*√δ*(m*δ) := by ring
    linarith

end Mesh

open Mesh

/-- **The tube density exists** (Lemma 14). -/
theorem exists_tubeDensity {a : ℝ} (ha : 0 < a) : ∃ ω : ℝ, 0 ≤ ω ∧ ω ≤ 1/a ∧
    ∀ ϑ : ℝ, 0 < ϑ → ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      |(tiltRisk a 1 1 δ η m - modelRisk 1 1 δ m) / η - ω * (m*δ)| ≤ ϑ * (m*δ) ∧
      |(modelRisk 1 1 δ m - tiltRisk a 1 1 δ (-η) m) / η - ω * (m*δ)| ≤ ϑ * (m*δ) := by
  choose A hA using fun η => tiltRisk_lim ha η
  have hA0 : GridLim (fun δ m => modelRisk 1 1 δ m) (A 0) := by
    simp only [modelRisk_tilt a]; exact hA 0
  -- the difference quotients of the limit on the two sides
  have hpos {η : ℝ} (hη : 0 < η) : 0 ≤ A η - A 0 := by
    have h := ((hA η).add hA0 1 (-1)).nonneg fun δ m hδ => by
      linarith [tiltRisk_ge ha hδ hη.le m]
    linarith
  have hle {η : ℝ} (hη : 0 < η) : A η - A 0 ≤ η/a := by
    have h1 : GridLim (fun δ m => modelRisk 1 1 δ m + η/a*(m*δ) - tiltRisk a 1 1 δ η m)
        (1*(1*A 0+1*(η/a)) + -1*A η) := by
      have h := (hA0.add (gridLim_length (η/a)) 1 1).add (hA η) 1 (-1)
      convert h using 3
      ring
    have h := h1.nonneg fun δ m hδ => by
      have := (abs_le.1 (tiltRisk_near ha hδ η m)).2
      rw [abs_of_pos hη] at this
      linarith
    linarith
  have hcon {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
      (A η - A 0)/η ≤ (A 0 - A (-η'))/η' := by
    have h := ((hA0.add (hA η) (η+η') (-η')).add (hA (-η')) 1 (-η)).nonneg fun δ m hδ => by
      linarith [tiltRisk_concave ha hδ hη.le hη'.le m]
    rw [div_le_div_iff₀ hη hη']
    linarith
  let I := {η : ℝ // 0 < η}
  have hI : Nonempty I := ⟨⟨1, one_pos⟩⟩
  let f : I → ℝ := fun η => (A η.1 - A 0)/η.1
  have hf1 : ∀ η : I, f η ≤ 1/a := fun η => by
    rw [div_le_iff₀ η.2]
    refine (hle η.2).trans (le_of_eq ?_)
    ring
  have hbd : BddAbove (range f) := ⟨1/a, forall_mem_range.2 hf1⟩
  refine ⟨⨆ η, f η, Real.iSup_nonneg fun η => div_nonneg (hpos η.2) η.2.le, ciSup_le hf1,
    fun ϑ hϑ => ?_⟩
  set ω := ⨆ η, f η
  obtain ⟨η, L₀, δ₀, hη, hL₀, hδ₀, hrig⟩ := rigidity ha (show 0 < ϑ/4 by positivity)
  have hη4 : 0 < η*ϑ/8 := by positivity
  obtain ⟨L₁, δ₁, hL₁, hδ₁, h1⟩ := hA η _ hη4
  obtain ⟨L₂, δ₂, hL₂, hδ₂, h2⟩ := hA0 _ hη4
  obtain ⟨L₃, δ₃, hL₃, hδ₃, h3⟩ := hA (-η) _ hη4
  -- rigidity passes to the limit
  have hrig' : (A 0 - A (-η)) - (A η - A 0) ≤ ϑ/4*η := by
    have hlen := gridLim_length (ϑ/4*η)
    by_contra hc
    obtain ⟨L₄, δ₄, hL₄, hδ₄, h4⟩ := ((hA0.add (hA η) 2 (-1)).add (hA (-η)) 1 (-1)) _
      (show 0 < ((A 0 - A (-η)) - (A η - A 0) - ϑ/4*η)/2 by linarith)
    set δ := min δ₀ δ₄
    have hδ : 0 < δ := by positivity
    have e1 := (div_le_iff₀ hδ).1 (Nat.le_ceil (max L₀ L₄/δ))
    set m := ⌈max L₀ L₄/δ⌉₊
    have e2 : 0 < m*δ := (lt_max_of_lt_left hL₀).trans_le e1
    have e3 := hrig δ m hδ (min_le_left _ _) ((le_max_left _ _).trans e1)
    have e4 := (abs_le.1 (h4 δ m hδ (min_le_right _ _) ((le_max_right _ _).trans e1))).1
    nlinarith
  have w1 : (A η - A 0)/η ≤ ω := le_ciSup hbd (⟨η, hη⟩ : I)
  have w2 : ω ≤ (A 0 - A (-η))/η := ciSup_le fun η' => hcon η'.2 hη
  rw [div_le_iff₀ hη] at w1
  rw [le_div_iff₀ hη] at w2
  refine ⟨η, max L₁ (max L₂ L₃), min δ₁ (min δ₂ δ₃), hη, by positivity, by positivity,
    fun δ m hδ hδ' hm => ?_⟩
  have k1 := abs_le.1 (h1 δ m hδ (hδ'.trans (min_le_left _ _)) ((le_max_left _ _).trans hm))
  have k2 := abs_le.1 (h2 δ m hδ (hδ'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (((le_max_left _ _).trans (le_max_right _ _)).trans hm))
  have k3 := abs_le.1 (h3 δ m hδ (hδ'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (((le_max_right _ _).trans (le_max_right _ _)).trans hm))
  set M := m*δ
  have hM : 0 ≤ M := by positivity
  have j1 := mul_le_mul_of_nonneg_right w1 hM
  have j2 := mul_le_mul_of_nonneg_right w2 hM
  have j3 := mul_le_mul_of_nonneg_right hrig' hM
  have j4 : 0 ≤ ϑ*η*M := by positivity
  have key (x : ℝ) (hx : |x - ω*η*M| ≤ ϑ*η*M) : |x/η - ω*M| ≤ ϑ*M := by
    have : x/η - ω*M = (x - ω*η*M)/η := by field_simp
    rw [this, abs_div, abs_of_pos hη, div_le_iff₀ hη]
    linarith
  constructor
  · refine key _ (abs_le.2 ⟨?_, ?_⟩) <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · refine key _ (abs_le.2 ⟨?_, ?_⟩) <;> linarith [k3.1, k3.2, k2.1, k2.2]

/-- The tube density: long-run tube mass per length of near-optimal partitions. -/
def tubeDensity (a : ℝ) : ℝ := if ha : 0 < a then (exists_tubeDensity ha).choose else 0

/-- **Scaling** (Lemma 15). -/
theorem tiltRisk_scale {a a₁ b t : ℝ} (hb : 0 < b) (ht : 0 < t) (h1 : b*t^3 = a₁^2) (ha₁ : 0 < a₁)
    (δ η : ℝ) (m : ℕ) : tiltRisk a a₁ b δ η m =
      b * tiltRisk (a * (t^2/a₁)) 1 1 (t*δ) (η * (t/a₁)) m := by
  set r := t^2/a₁ with hr
  have hr0 : 0 < r := by positivity
  have hsq : √(1*(t*δ)) = r*√(b*δ) := by
    have h2 : t = r^2*b := by
      rw [hr, div_pow, ← h1]; field_simp
    rw [one_mul]
    conv_lhs => rw [h2, mul_assoc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
  have htri (x : ℝ) : tri (a*r) (r*x) = tri a x / r := by
    unfold tri
    rw [abs_mul, abs_of_pos hr0, mul_comm a r, mul_div_mul_left _ _ hr0.ne', mul_comm r a, div_div]
  clear_value r
  rw [tiltRisk, tiltRisk, ← integral_const_mul]
  congr 1
  ext g
  rw [← opt_smul _ hb.le]
  congr 1
  ext i j
  have hcost : modelCost a₁ b δ g i j = b * modelCost 1 1 (t*δ) g i j := by
    unfold modelCost; rw [← h1]; ring
  have htube : tubeStep (a*r) 1 1 (t*δ) g i j = t*δ/r * ∑ l ∈ Finset.Ico i j, tri a
      (√(b*δ) * ((∑ p ∈ Finset.Ico i l, g p) -
        ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, g p) -
      a₁/2 * (((l:ℝ)-i)*δ) * (((j:ℝ)-l)*δ)) := by
    unfold tubeStep
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : r*a₁ = t^2 := by rw [hr]; field_simp
    have h4 (x : ℝ) : t*δ/r * tri a x = 1*(t*δ) * tri (a*r) (r*x) := by rw [htri]; ring
    rw [hsq, h4]
    congr 2
    linear_combination ((((l:ℝ)-i)*δ*(((j:ℝ)-l)*δ))/2) * h3
  have h5 : t/a₁*(t*δ/r) = δ := by rw [hr]; field_simp
  rw [hcost, htube, tubeStep]
  generalize ∑ l ∈ Finset.Ico i j, tri a _ = X
  linear_combination (-(b*η*X)) * h5

end OracleCount.SharpCount
