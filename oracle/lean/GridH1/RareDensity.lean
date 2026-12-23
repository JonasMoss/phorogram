module

public import H1Counts.Local
public import GridH1.RareSample

/-! # Rare sets on an interval where the density is bounded below

Let lo ≤ f ≤ hi on [A,B] and let m be the mass of [A,B]. The empirical process on [A,B] is
`localDev`, the mass error from A times √(n/m), with jump size 1/√(n m). The time in probability
coordinates is (F(x) - F(A))/m. This map changes lengths by factors between lo/m and hi/m, and it
changes the energy of a curve by at most the factor m/lo. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {lo hi A B x : ℝ} {S : Set ℝ} {w : ℝ → ℝ}

/-- The mass of the interval. -/
abbrev intMass (f : ℝ → ℝ) (A B : ℝ) : ℝ := prim f B - prim f A

/-- The size of one jump. -/
abbrev jumpSize (n : ℕ) (m : ℝ) : ℝ := 1/√((n:ℝ)*m)

/-- The mass error on [A,x) in units of its standard deviation on the whole interval. -/
def localDev (f : ℝ → ℝ) (X : Fin n → ℝ) (A B x : ℝ) : ℝ :=
  √((n:ℝ)/intMass f A B) * massErr f X A x

/-- The deviation is the rescaled path of the window, at the time that belongs to x. -/
theorem localDev_eq (hD : Dens f g) (s : Spot f lo hi A B) (hm : 0 < intMass f A B) (hn : 0 < n)
    (hX : Reg f X) (hA : ∀ i, X i ≠ A) (hx : x ∈ Ioc A B) :
    preState (jumpSize n (intMass f A B)) (windowJumps (prim f A) (intMass f A B) (times f X))
      ((prim f x - prim f A)/intMass f A B) = localDev f X A B x := by
  set m := intMass f A B
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hxI : x ∈ Icc A B := Ioc_subset_Icc_self hx
  have hAI : A ∈ Icc A B := left_mem_Icc.mpr s.lt.le
  have hle : prim f x ≤ prim f A + m := by
    simp only [m, intMass]; linarith [hD.mono hx.2]
  have hinj : Function.Injective (times f X).2 := hX.inj
  -- the jumps before x
  have hsum : (∑ r ∈ windowJumps (prim f A) m (times f X),
      if r < (prim f x - prim f A)/m then (1:ℝ) else 0) = n * sampleMass X A x := by
    rw [windowJumps, ite_eq_left hinj, Finset.sum_image (fun i _ j _ h => hinj (by
      have := (div_left_inj₀ hm.ne').mp h; linarith)), Finset.sum_filter, sampleMass,
      mul_div_cancel₀ _ hn0.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if prim f (X i) ∈ Ioc (prim f A) (prim f A + m) then
      (if (prim f (X i) - prim f A)/m < (prim f x - prim f A)/m then (1:ℝ) else 0) else 0) = _
    have h1 : (prim f (X i) - prim f A)/m < (prim f x - prim f A)/m ↔ X i < x := by
      rw [div_lt_div_iff_of_pos_right hm, sub_lt_sub_iff_right, hD.lt_iff (s.fpos hxI)]
    have h2 : prim f A < prim f (X i) ↔ A ≤ X i := by
      rw [hD.lt_iff' (s.fpos hAI)]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hA i).symm⟩
    simp only [h1]
    by_cases h3 : X i < x
    · have h4 : prim f (X i) ≤ prim f A + m := (hD.mono h3.le).trans hle
      by_cases h5 : A ≤ X i
      · rw [ite_eq_left ⟨h2.mpr h5, h4⟩, ite_eq_left h3, ite_eq_left ⟨h5, h3⟩]
      · rw [ite_eq_right (fun h => h5 (h2.mp h.1)), ite_eq_right (fun h => h5 h.1)]
    · simp [h3]
  have hroot : √((n:ℝ)*m) = m * √((n:ℝ)/m) := by
    rw [show (n:ℝ)*m = m^2*(n/m) by field_simp, sqrt_mul (sq_nonneg m), sqrt_sq hm.le]
  have hr : 0 < √((n:ℝ)/m) := sqrt_pos.mpr (by positivity)
  have hr2 : √((n:ℝ)/m) * √((n:ℝ)/m) * m = n := by
    rw [mul_self_sqrt (by positivity)]; field_simp
  unfold preState localDev massErr jumpSize
  rw [hsum, hroot]
  change _ = √((n:ℝ)/m) * _
  field_simp
  linear_combination (-(sampleMass X A x)) * hr2

/-- The distribution function stretches lengths at least by lo. -/
theorem volume_le_image (hD : Dens f g) (s : Spot f lo hi A B) {E : Set ℝ} (hE : E ⊆ Icc A B) :
    lo * volume.real E ≤ volume.real (prim f '' E) := by
  let Y := toMeasurable volume (prim f '' E)
  let s' := prim f ⁻¹' Y ∩ Icc A B
  have hY : MeasurableSet Y := measurableSet_toMeasurable _ _
  have hs' : MeasurableSet s' := ((prim_cont hD.cont).measurable hY).inter measurableSet_Icc
  have hsub : E ⊆ s' := fun x hx => ⟨subset_toMeasurable _ _ (mem_image_of_mem _ hx), hE hx⟩
  have hfin : volume (prim f '' E) ≠ ⊤ := by
    refine ((measure_mono (?_ : prim f '' E ⊆ Icc (prim f A) (prim f B))).trans_lt
      measure_Icc_lt_top).ne
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hD.mono (hE hx).1, hD.mono (hE hx).2⟩
  have h1 : ENNReal.ofReal lo * volume s' ≤ volume (prim f '' E) := by
    calc ENNReal.ofReal lo * volume s' = ∫⁻ _ in s', ENNReal.ofReal lo := by simp
      _ ≤ ∫⁻ x in s', ENNReal.ofReal (f x) := setLIntegral_mono' hs' fun x hx =>
          ENNReal.ofReal_le_ofReal (s.lower x hx.2)
      _ = volume (prim f '' s') := hD.volume_image hs'
      _ ≤ volume Y := measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)
      _ = _ := measure_toMeasurable _
  have h2 := ENNReal.toReal_mono hfin ((mul_le_mul_right (measure_mono hsub) _).trans h1)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal s.pos.le] at h2

/-- The distribution function stretches lengths at most by hi. -/
theorem image_le_volume (hD : Dens f g) (s : Spot f lo hi A B) {E : Set ℝ} (hE : E ⊆ Icc A B) :
    volume.real (prim f '' E) ≤ hi * volume.real E := by
  let s' := toMeasurable volume E ∩ Icc A B
  have hs' : MeasurableSet s' := (measurableSet_toMeasurable _ _).inter measurableSet_Icc
  have hsub : E ⊆ s' := fun x hx => ⟨subset_toMeasurable _ _ hx, hE hx⟩
  have hfin : volume E ≠ ⊤ := ((measure_mono hE).trans_lt measure_Icc_lt_top).ne
  have h1 : volume (prim f '' E) ≤ ENNReal.ofReal hi * volume E := by
    calc volume (prim f '' E) ≤ volume (prim f '' s') := measure_mono (image_mono hsub)
      _ = ∫⁻ x in s', ENNReal.ofReal (f x) := (hD.volume_image hs').symm
      _ ≤ ∫⁻ _ in s', ENNReal.ofReal hi := setLIntegral_mono' hs' fun x hx =>
          ENNReal.ofReal_le_ofReal (s.upper x hx.2)
      _ = ENNReal.ofReal hi * volume s' := by simp
      _ ≤ _ := mul_le_mul_right ((measure_mono inter_subset_left).trans_eq
          (measure_toMeasurable _)) _
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal s.hi_pos.le] at h2

/-- Lengths after the affine change to the unit interval. -/
theorem volume_affine {a m : ℝ} (hm : 0 < m) (Y : Set ℝ) :
    volume.real ((fun t => a + m*t) ⁻¹' Y) = volume.real Y / m := by
  have h1 : (fun t => a + m*t) ⁻¹' Y = (m * ·) ⁻¹' ((a + ·) ⁻¹' Y) := rfl
  rw [measureReal_def, h1, Real.volume_preimage_mul_left hm.ne', measure_preimage_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hm),
    ← measureReal_def, div_eq_inv_mul]

/-- A curve on [A,B] read in the time of the window. Its energy grows at most by m/lo. -/
theorem curve_in_time (hD : Dens f g) (s : Spot f lo hi A B) (hm : 0 < intMass f A B)
    (hw : HasEnergyOn w A B (lo/intMass f A B)) :
    ∃ u : ℝ → ℝ, HasEnergyOn u 0 1 1 ∧
      ∀ x ∈ Icc A B, u ((prim f x - prim f A)/intMass f A B) = w x := by
  set m := intMass f A B
  have hinv : ∀ t ∈ Icc (0:ℝ) 1, ∃ x ∈ Icc A B, prim f x = prim f A + m*t := by
    intro t ht
    refine intermediate_value_Icc s.lt.le (prim_cont hD.cont).continuousOn ⟨?_, ?_⟩
    · linarith [mul_nonneg hm.le ht.1]
    · have := mul_le_mul_of_nonneg_left ht.2 hm.le
      simp only [m, intMass] at this ⊢; linarith
  choose! ψ hψ hψ' using hinv
  have hlt {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (h : p ≤ q) : ψ p ≤ ψ q := by
    by_contra! hn
    have h1 := hD.prim_lt hn (Or.inl (s.fpos (hψ q hq)))
    rw [hψ' p hp, hψ' q hq] at h1
    linarith [mul_le_mul_of_nonneg_left h hm.le]
  refine ⟨fun t => w (ψ t), ⟨zero_le_one, fun {ι} _ p q h => ?_⟩, fun x hx => ?_⟩
  · have hp (i) : p i ∈ Icc (0:ℝ) 1 := ⟨h.left i, (h.lt i).le.trans (h.right i)⟩
    have hq (i) : q i ∈ Icc (0:ℝ) 1 := ⟨(h.left i).trans (h.lt i).le, h.right i⟩
    have hpq (i) : ψ (p i) < ψ (q i) := by
      refine lt_of_le_of_ne (hlt (hp i) (hq i) (h.lt i).le) fun he => ?_
      have h1 := congrArg (prim f) he
      rw [hψ' _ (hp i), hψ' _ (hq i)] at h1
      linarith [mul_lt_mul_of_pos_left (h.lt i) hm]
    have hd : DisjointIntervals A B (fun i => ψ (p i)) (fun i => ψ (q i)) :=
      ⟨fun i => (hψ _ (hp i)).1, hpq, fun i => (hψ _ (hq i)).2, fun i j hij =>
        (h.sep hij).imp (fun h' => hlt (hq i) (hp j) h') (fun h' => hlt (hq j) (hp i) h')⟩
    have hterm (i) : (w (ψ (q i)) - w (ψ (p i)))^2/(q i - p i) ≤
        m/lo * ((w (ψ (q i)) - w (ψ (p i)))^2/(ψ (q i) - ψ (p i))) := by
      have h1 := (s.time hD.cont zero_le_one (hψ _ (hp i)).1 (hpq i).le (hψ _ (hq i)).2).1
      rw [one_mul, one_mul, one_mul, hψ' _ (hp i), hψ' _ (hq i)] at h1
      have h2 : 0 < q i - p i := sub_pos.mpr (h.lt i)
      have h3 : 0 < ψ (q i) - ψ (p i) := sub_pos.mpr (hpq i)
      have hlo := s.pos
      rw [div_mul_div_comm, div_le_div_iff₀ h2 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (w (ψ (q i)) - w (ψ (p i))))]
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [← Finset.mul_sum]
    have hlo := s.pos
    refine (mul_le_mul_of_nonneg_left (hw.bound hd) (by positivity)).trans_eq ?_
    field_simp
  · have ht : (prim f x - prim f A)/m ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr (hD.mono hx.1)) hm.le, (div_le_one hm).mpr ?_⟩
      simp only [m, intMass]; linarith [hD.mono hx.2]
    have h1 := hψ' _ ht
    rw [mul_div_cancel₀ _ hm.ne', add_sub_cancel] at h1
    have h2 : ψ ((prim f x - prim f A)/m) = x := by
      rcases lt_trichotomy (ψ ((prim f x - prim f A)/m)) x with h | h | h
      · exact absurd h1 (hD.prim_lt h (Or.inr (s.fpos hx))).ne
      · exact h
      · exact absurd h1 (hD.prim_lt h (Or.inl (s.fpos hx))).ne'
    change w _ = _
    rw [h2]

end OracleCount.GridH1
