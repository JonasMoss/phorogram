module

public import CountClt.Glue
public import CountClt.PoissonWindow
public import CountClt.Sorted
import Mathlib.Tactic

/-! # Bounds that depend on the counts only

A bound Y for statistics of the counts can use the order of the observations. Take the least value
of Y over all orders. This is a bound with the same moments, and it is a function of the counts in
the support of the law (`moments_field`). So it can be used in the model with blocks. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

/-! ### Statistics that do not use the order -/

theorem countIn_perm {n : ℕ} (S : Set ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    countIn S (draw n (x ∘ σ)) = countIn S (draw n x) := by
  classical
  exact Equiv.sum_comp σ fun i => if x i ∈ S then (1:ℕ) else 0

/-- The sorted data, if there are n of them. -/
def orderList (n : ℕ) (w : Batch) (i : Fin n) : ℝ :=
  if h : w.1 = n then (w.2 ∘ Tuple.sort w.2) (Fin.cast h.symm i) else 0

theorem order_draw {n : ℕ} (x : Fin n → ℝ) : orderList n (draw n x) = x ∘ Tuple.sort x := by
  ext i; simp [orderList, draw]; rfl

theorem size_field (n : ℕ) : MeasurableSet[countField univ] {w : Batch | w.1 = n} := by
  have h := countIn_field MeasurableSet.univ (subset_refl (univ : Set ℝ))
    (measurableSet_singleton n)
  convert h using 1
  ext w; simp [countIn]

theorem order_field (n : ℕ) : Measurable[countField univ] (orderList n) := by
  let _ : MeasurableSpace Batch := countField univ
  refine Measurable.of_eval fun i => measurable_of_Iic fun t => ?_
  have h1 : MeasurableSet {w : Batch | (i:ℕ) < countIn (Iic t) w} :=
    countIn_field measurableSet_Iic (subset_univ _) (measurableSet_Ioi (a := (i:ℕ)))
  have e : (fun w => orderList n w i) ⁻¹' Iic t =
      ({w | w.1 = n} ∩ {w | (i:ℕ) < countIn (Iic t) w}) ∪ ({w | w.1 = n}ᶜ ∩ {_w | 0 ≤ t}) := by
    ext w
    by_cases h : w.1 = n
    · obtain ⟨m, x⟩ := w
      obtain rfl : m = n := h
      have h2 := Tuple.lt_card_le_iff_apply_le_of_monotone (f := x ∘ Tuple.sort x) (a := t) (j := i)
        (Tuple.monotone_sort x)
      have h3 : countIn (Iic t) (⟨m, x⟩ : Batch) =
          (Finset.univ.filter fun j => (x ∘ Tuple.sort x) j ≤ t).card := by
        classical
        have h5 := countIn_perm (Iic t) x (Tuple.sort x)
        change _ = countIn (Iic t) (⟨m, x⟩ : Batch) at h5
        rw [← h5, countIn]
        simp [draw]; rfl
      have h4 : orderList m ⟨m, x⟩ = x ∘ Tuple.sort x := order_draw x
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff,
        not_true_eq_false, false_and, or_false, true_and, h4, h3]
      exact h2.symm
    · simp [orderList, h]
  rw [e]
  exact ((size_field n).inter h1).union ((size_field n).compl.inter (MeasurableSet.const _))

/-- A measurable statistic that does not use the order is a function of the counts. -/
theorem field_of_perm {α : Type*} [MeasurableSpace α] {Φ : Batch → α} (hΦ : Measurable Φ)
    (hs : ∀ n (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), Φ (draw n (x ∘ σ)) = Φ (draw n x)) :
    Measurable[countField univ] Φ := by
  intro E hE
  have e : Φ ⁻¹' E = ⋃ n, {w | w.1 = n} ∩ orderList n ⁻¹' (draw n ⁻¹' (Φ ⁻¹' E)) := by
    ext ⟨m, x⟩
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
    have h4 : orderList m ⟨m, x⟩ = x ∘ Tuple.sort x := order_draw x
    rw [h4, hs]; rfl
  rw [e]
  exact @MeasurableSet.iUnion _ _ (countField _) _ _ fun n =>
    @MeasurableSet.inter _ (countField _) _ _ (size_field n)
      (order_field n (measurable_draw n (hΦ hE)))

/-! ### A new order -/

/-- Change the order of the observations. -/
def shuffle (ρ : ∀ n, Equiv.Perm (Fin n)) (w : Batch) : Batch := draw w.1 (w.2 ∘ ρ w.1)

theorem shuffle_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (ρ : ∀ n, Equiv.Perm (Fin n)) :
    MeasurePreserving (shuffle ρ) (poissonSample μ r) (poissonSample μ r) := by
  have h1 (n : ℕ) : MeasurePreserving (fun x : Fin n → ℝ => x ∘ ρ n) (iidLaw μ n) (iidLaw μ n) := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin n => μ) (ρ n).symm
    unfold iidLaw
    convert h using 1
    ext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hm : Measurable (shuffle ρ) := measurable_batch fun n =>
    (measurable_draw n).comp (h1 n).measurable
  refine ⟨hm, ?_⟩
  ext E hE
  rw [Measure.map_apply hm hE, poissonSample, Measure.sum_apply _ (hm hE), Measure.sum_apply _ hE]
  refine tsum_congr fun n => ?_
  rw [smul_apply, smul_apply, Measure.map_apply (measurable_draw n) (hm hE),
    Measure.map_apply (measurable_draw n) hE,
    ← (h1 n).measure_preimage (measurable_draw n hE).nullMeasurableSet]
  rfl

/-! ### The data in the support -/

theorem inside_field {A : Set ℝ} (hA : MeasurableSet A) :
    @Measurable _ _ (countField A) (countField univ) (inside A) := by
  refine @measurable_comap_iff _ _ _ (countField A) _ _ _ |>.mpr ?_
  let _ : MeasurableSpace Batch := countField A
  refine Measurable.of_eval fun S => ?_
  have e : (fun w => countIn S.1 (inside A w)) = countIn (S.1 ∩ A) :=
    funext fun w => countIn_inside A S.1 w
  change Measurable fun w => countIn S.1 (inside A w)
  rw [e]
  exact countIn_field (S.2.1.inter hA) inter_subset_right

theorem ae_inside {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ≥0} {A : Set ℝ}
    (hA : MeasurableSet A) (h0 : μ Aᶜ = 0) :
    ∀ᵐ w ∂poissonSample μ r, ∀ S, countIn S (inside A w) = countIn S w := by
  have h1 : ∀ᵐ w ∂poissonSample μ r, countIn Aᶜ w = 0 := by
    refine ae_poissonSample (measurable_countIn hA.compl (measurableSet_singleton 0)) fun n => ?_
    have h2 (i : Fin n) : ∀ᵐ x ∂iidLaw μ n, x i ∈ A :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae (p := (· ∈ A)) h0
    filter_upwards [ae_all_iff.mpr h2] with x hx
    simp [countIn, draw, hx]
  filter_upwards [h1] with w hw S
  rw [countIn_inside]
  have h3 : countIn (S \ A) w = 0 := by
    have : countIn (S \ A) w ≤ countIn Aᶜ w := by
      unfold countIn
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h4 : w.2 i ∈ S <;> by_cases h5 : w.2 i ∈ A <;> simp [h4, h5]
    omega
  have h4 : countIn S w = countIn (S ∩ A) w + countIn (S \ A) w := by
    rw [← countIn_union (disjoint_sdiff_right.mono_left inter_subset_right), inter_union_sdiff]
  omega

/-! ### The bound -/

/-- **A bound that is a function of the counts.** H w y means that y is a bound for the statistics
of the counts of w in A. -/
theorem moments_field {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ≥0} {A : Set ℝ}
    (hA : MeasurableSet A) (h0 : μ Aᶜ = 0) {H : Batch → ℝ → Prop}
    (hH : ∀ w w' y, (∀ S, MeasurableSet S → S ⊆ A → countIn S w' = countIn S w) → H w y → H w' y)
    {Y : Batch → ℝ} {M : ℕ → ℝ} (hY : Moments (poissonSample μ r) Y M)
    (h : ∀ᵐ w ∂poissonSample μ r, H w (Y w)) :
    ∃ Z : Batch → ℝ, Measurable[countField A] Z ∧ Moments (poissonSample μ r) Z M ∧
      ∃ N : Set Batch, MeasurableSet[countField A] N ∧ poissonSample μ r N = 0 ∧
        ∀ w ∉ N, H w (Z w) := by
  set P := poissonSample μ r
  -- the least value over all orders
  let Z₀ (w : Batch) : ℝ := ⨅ σ : Equiv.Perm (Fin w.1), Y (draw w.1 (w.2 ∘ σ))
  have mp (n : ℕ) (σ : Equiv.Perm (Fin n)) : Measurable fun x : Fin n → ℝ => x ∘ σ :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have mZ : Measurable Z₀ := measurable_batch fun n =>
    Measurable.iInf fun σ => hY.meas.comp ((measurable_draw n).comp (mp n σ))
  have sZ (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Z₀ (draw n (x ∘ σ)) = Z₀ (draw n x) :=
    (Equiv.mulLeft σ).iInf_congr fun ρ => rfl
  have fZ := field_of_perm mZ sZ
  have lZ (w : Batch) : Z₀ w ≤ Y w :=
    ciInf_le (f := fun σ : Equiv.Perm (Fin w.1) => Y (draw w.1 (w.2 ∘ σ)))
      (Set.finite_range _).bddBelow 1
  -- the exceptional set
  obtain ⟨N₀, hN₀, mN₀, zN₀⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let N₁ : Set Batch := {w | ∃ σ : Equiv.Perm (Fin w.1), draw w.1 (w.2 ∘ σ) ∈ N₀}
  have mN₁ : MeasurableSet N₁ := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
    have e : Sigma.mk n ⁻¹' N₁ =
        ⋃ σ : Equiv.Perm (Fin n), (fun x : Fin n → ℝ => x ∘ σ) ⁻¹' (draw n ⁻¹' N₀) := by
      ext x; simp [N₁]
    change MeasurableSet (Sigma.mk n ⁻¹' N₁)
    rw [e]
    exact MeasurableSet.iUnion fun σ => mp n σ (measurable_draw n mN₀)
  have fN₁ : MeasurableSet[countField univ] N₁ := by
    have h1 := field_of_perm (Φ := fun w => w ∈ N₁) mN₁.mem fun n x σ => propext
      ⟨fun ⟨(ρ : Equiv.Perm (Fin n)), hρ⟩ => ⟨(σ*ρ : Equiv.Perm (Fin n)), hρ⟩,
        fun ⟨(ρ : Equiv.Perm (Fin n)), hρ⟩ => ⟨(σ⁻¹*ρ : Equiv.Perm (Fin n)), by
          change draw n (x ∘ σ ∘ ⇑(σ⁻¹*ρ)) ∈ N₀
          have : ⇑σ ∘ ⇑(σ⁻¹*ρ) = ρ := by ext i; simp
          rw [this]; exact hρ⟩⟩
    exact (@measurable_mem _ _ (countField univ)).mp h1
  have zN₁ : P N₁ = 0 := by
    let ρ (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) : Equiv.Perm (Fin m) :=
      if h : m = n then h ▸ σ else 1
    have hs : N₁ ⊆ ⋃ n, ⋃ σ : Equiv.Perm (Fin n), shuffle (ρ n σ) ⁻¹' N₀ := by
      rintro ⟨n, x⟩ ⟨σ, hσ⟩
      refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨σ, ?_⟩⟩
      simpa [shuffle, ρ] using hσ
    refine measure_mono_null hs (measure_iUnion_null fun n => measure_iUnion_null fun σ => ?_)
    rw [(shuffle_preserving μ r _).measure_preimage mN₀.nullMeasurableSet, zN₀]
  -- the data in A
  have hae := ae_inside (r := r) hA h0
  have eZ : ∀ᵐ w ∂P, Z₀ (inside A w) = Z₀ w := by
    filter_upwards [hae] with w hw
    exact field_congr fZ fun S _ _ => hw S
  have mw := inside_field hA
  have fZ' : Measurable[countField A] fun w => Z₀ (inside A w) :=
    @Measurable.comp _ _ _ (countField A) (countField univ) _ _ _ fZ mw
  refine ⟨fun w => Z₀ (inside A w), fZ', ?_, inside A ⁻¹' N₁, mw fN₁, ?_, fun w hw => ?_⟩
  · have n0 (w : Batch) : 0 ≤ Z₀ w := Real.iInf_nonneg fun σ => hY.nonneg _
    have m' : Measurable fun w => Z₀ (inside A w) := fZ'.mono (countField_le _) le_rfl
    have le (k : ℕ) : ∀ᵐ w ∂P, Z₀ (inside A w)^k ≤ Y w^k := by
      filter_upwards [eZ] with w hw
      rw [hw]; exact pow_le_pow_left₀ (n0 w) (lZ w) k
    have i' (k : ℕ) : Integrable (fun w => Z₀ (inside A w)^k) P := by
      refine (hY.int k).mono' (m'.pow_const k).aestronglyMeasurable ?_
      filter_upwards [le k] with w hw
      rwa [Real.norm_of_nonneg (pow_nonneg (n0 _) k)]
    exact ⟨m', fun w => n0 _, i', fun k => (integral_mono_ae (i' k) (hY.int k) (le k)).trans
      (hY.le k)⟩
  · refine (measure_congr ?_).trans zN₁
    filter_upwards [hae] with w hw
    have h1 : (inside A w ∈ N₁) = (w ∈ N₁) :=
      field_congr (α := Prop) (A := univ)
        ((@measurable_mem _ _ (countField univ)).mpr fN₁)
        fun S _ _ => hw S
    exact iff_of_eq h1
  · set v := inside A w with hv
    obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite
      (f := fun σ : Equiv.Perm (Fin v.1) => Y (draw v.1 (v.2 ∘ σ)))
    have h1 : draw v.1 (v.2 ∘ σ) ∉ N₀ := fun h' => hw ⟨σ, h'⟩
    have h2 : H (draw v.1 (v.2 ∘ σ)) (Y (draw v.1 (v.2 ∘ σ))) := by
      by_contra h3; exact h1 (hN₀ h3)
    refine hH _ w _ (fun S _ hSA => ?_) (hσ ▸ h2)
    rw [countIn_perm]
    change _ = countIn S v
    rw [hv, countIn_inside, inter_eq_left.mpr hSA]

end OracleCount.CLT
