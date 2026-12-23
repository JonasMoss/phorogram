module

public import SharpCount.UnitCells

/-! Lemma 5(3). A fixed small set of times contains few up-crossings of any curve of energy one.
The coarse quantity of `level_event` is a sum of finitely many tests against constants, each with
small variance because the set is small. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {ε y β : ℝ} {m : ℕ} {s : Finset ℝ} {D : Set ℝ} {u v : ℝ → ℝ}

/-- A curve of energy one that comes close to a bounded path is bounded. -/
theorem curve_bound (hu : HasEnergyOn u 0 1 1)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |preState ε s t| ≤ 8*y) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (h : |preState ε s p - u p| ≤ 1) : ∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ 8*y + 2 := by
  intro t ht
  have h1 : |u t - u p| ≤ 1 := by
    have h2 := hu.oscillation_sq hp ht
    have h3 : |t - p| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hp.1, hp.2]
    nlinarith [abs_nonneg (u t - u p)]
  have h2 := abs_le.mp (hb p hp)
  have h3 := abs_le.mp h
  have h4 := abs_le.mp h1
  rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem exists_ups (h : unitUps ε β s u D ≠ 0) :
    ∃ p ∈ s, preState ε s p - u p ∈ Ioc (-ε) 0 := by
  rw [unitUps_eq] at h
  obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp h
  obtain ⟨h1, -, h2, -⟩ := Finset.mem_filter.mp hp
  exact ⟨p, h1, h2⟩

/-- An up-crossing forces the curve to be bounded. -/
theorem ups_bound (hu : HasEnergyOn u 0 1 1) (he1 : ε ≤ 1)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hb : ∀ t ∈ Icc (0:ℝ) 1, |preState ε s t| ≤ 8*y)
    (h : unitUps ε β s u D ≠ 0) : ∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ 8*y + 2 := by
  obtain ⟨p, h1, h2⟩ := exists_ups h
  refine curve_bound hu hb (Ico_subset_Icc_self (hs p h1)) ?_
  rw [abs_le]; constructor <;> linarith [h2.1, h2.2]

/-- Enough grid values for bounded curves. -/
theorem grid_bound (m : ℕ) (Y : ℝ) (hv : ∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ 3*width m/4)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ Y) :
    ∀ t ∈ Ico (0:ℝ) 1, |v t| ≤ (⌈8*(Y+1)/width m⌉₊ : ℕ) * width m / 8 := by
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  have hw := width_pos m
  have hw1 : width m ≤ 1 := (width_anti.antitone (Nat.zero_le m)).trans_eq (by simp [width])
  have h1 := abs_le.mp (hv t ht')
  have h2 := abs_le.mp (hu t ht')
  have h3 : |v t| ≤ Y + 1 := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 := (div_le_iff₀ hw).mp (Nat.le_ceil (8*(Y+1)/width m))
  linarith

theorem measurable_sign (b : ℝ) : Measurable (fun x : ℝ => if b < x then (1:ℝ) else 0) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    measurable_const

universe w

/-- Lemma 5(3): few up-crossings in a small deterministic set. -/
theorem unit_small {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ δ₀ ε₀ : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∀ D : Set ℝ, MeasurableSet D → Weight (ind D) → volume.real (D ∩ Ico 0 1) ≤ δ₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      ε * (unitUps ε 0 (τ ω) u D : ℝ) ≤ δ := by
  obtain ⟨θ, y, m, hθ, hy, h⟩ := level_event.{w} (half_pos hδ) (half_pos hν)
  obtain ⟨ε₀, hε₀, h⟩ := h m le_rfl
  let N : ℝ := 2^(2*m+5)
  have hN : 0 < N := by positivity
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  let K := ⌈8*(16*y+2+1)/width m⌉₊
  obtain ⟨x, hx1, hx⟩ := exp_small (2 + 2*(N*((2*K+1)*2))) (half_pos hν)
  have hx0 := zero_lt_one.trans_le hx1
  obtain ⟨δ₀, hδ₀, ε₁, hε₁, hbd⟩ := boundary_small hx0 (show 0 < δ/6/N by positivity)
  refine ⟨δ₀, min ε₀ ε₁, hδ₀, by positivity, ?_⟩
  intro Ω _ P _ ε τ hM hsmall D hD hW hDδ
  obtain ⟨he₀, he₁⟩ := lt_min_iff.mp hsmall
  have he := hM.positive
  let D' := (fun t : ℝ => 1 - t) ⁻¹' D
  have hD' : MeasurableSet D' := (by fun_prop : Measurable (fun t : ℝ => 1 - t)) hD
  have hW' : Weight (ind D') := by unfold D'; rw [ind_reflect]; exact hW.reflect
  have hsign : ∀ t : ℝ, |(if 0 < t then (1:ℝ) else 0)| ≤ 1 := by intro t; split <;> simp
  obtain ⟨G₀, hg₀, hp₀, σ, hσ, hσ'⟩ := hM.reverse
  obtain ⟨G, g1, p1, q1⟩ := h hM he₀ D hW
  obtain ⟨S₀, g2, p2, q2⟩ := ind_test hM hW hD hδ₀ hDδ hx0
  obtain ⟨S₁, g3, p3, q3⟩ := cell_event hM hW hD hδ₀ hDδ hx0 (fewBreaks_sign 0)
    (measurable_sign 0) hsign m K
  obtain ⟨S₂, g4, p4, q4⟩ := cell_event hσ hW' hD' hδ₀ ((volume_reflect hD).trans_le hDδ) hx0
    (fewBreaks_sign 0) (measurable_sign 0) hsign m K
  refine ⟨(((G₀ ∩ G) ∩ S₀) ∩ S₁) ∩ S₂, (((hg₀.inter g1).inter g2).inter g3).inter g4, ?_, ?_⟩
  · have hp0 : P.real G₀ᶜ = 0 := by simp [measureReal_def, hp₀]
    simp only [compl_inter]
    have u1 := measureReal_union_le (μ := P) (((G₀ᶜ ∪ Gᶜ) ∪ S₀ᶜ) ∪ S₁ᶜ) S₂ᶜ
    have u2 := measureReal_union_le (μ := P) ((G₀ᶜ ∪ Gᶜ) ∪ S₀ᶜ) S₁ᶜ
    have u3 := measureReal_union_le (μ := P) (G₀ᶜ ∪ Gᶜ) S₀ᶜ
    have u4 := measureReal_union_le (μ := P) G₀ᶜ Gᶜ
    change _ ≤ N * _ at p3 p4
    linarith
  · rintro ω ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩ u hu
    obtain ⟨hτ, hb, h1⟩ := q1 ω a1
    by_cases h0 : unitUps ε 0 (τ ω) u D = 0
    · rw [h0, Nat.cast_zero, mul_zero]; exact hδ.le
    have hub := ups_bound hu hM.small hτ hb h0
    have hU := energy_reflect hu (preState ε (τ ω) 1)
    have hUb : ∀ t ∈ Icc (0:ℝ) 1, |preState ε (τ ω) 1 - u (1-t)| ≤ 16*y + 2 := by
      intro t ht
      have h2 := hub (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact (abs_sub _ _).trans (by linarith [hb 1 (right_mem_Icc.mpr zero_le_one)])
    obtain ⟨v, hv, hv1⟩ := exists_rounded_strong hu m
    obtain ⟨v', hv', hv1'⟩ := exists_rounded_strong hU m
    have h2 := (h1 u hu v v' hv hv1 hv' hv1' 0
      (by rw [abs_zero]; exact div_nonneg (width_pos m).le (by norm_num))).2
    simp only [add_zero] at h2
    have hbd0 := hbd ε he he₁
    have hbN : N * boundary ε δ₀ x ≤ δ/6 := by
      have := mul_le_mul_of_nonneg_left hbd0 hN.le
      rwa [mul_div_cancel₀ _ hN.ne'] at this
    have b0 : |realization ε (τ ω) (ind D)| ≤ δ/6 := by
      refine (q2 ω a2).trans (hbd0.trans (div_le_self (by positivity) hN1))
    have b1 := ((q3 ω a3).2 u v hu hv (grid_bound m _ hv1 fun t ht =>
      (hub t ht).trans (by linarith))).trans hbN
    have b2 : |realization ε (σ ω) (fun t => ind D' t *
        if 0 < preState ε (σ ω) t - v' t then 1 else 0)| ≤ δ/6 := by
      refine ((q4 ω a4).2 _ v' hU ?_ (grid_bound m _ ?_ hUb)).trans hbN
      · exact hv'
      · exact hv1'
    rw [hσ' ω a0] at b2
    unfold D' at b2
    rw [ind_reflect] at b2
    rw [abs_le] at b0 b1 b2
    unfold edge at h2
    linarith [b0.2, b1.1, b2.1]

end OracleCount.SharpCount
