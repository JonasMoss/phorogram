module

public import GridH1.RareDensity

/-! # Rare sets in physical coordinates

`rare_sample` is the bound for a sample of size n from a density f with lo ≤ f ≤ hi on [A,B], and
`rare_sample_length` states it in terms of the length B - A. The moments of R have bounds that
depend on the exponent β only, not on f, n, the interval or the set. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {β : ℝ}

/-- Almost surely no observation is at a given point. -/
theorem ne_point {f g : ℝ → ℝ} (hD : Dens f g) (n : ℕ) (A : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ≠ A := by
  have := hD.prob
  have hac : densLaw f ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  exact ae_all_iff.mpr fun i => (measurePreserving_eval
    (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae (hac.ae_le (Measure.ae_ne volume A))

/-- The time spent near a curve during a small set, for a sample and a density bounded below on
[A,B]. Here m is the mass of [A,B], and μ bounds the share of S in it and the square of the jump
size. The curves have energy at most lo/m on [A,B]. -/
theorem rare_sample (hβ : 0 ≤ β) (hβ' : β < 1/6) :
    ∃ M : ℕ → ℝ, ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (lo hi A B μ : ℝ), Spot f lo hi A B →
      intMass f A B ≤ 1/2 → 1 ≤ n * intMass f A B → 1/(n * intMass f A B) ≤ μ → μ ≤ 1 →
      ∀ S : Set ℝ, hi * volume.real (S ∩ Ioc A B) ≤ intMass f A B * μ →
    ∃ R : (Fin n → ℝ) → ℝ, Measurable R ∧ (∀ X, 1 ≤ R X) ∧
      (∀ k : ℕ, Integrable (fun X => R X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, R X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ w, HasEnergyOn w A B (lo/intMass f A B) →
        ∀ a ∈ Icc (jumpSize n (intMass f A B)) 1,
        volume.real {x | x ∈ S ∩ Ioc A B ∧ |localDev f X A B x - w x| ≤ a} ≤
          R X * (intMass f A B / lo * a * μ^β) := by
  obtain ⟨M, hM⟩ := rare_window hβ hβ'
  refine ⟨M, fun f g hD n lo hi A B μ s hhalf hnm hμ hμ1 S hS => ?_⟩
  have hm : 0 < intMass f A B :=
    sub_pos.mpr (hD.prim_lt s.lt (Or.inl (s.fpos (left_mem_Icc.mpr s.lt.le))))
  set m := intMass f A B with hmdef
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hnm; linarith
    · exact h
  have hroot : 1 ≤ √((n:ℝ)*m) := one_le_sqrt.mpr hnm
  have hsq : (jumpSize n m)^2 = 1/(n*m) := by rw [div_pow, sq_sqrt (by linarith), one_pow]
  let a₀ := prim f A
  let S' : Set ℝ := (fun t => a₀ + m*t) ⁻¹' (prim f '' (S ∩ Ioc A B))
  have hSm : volume.real S' ≤ μ := by
    rw [volume_affine hm, div_le_iff₀ hm, mul_comm μ]
    exact (image_le_volume hD s (E := S ∩ Ioc A B)
      fun x hx => Ioc_subset_Icc_self hx.2).trans hS
  have hfin : volume S' ≠ ⊤ := by
    refine ((measure_mono (?_ : S' ⊆ Icc 0 1)).trans_lt measure_Icc_lt_top).ne
    rintro t ⟨x, hx, ht⟩
    have h1 := hD.mono hx.2.1.le
    have h2 := hD.mono hx.2.2
    simp only [a₀] at ht
    have h3 : 0 ≤ m*t := by linarith
    have h4 : m*t ≤ m*1 := by rw [mul_one]; simp only [hmdef, intMass] at ht ⊢; linarith
    exact ⟨nonneg_of_mul_nonneg_right h3 hm, le_of_mul_le_mul_left h4 hm⟩
  obtain ⟨R, hR, hR1, hmom, hall⟩ := hM f g hD n hn a₀ m (jumpSize n m) μ
    (prim_zero.symm.trans_le (hD.mono s.left)) hm
    (by simp only [a₀, hmdef, intMass]; linarith [hD.mono s.right, hD.prim_one])
    hhalf (by positivity) ((div_le_one (by linarith)).mpr hroot)
    (by rw [hsq, one_div_one_div]) (hsq.trans_le hμ) hμ1 S'
    ((measureReal_mono inter_subset_left hfin).trans hSm)
  refine ⟨R, hR, hR1, hmom, ?_⟩
  filter_upwards [hall, hD.reg n, ne_point hD n A] with X hX hr hA w hw a ha
  obtain ⟨u, hu, huw⟩ := curve_in_time hD s hm hw
  let E := {x | x ∈ S ∩ Ioc A B ∧ |localDev f X A B x - w x| ≤ a}
  let T := S' ∩ timeTubeSet (preState (jumpSize n m) (windowJumps a₀ m (times f X))) u a
  -- the points of E, in the time of the window
  have hsub : (fun t => a₀ + m*t) ⁻¹' (prim f '' E) ⊆ T := by
    rintro t ⟨x, ⟨hxS, hxa⟩, ht⟩
    have hx := hxS.2
    have hxI := Ioc_subset_Icc_self hx
    have htx : (prim f x - prim f A)/m = t := by
      rw [ht]; simp only [a₀]; field_simp; ring
    have h1 : prim f A < prim f x := hD.prim_lt hx.1 (Or.inr (s.fpos hxI))
    refine ⟨⟨x, hxS, ht⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← htx]; exact div_pos (sub_pos.mpr h1) hm
    · rw [← htx, div_le_one hm]
      simp only [hmdef, intMass]; linarith [hD.mono hx.2]
    · change |preState _ _ t - u t| ≤ a
      rw [← htx, localDev_eq hD s hm hn hr hA hx, huw x hxI]
      exact hxa
  have hT : volume T ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (timeTubeSet_finite _ _ _)).ne
  have h1 := volume_le_image hD s (E := E) fun x hx => Ioc_subset_Icc_self hx.1.2
  have h2 := (measureReal_mono hsub hT).trans (hX u hu a ha)
  rw [volume_affine hm, div_le_iff₀ hm] at h2
  have h3 := h1.trans h2
  have hlo := s.pos
  rw [← le_div_iff₀' hlo] at h3
  refine h3.trans_eq ?_
  field_simp

/-- The same bound in units of length. The interval has length ℓ = B - A, and κ bounds hi/lo. If S
has at most the share μ/κ of the interval, then the time near a curve of energy at most 1/(κ ℓ) is
at most R κ ℓ a μ^β. -/
theorem rare_sample_length (hβ : 0 ≤ β) (hβ' : β < 1/6) :
    ∃ M : ℕ → ℝ, ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (lo hi A B μ κ : ℝ), Spot f lo hi A B →
      hi ≤ κ*lo → intMass f A B ≤ 1/2 → 1 ≤ n * intMass f A B →
      1/(n * intMass f A B) ≤ μ → μ ≤ 1 →
      ∀ S : Set ℝ, κ * volume.real (S ∩ Ioc A B) ≤ (B-A) * μ →
    ∃ R : (Fin n → ℝ) → ℝ, Measurable R ∧ (∀ X, 1 ≤ R X) ∧
      (∀ k : ℕ, Integrable (fun X => R X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, R X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ w, HasEnergyOn w A B (1/(κ*(B-A))) →
        ∀ a ∈ Icc (jumpSize n (intMass f A B)) 1,
        volume.real {x | x ∈ S ∩ Ioc A B ∧ |localDev f X A B x - w x| ≤ a} ≤
          R X * (κ * (B-A) * a * μ^β) := by
  obtain ⟨M, hM⟩ := rare_sample hβ hβ'
  refine ⟨M, fun f g hD n lo hi A B μ κ s hκ hhalf hnm hμ hμ1 S hS => ?_⟩
  have hℓ : 0 < B-A := sub_pos.mpr s.lt
  have hlo := s.pos
  have hκ0 : 0 < κ := pos_of_mul_pos_left (s.hi_pos.trans_le hκ) hlo.le
  have hm := s.time hD.cont zero_le_one le_rfl s.lt.le le_rfl
  simp only [one_mul] at hm
  have hm0 : 0 < intMass f A B := (mul_pos hlo hℓ).trans_le hm.1
  have hmκ : intMass f A B ≤ κ*(B-A)*lo := by
    have := mul_le_mul_of_nonneg_right hκ hℓ.le
    simp only [intMass]; linarith [hm.2]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  have hS' : hi * volume.real (S ∩ Ioc A B) ≤ intMass f A B * μ := by
    calc hi * volume.real (S ∩ Ioc A B) ≤ κ*lo * volume.real (S ∩ Ioc A B) :=
          mul_le_mul_of_nonneg_right hκ measureReal_nonneg
      _ = lo * (κ * volume.real (S ∩ Ioc A B)) := by ring
      _ ≤ lo * ((B-A)*μ) := mul_le_mul_of_nonneg_left hS hlo.le
      _ = lo*(B-A)*μ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.1 hμ0
  obtain ⟨R, h1, h2, h3, h4⟩ := hM f g hD n lo hi A B μ s hhalf hnm hμ hμ1 S hS'
  refine ⟨R, h1, h2, h3, ?_⟩
  filter_upwards [h4] with X hX w hw a ha
  have hE : 1/(κ*(B-A)) ≤ lo/intMass f A B := by
    rw [div_le_div_iff₀ (mul_pos hκ0 hℓ) hm0, one_mul]; linarith
  refine (hX w (hw.mono le_rfl le_rfl hE) a ha).trans ?_
  have ha0 : 0 ≤ a := le_trans (by positivity) ha.1
  have hR0 := zero_le_one.trans (h2 X)
  have hr : 0 ≤ μ^β := rpow_nonneg hμ0 _
  have hq : intMass f A B / lo ≤ κ*(B-A) := (div_le_iff₀ hlo).mpr hmκ
  gcongr

end OracleCount.GridH1
