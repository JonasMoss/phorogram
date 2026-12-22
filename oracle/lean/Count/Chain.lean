module

public import Count.Selection
public import Count.Cost
public import Count.RuleIntegral
public import Count.Envelope

/-! The simultaneous estimates on a single sample path. The pathwise
maximum for time mass alone suffices to control the increments. No
measurability assumption on this maximum or on a curve selector is used. -/

open MeasureTheory Real Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {z u : ℝ → ℝ} {ε C y Q : ℝ} {τ : Finset ℝ} {g : Rules} {J l j : ℕ}

def timeRatios (z : ℝ → ℝ) (J : ℕ) : Set ℝ :=
  insert 1 {r | ∃ (u : ℝ → ℝ) (j : ℕ), HasEnergyOn u 0 1 1 ∧ j ≤ J ∧
    r = volume.real (timeTubeSet z u (width j)) / width j}

def timePeak (z : ℝ → ℝ) (J : ℕ) := sSup (timeRatios z J)

theorem timePeak_bounds (z : ℝ → ℝ) (J : ℕ) :
    1 ≤ timePeak z J ∧ timePeak z J ≤ 1 / width J ∧
    ∀ u, HasEnergyOn u 0 1 1 → ∀ j ≤ J,
      volume.real (timeTubeSet z u (width j)) ≤ timePeak z J * width j := by
  have one : 1 ∈ timeRatios z J := Or.inl rfl
  have hub : 1 / width J ∈ upperBounds (timeRatios z J) := by
    rintro r (hr | ⟨u,j,_,hj,rfl⟩)
    · rw [hr, le_div_iff₀ (width_pos _), one_mul]
      exact (width_anti.antitone (Nat.zero_le J)).trans_eq (by simp [width])
    have h := measureReal_mono (μ := volume)
      (show timeTubeSet z u (width j) ⊆ Ioc 0 1 from inter_subset_left)
    rw [volume_real_Ioc, sub_zero, max_eq_left zero_le_one] at h
    exact div_le_div₀ zero_le_one h (width_pos J) (width_anti.antitone hj)
  refine ⟨le_csSup ⟨_, hub⟩ one, csSup_le ⟨1, one⟩ hub, ?_⟩
  intro u hu j hj
  apply (div_le_iff₀ (width_pos j)).mp
  exact le_csSup ⟨_,hub⟩ (Or.inr ⟨u,j,hu,hj,rfl⟩)

def roundingCost (l : ℕ) := (2:ℝ)^l * 2

theorem roundingCost_ge (l : ℕ) : 1 ≤ roundingCost l :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)

theorem timeTube_extra (hQ : 1 ≤ Q) (hj : j ≤ J + l)
    (ht : ∀ m ≤ J, volume.real (timeTubeSet z u (width m)) ≤ Q * width m) :
    TimeTube z u (width j) (roundingCost l * Q) := by
  have h := TimeTube.of_dyadic (J := J) (a := width J) hQ le_rfl ht
  rw [roundingCost, mul_assoc]
  apply h.finer (width_pos _).le (one_le_pow₀ (by norm_num))
  calc
    width J = (2:ℝ)^l * width (J+l) := by
      unfold width
      rw [pow_add, one_div_pow, one_div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (width_anti.antitone hj) (by positivity)

/-- Regularity needed only for those rules actually used by this chain. -/
structure Admissible (g : Rules) (C : ℝ) (m : ℕ) : Prop where
  band : ∀ j ≤ m, RuleBand (g j) (C * width j)
  meas : ∀ j ≤ m, Measurable (g j)

def smoothRules (ε : ℝ) : Rules := fun j => Tube.test (width j) ε

theorem smooth_admissible (he : 0 < ε) (hJ : ε ≤ width J) :
    Admissible (smoothRules ε) 5 J where
  band _ hj := RuleBand.smooth he (hJ.trans (width_anti.antitone hj))
  meas _ _ := (Tube.continuous_test _ _).measurable

/-- The base estimate is independent of the unknown peak. The increment
estimate is valid for any pathwise upper bound on the dyadic time masses,
including the peak of a family of paths used in the bootstrap. -/
theorem SelectionEvent.chain (h : SelectionEvent z τ g C ε y)
    (hC : 1 ≤ C) (hy : 1 ≤ y) (he : ε ≤ 1) (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1)
    (hz : z 0 = 0) (hm : Measurable z) (hJ : ε ≤ C * width (J+l))
    (hg : Admissible g C (J+l))
    (hu : HasEnergyOn u 0 1 1) {v : ℕ → ℝ → ℝ}
    (hv : ∀ j ≤ J+l, Rounded u j (v j))
    (hQ : 1 ≤ Q) (ht : ∀ j ≤ J, volume.real (timeTubeSet z u (width j)) ≤ Q * width j) :
    ((∃ t ∈ Icc (0:ℝ) 1, |z t - u t| ≤ 2) →
      |chainValue ε τ g v z 0| ≤ incrementConstant C (roundingCost l) * y^2) ∧
    ∀ j < J+l, |chainValue ε τ g v z (j+1) - chainValue ε τ g v z j| ≤
      incrementConstant C (roundingCost l) * y^2 * Q^(5/6:ℝ) *
        (1 + ((j+1:ℕ):ℝ))^3 * ((1/2:ℝ)^(1/6:ℝ))^(j+1) := by
  have hi (m : ℕ) (hₘ : m ≤ J+l) : IntervalIntegrable (evaluated g v z m) volume 0 1 :=
    (hv m hₘ).rule_integrable hu (hg.meas m hₘ) (hg.band m hₘ).1 hm
  constructor
  · intro hit
    have h0 := initial_of_hit hu (fun _ ht => h.windows.global hy he hz ht) hit
    have hv0 := hv 0 (Nat.zero_le _)
    have hb := base_bound hu hy h0 (v := v 0) (by simpa [width] using hv0.approx)
    exact h.base hC hy (roundingCost_ge _) hτ he hu hv0 hb (hg.band 0 (Nat.zero_le _))
  · intro m hₘ
    have hε := hJ.trans (mul_le_mul_of_nonneg_left
      (width_anti.antitone (show m+1 ≤ J+l from hₘ)) (by linarith))
    exact h.increment hC hy (roundingCost_ge _) hQ hτ he hz hε hu
      (hv _ hₘ) (hv _ hₘ.le) (hg.band _ hₘ) (hg.band _ hₘ.le)
      (timeTube_extra hQ hₘ ht) (hi _ hₘ) (hi _ hₘ.le)

/-- All curves and all their valid rounded approximants, simultaneously.
The cutoff can be extended below the jump size if C is increased. -/
def DyadicEstimates (z : ℝ → ℝ) (τ : Finset ℝ) (g : Rules) (C ε y : ℝ) : Prop :=
  ∀ J l : ℕ, ε ≤ C * width (J+l) → Admissible g C (J+l) →
  ∀ u, HasEnergyOn u 0 1 1 → ∀ v : ℕ → ℝ → ℝ, (∀ j ≤ J+l, Rounded u j (v j)) →
    ((∃ t ∈ Icc (0:ℝ) 1, |z t - u t| ≤ 2) →
      |chainValue ε τ g v z 0| ≤ incrementConstant C (roundingCost l) * y^2) ∧
    ∀ j < J+l, |chainValue ε τ g v z (j+1) - chainValue ε τ g v z j| ≤
      incrementConstant C (roundingCost l) * y^2 * timePeak z J ^ (5/6:ℝ) *
        (1 + ((j+1:ℕ):ℝ))^3 * ((1/2:ℝ)^(1/6:ℝ))^(j+1)

theorem SelectionEvent.estimates (h : SelectionEvent z τ g C ε y)
    (hC : 1 ≤ C) (hy : 1 ≤ y) (he : ε ≤ 1) (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1)
    (hz : z 0 = 0) (hm : Measurable z) : DyadicEstimates z τ g C ε y := by
  intro J l hJ hg u hu v hv
  obtain ⟨hQ,_,ht⟩ := timePeak_bounds z J
  exact h.chain hC hy he hτ hz hm hJ hg hu hv hQ (ht _ hu)

/-- Rounded chains are available on every unit-energy curve. -/
theorem rounded_chain (hu : HasEnergyOn u 0 1 1) :
    ∃ v : ℕ → ℝ → ℝ, ∀ j, Rounded u j (v j) := by
  choose v hv using fun j => exists_rounded hu j
  exact ⟨v,hv⟩

end OracleCount
