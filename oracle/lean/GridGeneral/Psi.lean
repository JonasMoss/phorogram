module

public import GridGeneral.Ties

/-! # The function psi

`Through` and `Around` exclude each other, and together they have probability close to one. So
`psi` is the limit superior of one probability and one minus the limit inferior of the other. It
lies in (0,1]. This is (2) and Lemma B3 of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {θ : ℝ} {o R : ℕ}

theorem through_measurable (θ : ℝ) (o R : ℕ) :
    MeasurableSet {ξ | Through (latCost θ ξ) o R} :=
  latCost_measurable θ (isOpen_through o R).measurableSet

theorem around_measurable (θ : ℝ) (o R : ℕ) :
    MeasurableSet {ξ | Around (latCost θ ξ) o R} :=
  latCost_measurable θ (isOpen_around o R).measurableSet

theorem latCost_onCells {P : (ℕ → ℕ → ℝ) → Prop} {L : ℕ}
    (h : ∀ c c' : ℕ → ℕ → ℝ, (∀ i j, i < j → j ≤ L → c i j = c' i j) → P c' → P c) :
    OnCells {ξ | P (latCost θ ξ)} (Finset.range L) := fun _ _ hξ h1 =>
  h _ _ (fun _ _ _ hj => latCost_congr fun l _ hl =>
    (hξ l (Finset.mem_range.2 (hl.trans_le hj))).symm) h1

theorem through_onCells (θ : ℝ) (o R : ℕ) :
    OnCells {ξ | Through (latCost θ ξ) o R} (Finset.range (o+R+R^2)) :=
  latCost_onCells (P := fun c => Through c o R) fun _ _ h => Through.congr (r := 1)
    (fun i j a b => by rw [h i j a b, one_mul]) one_pos le_rfl

theorem around_onCells (θ : ℝ) (o R : ℕ) :
    OnCells {ξ | Around (latCost θ ξ) o R} (Finset.range (o+R+R^2)) :=
  latCost_onCells (P := fun c => Around c o R) fun _ _ h => Around.congr (r := 1)
    (fun i j a b => by rw [h i j a b, one_mul]) one_pos le_rfl

/-- There are forced sites within R on both sides of o. -/
def TwoForced (θ : ℝ) (o R : ℕ) : Set (ℕ → ℝ) :=
  {ξ | (∃ d, d < o ∧ o ≤ d + R ∧ Forced (latCost θ ξ) (R^2) d) ∧
    ∃ d, o < d ∧ d ≤ o + R ∧ Forced (latCost θ ξ) (R^2) d}

theorem twoForced_tendsto (hθ : 0 < θ) :
    Tendsto (fun R : ℕ => gaussLaw.real (TwoForced θ (R+R^2) R)ᶜ) atTop (𝓝 0) := by
  obtain ⟨p, hp, hp1, -, h⟩ := no_forced hθ
  have h1 : Tendsto (fun K : ℕ => 2 * ((1-p)^K + 32/θ * (1/(K:ℝ)))) atTop (𝓝 0) := by
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hp1) (by linarith : 1-p < 1)
    simpa only [mul_zero, add_zero] using
      (h2.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (32/θ))).const_mul 2
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun R =>
    ha.trans_le measureReal_nonneg, fun ε hε => ?_⟩
  obtain ⟨K, hK, hK1⟩ := ((h1.eventually_lt_const hε).and (eventually_ge_atTop 1)).exists
  filter_upwards [eventually_ge_atTop (2*K*K)] with R hR
  refine lt_of_le_of_lt ?_ hK
  have hRK : K ≤ R := by nlinarith
  have hR2 : R ≤ R^2 := by nlinarith
  have hk (k : ℕ) (hk : k < K) : 2*K*k + 2*K ≤ R := by
    have := Nat.mul_le_mul_left (2*K) (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this; omega
  have hsub : (TwoForced θ (R+R^2) R)ᶜ ⊆
      {ξ | ∀ k < K, ¬ Forced (latCost θ ξ) (R^2) (R^2 + 2*K*k)} ∪
      {ξ | ∀ k < K, ¬ Forced (latCost θ ξ) (R^2) (R+R^2+1 + 2*K*k)} := by
    intro ξ hξ
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or, not_forall, not_not] at hne
    obtain ⟨⟨k, k1, k2⟩, k', k3, k4⟩ := hne
    have := hk k k1
    have := hk k' k3
    exact hξ ⟨⟨_, by omega, by omega, k2⟩, _, by omega, by omega, k4⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [h K (R^2) (R^2) hK1 (by omega), h K (R^2) (R+R^2+1) hK1 (by omega)]

/-- The sum of the two probabilities against the probability of two forced sites. -/
theorem through_add_ge (hθ : 0 ≤ θ) (hR : 2 ≤ R) (o : ℕ) :
    1 - gaussLaw.real (TwoForced θ o R)ᶜ ≤ gaussLaw.real {ξ | Through (latCost θ ξ) o R} +
      gaussLaw.real {ξ | Around (latCost θ ξ) o R} ∧
    gaussLaw.real {ξ | Through (latCost θ ξ) o R} +
      gaussLaw.real {ξ | Around (latCost θ ξ) o R} ≤ 1 := by
  have hd : Disjoint {ξ | Through (latCost θ ξ) o R} {ξ | Around (latCost θ ξ) o R} :=
    disjoint_left.2 fun ξ h1 h2 => not_through_around hR h1 h2
  rw [← measureReal_union hd (around_measurable _ _ _)]
  refine ⟨?_, measureReal_le_one⟩
  rw [sub_le_iff_le_add, ← probReal_univ (μ := gaussLaw)]
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [no_tie hθ o] with ξ hξ _
  by_cases h : ξ ∈ TwoForced θ o R
  · obtain ⟨⟨d₁, a1, a2, a3⟩, d₂, b1, b2, b3⟩ := h
    exact Or.inl (through_or_around a1 b1 a2 b2 a3 b3 (hξ d₁ d₂))
  · exact Or.inr h

/-- (2) in section 3.1. -/
theorem through_add_around {θ : ℝ} (hθ : 0 < θ) : Tendsto (fun R : ℕ =>
    gaussLaw.real {ξ | Through (latCost θ ξ) (R + R^2) R} +
      gaussLaw.real {ξ | Around (latCost θ ξ) (R + R^2) R}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (twoForced_tendsto hθ).const_sub 1) tendsto_const_nhds
    ?_ ?_ <;> filter_upwards [eventually_ge_atTop 2] with R hR
  · exact (through_add_ge hθ.le hR _).1
  · exact (through_add_ge hθ.le hR _).2

theorem through_bdd (θ : ℝ) : IsBoundedUnder (· ≤ ·) atTop fun R : ℕ =>
    gaussLaw.real {ξ | Through (latCost θ ξ) (R + R^2) R} :=
  isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩

theorem through_cobdd (θ : ℝ) : IsCoboundedUnder (· ≤ ·) atTop fun R : ℕ =>
    gaussLaw.real {ξ | Through (latCost θ ξ) (R + R^2) R} :=
  (isBoundedUnder_of ⟨0, fun _ => measureReal_nonneg⟩ :
    IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le

theorem psi_mem {θ : ℝ} (hθ : 0 < θ) : psi θ ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨p, hp, -, h, -⟩ := no_forced hθ
  constructor
  · refine lt_of_lt_of_le (half_pos hp) (le_limsup_of_frequently_le (Eventually.frequently ?_)
      (through_bdd θ))
    filter_upwards [(twoForced_tendsto hθ).eventually_lt_const (half_pos hp),
      eventually_ge_atTop 2] with R h1 hR
    have h2 := h (R^2) (R+R^2)
    have h3 : {ξ | Forced (latCost θ ξ) (R^2) (R+R^2)} ⊆
        {ξ | Through (latCost θ ξ) (R+R^2) R} ∪ (TwoForced θ (R+R^2) R)ᶜ := by
      intro ξ hξ
      by_cases h : ξ ∈ TwoForced θ (R+R^2) R
      · obtain ⟨⟨d₁, a1, a2, a3⟩, d₂, b1, b2, b3⟩ := h
        exact Or.inl (through_of_forced hR hξ a1 b1 a2 b2 a3 b3)
      · exact Or.inr h
    have h4 := (measureReal_mono (μ := gaussLaw) h3).trans (measureReal_union_le _ _)
    linarith
  · exact limsup_le_of_le (through_cobdd θ) (Eventually.of_forall fun _ => measureReal_le_one)

/-- Along suitable large R both probabilities are close to psi and to 1 - psi. -/
theorem psi_approx (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ R : ℕ in atTop,
    psi θ - ε < gaussLaw.real {ξ | Through (latCost θ ξ) (R + R^2) R} ∧
      1 - psi θ - ε < gaussLaw.real {ξ | Around (latCost θ ξ) (R + R^2) R} := by
  have h1 := frequently_lt_of_lt_limsup (through_cobdd θ) (show psi θ - ε/2 < _ from
    sub_lt_self _ (half_pos hε))
  have h2 := eventually_lt_of_limsup_lt (show limsup _ _ < psi θ + ε/2 from
    lt_add_of_pos_right _ (half_pos hε)) (through_bdd θ)
  have h3 := (through_add_around hθ).eventually_const_lt (show 1 - ε/2 < 1 by linarith)
  refine (h1.and_eventually (h2.and h3)).mono fun R ⟨a, b, c⟩ => ⟨by linarith, by linarith⟩

end OracleCount.GridGeneral
