module

public import TautString.Tail

/-! # Monotonicity and symmetry of the Gaussian model

`cross K l u` is nonincreasing in u, and `cross K l (-u) + cross K l u = 1` up to the probability of
a tie (`cross_symm`), by reversal of time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (refl refl_injective comp_prob neg_prob)

variable {K K' l m : ℕ} {u η : ℝ} {g : ℕ → ℝ}

theorem cross_anti (K l : ℕ) : Antitone (cross K l) := by
  intro u u' h
  refine measureReal_mono ?_
  rintro g ⟨j, hj, h1⟩
  refine ⟨j, hj, fun i hi => ?_⟩
  have h2 := h1 i hi
  rw [Finset.mem_Ioc] at hj
  rw [Finset.mem_range] at hi
  simp only [hill] at h2 ⊢
  have h3 : ((i:ℝ) - (K*l:ℕ))/l ≤ ((j:ℝ) - (K*l:ℕ))/l := by
    gcongr; omega
  nlinarith

/-- The increments backwards with changed signs. -/
def turn (m : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ := -g (refl (2*m) i)

theorem hill_turn (g : ℕ → ℝ) (m l : ℕ) (u : ℝ) {j : ℕ} (hj : j ≤ 2*m) :
    hill m l (-u) (turn m g) j = hill m l u g (2*m-j) - (√(l:ℝ))⁻¹ * psum g (2*m) := by
  have h1 : psum (turn m g) j = -(psum g (2*m) - psum g (2*m-j)) := by
    rw [← psum_refl g hj]; simp [psum, turn]
  rw [hill, hill, h1, Nat.cast_sub hj]
  push_cast
  ring

theorem turn_prob (m : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    gaussLaw.real {g | turn m g ∈ A} = gaussLaw.real A := by
  have hA' : MeasurableSet {g : ℕ → ℝ | (fun l => -g l) ∈ A} :=
    hA.preimage (by fun_prop : Measurable fun (g : ℕ → ℝ) l => -g l)
  rw [← neg_prob hA, ← comp_prob (refl_injective (2*m)) hA']
  rfl

/-- Both signs of u together. -/
theorem cross_symm (K l : ℕ) (u : ℝ) (hη : 0 < η) :
    |cross K l (-u) + cross K l u - 1| ≤
      gaussLaw.real {g | BeatEq (-η) (hill (K*l) l u g) (K*l) ∧
        ¬ Beat η (hill (K*l) l u g) (K*l)} +
      gaussLaw.real {g | ∀ j ∈ Finset.Ioc (K*l) (2*(K*l)),
        hill (K*l) l u g j ≤ hill (K*l) l u g (K*l) + η} := by
  set m := K*l
  let A := {g : ℕ → ℝ | Beat 0 (hill m l u g) m}
  let B := {g : ℕ → ℝ | Beat 0 (hill m l (-u) (turn m g)) m}
  have hA : MeasurableSet A := beat_measurable (fun j => hill_measurable m l u j) 0 m
  have hB' : MeasurableSet {g : ℕ → ℝ | Beat 0 (hill m l (-u) g) m} :=
    beat_measurable (fun j => hill_measurable m l (-u) j) 0 m
  have hBm : MeasurableSet B := hB'.preimage (by unfold turn; fun_prop : Measurable (turn m))
  have hB : gaussLaw.real B = cross K l (-u) := turn_prob m hB'
  have hBe (g : ℕ → ℝ) : g ∈ B ↔ ∃ i < m, ∀ j, m ≤ j → j ≤ 2*m →
      hill m l u g j < hill m l u g i := by
    constructor
    · rintro ⟨j, hj, h⟩
      rw [Finset.mem_Ioc] at hj
      refine ⟨2*m-j, by omega, fun i h1 h2 => ?_⟩
      have := h (2*m-i) (Finset.mem_range.mpr (by omega))
      rw [hill_turn g m l u (by omega), hill_turn g m l u hj.2,
        Nat.sub_sub_self h2] at this
      linarith
    · rintro ⟨i, hi, h⟩
      refine ⟨2*m-i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, fun j hj => ?_⟩
      rw [Finset.mem_range] at hj
      rw [hill_turn g m l u (by omega), hill_turn g m l u (by omega),
        Nat.sub_sub_self (by omega)]
      linarith [h (2*m-j) (by omega) (by omega)]
  have hd : Disjoint B A := by
    refine Set.disjoint_left.mpr fun g h1 h2 => ?_
    obtain ⟨i, hi, h1⟩ := (hBe g).mp h1
    obtain ⟨j, hj, h2⟩ := h2
    rw [Finset.mem_Ioc] at hj
    linarith [h1 j hj.1.le hj.2, h2 i (Finset.mem_range.mpr (by omega))]
  have h1 : gaussLaw.real B + gaussLaw.real A ≤ 1 := by
    rw [← measureReal_union hd hA]; exact measureReal_le_one
  let T := {g : ℕ → ℝ | BeatEq (-η) (hill m l u g) m ∧ ¬ Beat η (hill m l u g) m}
  let Z := {g : ℕ → ℝ | ∀ j ∈ Finset.Ioc m (2*m), hill m l u g j ≤ hill m l u g m + η}
  have h2 : (univ : Set (ℕ → ℝ)) ⊆ (B ∪ A) ∪ (T ∪ Z) := by
    intro g _
    by_cases hT : g ∈ T; · exact .inr (.inl hT)
    by_cases hZ : g ∈ Z; · exact .inr (.inr hZ)
    by_cases hA' : g ∈ A; · exact .inl (.inr hA')
    refine .inl (.inl ((hBe g).mpr ?_))
    have h3 : ¬ BeatEq (-η) (hill m l u g) m := fun h => hT ⟨h, fun h' => hA' (h'.anti hη.le)⟩
    simp only [BeatEq, not_exists, not_and, not_forall, not_le] at h3
    obtain ⟨i, hi, h4⟩ := Finset.exists_max_image (Finset.range (m+1)) (hill m l u g) ⟨0, by simp⟩
    rw [Finset.mem_range] at hi
    have h5 (j : ℕ) (h6 : m < j) (h7 : j ≤ 2*m) : hill m l u g j < hill m l u g i := by
      obtain ⟨p, hp, h8⟩ := h3 j (Finset.mem_Ioc.mpr ⟨h6, h7⟩)
      linarith [h4 p hp]
    have h6 : hill m l u g m < hill m l u g i := by
      simp only [Z, mem_ofPred_eq, not_forall, not_le] at hZ
      obtain ⟨j, hj, h7⟩ := hZ
      rw [Finset.mem_Ioc] at hj
      linarith [h5 j hj.1 hj.2]
    refine ⟨i, ?_, fun j hj hj' => ?_⟩
    · refine lt_of_le_of_ne (by omega) fun h => ?_
      rw [h] at h6; exact lt_irrefl _ h6
    · rcases hj.eq_or_lt with rfl | h7
      · exact h6
      · exact h5 j h7 hj'
  have h3 := (measureReal_mono (μ := gaussLaw) h2).trans (measureReal_union_le _ _)
  rw [probReal_univ, measureReal_union hd hA] at h3
  have h4 := measureReal_union_le (μ := gaussLaw) T Z
  have h5 : 0 ≤ gaussLaw.real T := measureReal_nonneg
  have h6 : 0 ≤ gaussLaw.real Z := measureReal_nonneg
  rw [← hB]
  change |gaussLaw.real B + gaussLaw.real A - 1| ≤ gaussLaw.real T + gaussLaw.real Z
  rw [abs_le]; constructor <;> linarith

end OracleCount.TautString
