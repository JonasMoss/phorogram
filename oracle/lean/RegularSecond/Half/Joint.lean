module

public import RegularSecond.Half.Single

/-! # A block of bins: few large pieces and many small ones

The bins with index in [u, v) are assigned to unit pieces by the mesh point. The pieces in R are
bounded together, at a level that pays for the whole mesh, and those in T one by one. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The bins of one piece within a block of bins form a block. -/
theorem owner_block {h a : ℝ} (hh : 0 < h) (u v i : ℤ) : ∃ (j₀ : ℤ) (m : ℕ),
    ((Finset.Ico u v).filter fun j : ℤ => ⌊a + j * h⌋ = i) = Finset.Ico j₀ (j₀ + m) := by
  refine ⟨max u ⌈(i - a) / h⌉, (min v ⌈(i + 1 - a) / h⌉ - max u ⌈(i - a) / h⌉).toNat, ?_⟩
  ext j
  have h1 : (i:ℝ) ≤ a + j * h ↔ ⌈(i - a) / h⌉ ≤ j := by
    rw [Int.ceil_le, div_le_iff₀ hh, sub_le_iff_le_add']
  have h2 : a + j * h < i + 1 ↔ j < ⌈(i + 1 - a) / h⌉ := by
    rw [Int.lt_ceil, lt_div_iff₀ hh, lt_sub_iff_add_lt']
  simp only [Finset.mem_filter, Finset.mem_Ico, Int.floor_eq_iff, h1, h2]
  omega

theorem block_edges {h a : ℝ} {i j₀ : ℤ} {m : ℕ} (hm : 0 < m)
    (hJ : ∀ j ∈ Finset.Ico j₀ (j₀ + m), ⌊a + j * h⌋ = i) :
    (i:ℝ) ≤ a + j₀ * h ∧ a + (j₀ + m) * h ≤ i + 1 + h := by
  have h1 := (Int.floor_eq_iff.mp (hJ j₀ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))).1
  have h2 := (Int.floor_eq_iff.mp (hJ (j₀ + m - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))).2
  push_cast at h2
  exact ⟨h1, by linarith⟩

/-- The pieces in R together. -/
theorem joint_bound (hf : Density f f') {F : ℝ} (hF1 : 1 ≤ F) (hF : ∀ x, f x ≤ F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} {u v : ℤ} {R : Finset ℤ} {M H s φ Q : ℝ}, 0 < n →
    1 / (n:ℝ) ≤ H → 1 ≤ M → 0 ≤ s → 0 < φ → 0 < Q →
    (∀ j ∈ Finset.Ico u v, |(j:ℝ)| ≤ M ∧ |(j:ℝ) + 1| ≤ M) →
    (∀ i ∈ R, ∀ x ∈ pieceWindow i, f x ≤ φ) → ∑ i ∈ R, ∫ x in pieceWindow i, f x ≤ Q →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ K * n ^ 7 * M ^ 4 * exp (-2 * s) ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → 0 ≤ a → a ≤ 1 → ∃ h₀ a₀, H ≤ h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ a₀ ∧
        a₀ ≤ 3 ∧ (∀ j ∈ Finset.Ico u v, |(a + j * h) - (a₀ + j * h₀)| ≤ 1/4) ∧
        ∑ j ∈ (Finset.Ico u v).filter (fun j : ℤ => ⌊a₀ + j * h₀⌋ ∈ R),
          binGain (n * mass f h a j) (count h a X j) ≤
            gainBound s (2 * (n * h * φ)) (n * Q) + 2 / n := by
  classical
  obtain ⟨K, hK, mesh⟩ := mesh_bound hf
  refine ⟨(120 * F) ^ 2 * K, by positivity, ?_⟩
  intro n u v R M H s φ Q hn hnH hM hs hφ0 hQ0 hJ hφ hQ
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  set η : ℝ := 1 / (12 * n ^ 3 * M * F) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη4 : η ≤ 1/4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h1 : (1:ℝ) ≤ n ^ 3 * M * F :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') hM) hF1
    linarith
  let J : ℝ → ℝ → Finset ℤ := fun h₀ a₀ =>
    (Finset.Ico u v).filter fun j : ℤ => ⌊a₀ + j * h₀⌋ ∈ R
  have hbins (h₀ a₀ h a : ℝ) (h1 : H ≤ h₀) (h2 : h₀ ≤ 1) (hN : Near M η h₀ a₀ h a) (j : ℤ)
      (hj : j ∈ J h₀ a₀) : cell h a j ⊆ pieceWindow ⌊a₀ + j * h₀⌋ := by
    have hj1 := (Finset.mem_filter.mp hj).1
    have g1 := abs_le.mp (hN.edge (hJ j hj1).1)
    have g2 := abs_le.mp (hN.edge (hJ j hj1).2)
    have g3 := Int.floor_le (a₀ + j * h₀)
    have g4 := Int.lt_floor_add_one (a₀ + j * h₀)
    rintro x ⟨hx1, hx2⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨E, hE1, hE2⟩ := mesh hF1 hF (κ := Unit) (S := {()}) (n := n) (J := fun _ => J) (M := M)
    (H := H) (p := 0) (s := s) (φ := fun _ => φ) (Q := fun _ => Q) hn hnH hM hs
    (fun _ _ => ⟨hφ0, hQ0⟩) (fun _ _ h a j hj => hJ j (Finset.mem_filter.mp hj).1)
    (fun _ _ h₀ a₀ h a h1 h2 _ _ _ hN j hj x hx =>
      hφ _ (Finset.mem_filter.mp hj).2 x (hbins h₀ a₀ h a h1 h2 hN j hj hx))
    (fun _ _ h₀ a₀ h1 h2 _ _ => by
      refine le_trans ?_ hQ
      rw [← Finset.sum_fiberwise_of_maps_to (s := J h₀ a₀) (t := R)
        (g := fun j : ℤ => ⌊a₀ + j * h₀⌋) fun j hj => (Finset.mem_filter.mp hj).2]
      refine Finset.sum_le_sum fun i _ =>
        sum_mass_le hf (hH.trans_le h1) measurableSet_Icc fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      rw [← hj2]
      exact hbins h₀ a₀ h₀ a₀ h1 h2 (by simpa [Near] using hη0) j hj1)
  refine ⟨E, hE1.trans ?_, ?_⟩
  · have h1 : √(n:ℝ) ≤ n := by
      rw [sqrt_le_left (by linarith)]; nlinarith
    calc _ ≤ 1 * (120 * n ^ 3 * M ^ 2 * F) ^ 2 * (K * n * exp (-2 * s)) := by
          simp only [Finset.card_singleton, Nat.cast_one]; gcongr
      _ = _ := by ring
  · intro X hX h a h1 h2 h3 h4
    obtain ⟨h₀, a₀, g1, g2, g3, g4, hN, hg⟩ := hE2 X hX h a h1 h2 h3 (by linarith)
    exact ⟨h₀, a₀, g1, g2, g3, by linarith, fun j hj => (hN.edge (hJ j hj).1).trans hη4,
      hg () (Finset.mem_singleton_self _)⟩

end OracleCount.RegularSecond
