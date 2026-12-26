module

public import RegularSecond.LineFormula.NodeGauss

/-! # Representatives: a fine mesh of nodes and a coarse list -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

/-- One representative for each value of φ. -/
theorem exists_reps {α ι : Type*} (𝒜 : Set α) (φ : α → ι) (T : Finset ι) (h : ∀ a ∈ 𝒜, φ a ∈ T) :
    ∃ N : Finset α, (∀ a ∈ N, a ∈ 𝒜) ∧ N.card ≤ T.card ∧ ∀ a ∈ 𝒜, ∃ b ∈ N, φ b = φ a := by
  classical
  have h1 : ∀ t ∈ T.filter fun t => ∃ a ∈ 𝒜, φ a = t, ∃ a ∈ 𝒜, φ a = t := fun t ht =>
    (Finset.mem_filter.mp ht).2
  choose c hc1 hc2 using h1
  refine ⟨(T.filter fun t => ∃ a ∈ 𝒜, φ a = t).attach.image fun t => c t.1 t.2, fun a ha => ?_,
    Finset.card_image_le.trans (Finset.card_attach.le.trans (Finset.card_filter_le _ _)), fun a ha => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact hc1 t.1 t.2
  · have ht : φ a ∈ T.filter fun t => ∃ a ∈ 𝒜, φ a = t := Finset.mem_filter.mpr ⟨h a ha, a, ha, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨_, ht⟩), hc2 _ ht⟩

theorem floor_close {x y D : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊D * x⌋₊ = ⌊D * y⌋₊) :
    |x - y| ≤ 1 / D := by
  have h1 := Nat.floor_le (show 0 ≤ D * x by positivity)
  have h2 := Nat.lt_floor_add_one (D * x)
  have h3 := Nat.floor_le (show 0 ≤ D * y by positivity)
  have h4 := Nat.lt_floor_add_one (D * y)
  rw [h] at h1 h2
  rw [abs_le, ← neg_div, div_le_iff₀ hD, le_div_iff₀ hD]
  constructor <;> linarith

/-- **The nodes.** -/
theorem exists_nodes {n : ℕ} (hn : 4 ≤ n) {M : ℝ} (hM0 : 0 ≤ M) (hM : 1 + M ≤ (n:ℝ) ^ 2)
    (𝒜 : Set (ℝ × ℝ)) (h𝒜 : ∀ G ∈ 𝒜, 0 < G.1 ∧ G.1 ≤ 1 ∧ 0 ≤ G.2 ∧ G.2 < G.1) :
    ∃ N : Finset (ℝ × ℝ), (∀ G ∈ N, G ∈ 𝒜) ∧ (N.card : ℝ) ≤ (n:ℝ) ^ 13 ∧
      ∀ G ∈ 𝒜, ∃ G' ∈ N, Match n M G G' := by
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hD : (0:ℝ) < (n:ℝ) ^ 6 := by positivity
  have hfl {x : ℝ} (h1 : x ≤ 1) : ⌊(n:ℝ) ^ 6 * x⌋₊ ∈ Finset.range (n ^ 6 + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_right hD.le h1
  obtain ⟨N, h1, h2, h3⟩ := exists_reps 𝒜 (fun G => (⌊(n:ℝ) ^ 6 * G.1⌋₊, ⌊(n:ℝ) ^ 6 * G.2⌋₊))
    (Finset.range (n ^ 6 + 1) ×ˢ Finset.range (n ^ 6 + 1)) (fun G hG => by
      obtain ⟨a1, a2, a3, a4⟩ := h𝒜 G hG
      exact Finset.mk_mem_product (hfl a2) (hfl (by linarith)))
  refine ⟨N, h1, ?_, fun G hG => ?_⟩
  · rw [Finset.card_product, Finset.card_range] at h2
    have h4 : (N.card:ℝ) ≤ ((n:ℝ) ^ 6 + 1) * ((n:ℝ) ^ 6 + 1) := by exact_mod_cast h2
    have h5 : (1:ℝ) ≤ (n:ℝ) ^ 6 := one_le_pow₀ (by linarith)
    calc _ ≤ _ := h4
      _ ≤ (2 * (n:ℝ) ^ 6) * (2 * (n:ℝ) ^ 6) := by gcongr <;> linarith
      _ = 4 * (n:ℝ) ^ 12 := by ring
      _ ≤ n * (n:ℝ) ^ 12 := by gcongr
      _ = _ := by ring
  · obtain ⟨G', hG', h4⟩ := h3 G hG
    refine ⟨G', hG', fun j hj => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := h𝒜 G hG
    obtain ⟨b1, b2, b3, b4⟩ := h𝒜 G' (h1 G' hG')
    have e1 := floor_close hD a1.le b1.le (congrArg Prod.fst h4).symm
    have e2 := floor_close hD a3 b3 (congrArg Prod.snd h4).symm
    calc _ = |(G.2 - G'.2) + j * (G.1 - G'.1)| := by congr 1; ring
      _ ≤ |G.2 - G'.2| + |(j:ℝ)| * |G.1 - G'.1| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ 1 / (n:ℝ) ^ 6 + M * (1 / (n:ℝ) ^ 6) := by gcongr
      _ = (1 + M) / (n:ℝ) ^ 6 := by ring
      _ ≤ (n:ℝ) ^ 2 / (n:ℝ) ^ 6 := by gcongr
      _ = _ := by field_simp

/-- **The coarse list.** Its members have small phases with the grids that they represent. -/
theorem exists_list {η R₂ : ℝ} (hη : 0 < η) (hR₂ : 0 < R₂) : ∃ B : ℕ, 0 < B ∧
    ∀ (𝒜 : Set (ℝ × ℝ)) (S : Finset ℕ), (∀ G ∈ 𝒜, 0 < G.1 ∧ 0 ≤ G.2 ∧ G.2 < G.1 ∧
      ∃ m ∈ S, (m:ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < m + 1) →
    ∃ N : Finset (ℝ × ℝ), (∀ G ∈ N, G ∈ 𝒜) ∧ N.card ≤ S.card * (B * B) ∧
      ∀ G ∈ 𝒜, ∃ G' ∈ N, ∀ x ∈ Icc (-R₂) R₂, |LineFormula.phase G.1 G.2 G'.1 G'.2 x| ≤ η ∧
        |LineFormula.phase G'.1 G'.2 G.1 G.2 x| ≤ η := by
  set B := ⌈(R₂ + 1) / η⌉₊
  have hB' : (R₂ + 1) / η ≤ B := Nat.le_ceil _
  have hB0 : (0:ℝ) < B := lt_of_lt_of_le (by positivity) hB'
  refine ⟨B, by exact_mod_cast hB0, fun 𝒜 S h𝒜 => ?_⟩
  have fl {x : ℝ} (h1 : x < 1) (h0 : 0 ≤ x) : ⌊B * x⌋₊ ∈ Finset.range B := by
    rw [Finset.mem_range, Nat.floor_lt (by positivity)]
    exact mul_lt_of_lt_one_right hB0 h1
  obtain ⟨N, h1, h2, h3⟩ := exists_reps 𝒜 (fun G => (⌊1 / G.1⌋₊, ⌊B * (1 / G.1 - ⌊1 / G.1⌋₊)⌋₊,
    ⌊B * (G.2 / G.1)⌋₊)) (S ×ˢ (Finset.range B ×ˢ Finset.range B)) (fun G hG => by
      obtain ⟨a1, a2, a3, m, hm, a4, a5⟩ := h𝒜 G hG
      have e : ⌊1 / G.1⌋₊ = m := (Nat.floor_eq_iff (by positivity)).mpr ⟨a4, a5⟩
      rw [e]
      exact Finset.mk_mem_product hm (Finset.mk_mem_product (fl (by linarith) (by linarith))
        (fl (by rwa [div_lt_one a1]) (by positivity))))
  refine ⟨N, h1, by simpa only [Finset.card_product, Finset.card_range] using h2, fun G hG => ?_⟩
  obtain ⟨G', hG', h4⟩ := h3 G hG
  refine ⟨G', hG', fun x hx => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := h𝒜 G hG
  obtain ⟨b1, b2, b3, -⟩ := h𝒜 G' (h1 G' hG')
  have c1 : ⌊1 / G'.1⌋₊ = ⌊1 / G.1⌋₊ := congrArg Prod.fst h4
  have c2 : ⌊B * (1 / G'.1 - ⌊1 / G'.1⌋₊)⌋₊ = ⌊B * (1 / G.1 - ⌊1 / G.1⌋₊)⌋₊ :=
    congrArg (fun p => p.2.1) h4
  have c3 : ⌊B * (G'.2 / G'.1)⌋₊ = ⌊B * (G.2 / G.1)⌋₊ := congrArg (fun p => p.2.2) h4
  have fr (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y - ⌊y⌋₊ := sub_nonneg.mpr (Nat.floor_le hy)
  have d1 := floor_close hB0 (fr _ (by positivity)) (fr _ (by positivity)) c2
  rw [c1, sub_sub_sub_cancel_right] at d1
  have d2 := floor_close hB0 (by positivity) (by positivity) c3
  have key : |x * (1 / G'.1 - 1 / G.1) - (G'.2 / G'.1 - G.2 / G.1)| ≤ η := by
    calc _ ≤ |x| * |1 / G'.1 - 1 / G.1| + |G'.2 / G'.1 - G.2 / G.1| := (abs_sub _ _).trans (by rw [abs_mul])
      _ ≤ R₂ * (1 / B) + 1 / B := by gcongr; exact abs_le.mpr hx
      _ = (R₂ + 1) / B := by ring
      _ ≤ η := by
          rw [div_le_iff₀ hη] at hB'
          rw [div_le_iff₀ hB0]; linarith
  have e : LineFormula.phase G.1 G.2 G'.1 G'.2 x =
      x * (1 / G'.1 - 1 / G.1) - (G'.2 / G'.1 - G.2 / G.1) := by simp only [LineFormula.phase]; ring
  have e' : LineFormula.phase G'.1 G'.2 G.1 G.2 x =
      -(x * (1 / G'.1 - 1 / G.1) - (G'.2 / G'.1 - G.2 / G.1)) := by simp only [LineFormula.phase]; ring
  rw [e, e', abs_neg]
  exact ⟨key, key⟩

end OracleCount.RegularSecond.LineFormula
