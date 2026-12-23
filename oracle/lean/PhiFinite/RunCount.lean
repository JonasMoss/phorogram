module

public import PhiFinite.RunTools

/-! # Counting marked points

Part D of stage 5 in `oracle/notes/phi-law-finite.md`. The statements of the parts A, B and C are
named here as propositions. `mark_count` bounds the mean number of spaced points that are next to
twins or are not calm. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ### The statements that are used -/

/-- Lemma 8(b), `twin_rare`. -/
def TwinRare : Prop := ∀ K w c ε : ℝ, 0 < K → 0 < w → 0 < c → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ δ X : ℝ, 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ i j : ℕ, X ≤ δ * i ∧ δ * i ≤ X + 1 ∧ c * √δ ≤ δ * ((j:ℝ) - i) ∧
        δ * ((j:ℝ) - i) ≤ d ∧ Twins δ K w g i j} ≤ ENNReal.ofReal ε

/-- Large steps, `calm_rare`. -/
def CalmRare : Prop := ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ X : ℝ, 0 < δ → δ ≤ δ₀ →
    gaussLaw {g | ∃ p : ℕ, X ≤ δ * p ∧ δ * p ≤ X + 1 ∧ ¬ Calm δ s g p} ≤ ENNReal.ofReal ε

/-- (5.5)(i), `twin_of_cluster`. -/
def TwinOfCluster : Prop := ∀ e Y τ ρ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ →
    ∃ K w s d₁ δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < d₁ ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p q j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) q j → p < q →
        δ * ((q:ℝ) - p) ≤ d₁ → ρ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        ρ ≤ δ * ((j:ℝ) - q) → δ * ((j:ℝ) - q) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g q j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g q j - MeshExcess.slope g i p| → Calm δ s g p →
          Twins δ K w g p q

/-- (5.4) and (5.5)(ii), `twin_of_run_left`. -/
def TwinOfRunLeft : Prop := ∀ e Y τ ρ₁ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ₁ →
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ d₁ : ℝ, 0 < d₁ → ∃ K w s δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (a i p j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) p j →
        ρ₁ ≤ δ * ((j:ℝ) - p) → δ * ((j:ℝ) - p) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g p j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p| →
        a ∈ pts (finCost δ e b g) M → d₁ ≤ δ * ((p:ℝ) - a) → δ * ((p:ℝ) - i) ≤ w →
        (∀ x y, Next (pts (finCost δ e b g) M) x y → a ≤ x → y ≤ p → δ * ((y:ℝ) - x) < ρ₂) →
        Calm δ s g p → Twins δ K w g i p

/-- (5.4) and (5.5)(ii), `twin_of_run_right`. -/
def TwinOfRunRight : Prop := ∀ e Y τ ρ₁ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ₁ →
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ d₁ : ℝ, 0 < d₁ → ∃ K w s δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j a : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) p j →
        ρ₁ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g p j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p| →
        a ∈ pts (finCost δ e b g) M → d₁ ≤ δ * ((a:ℝ) - p) → δ * ((j:ℝ) - p) ≤ w →
        (∀ x y, Next (pts (finCost δ e b g) M) x y → p ≤ x → y ≤ a → δ * ((y:ℝ) - x) < ρ₂) →
        Calm δ s g p → Twins δ K w g p j

/-- The least length of a bin next to a bin of length at most Y, `bin_ge_left`. -/
def BinGeLeft : Prop := ∀ {δ e Y : ℝ}, 0 < δ → 0 < e → e ≤ 1 → ∀ {b : ℕ → ℝ}, Site b →
    ∀ (g : ℕ → ℝ) {M i p j : ℕ}, Next (pts (finCost δ e b g) M) i p →
      Next (pts (finCost δ e b g) M) p j → δ * ((j:ℝ) - p) ≤ Y →
        √e / (2 * Y) * √δ ≤ δ * ((p:ℝ) - i)

/-- The mirror image, `bin_ge_right`. -/
def BinGeRight : Prop := ∀ {δ e Y : ℝ}, 0 < δ → 0 < e → e ≤ 1 → ∀ {b : ℕ → ℝ}, Site b →
    ∀ (g : ℕ → ℝ) {M i p j : ℕ}, Next (pts (finCost δ e b g) M) i p →
      Next (pts (finCost δ e b g) M) p j → δ * ((p:ℝ) - i) ≤ Y →
        √e / (2 * Y) * √δ ≤ δ * ((j:ℝ) - p)

/-- The knots with a long or a steep bin, `kink_steep`. -/
def KinkSteep : Prop := ∀ {δ e Y : ℝ}, 0 < δ → 0 < e → e ≤ 1 → 0 < Y → ∀ {b : ℕ → ℝ}, Site b →
    ∀ (g : ℕ → ℝ) (M : ℕ),
      kinkSum δ g (pts (finCost δ e b g) M) (fun i p j => Y < δ * ((j:ℝ) - i) ∨
        Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|) ≤
      1400 / Y^2 * opt (finCost δ e b g) M

/-- The knots with two short bins, `kink_short`. -/
def KinkShort : Prop := ∀ {δ e ρ : ℝ}, 0 < δ → 0 < e → e ≤ 1 → ∀ {b : ℕ → ℝ}, Site b →
    ∀ (g : ℕ → ℝ) (M : ℕ),
      kinkSum δ g (pts (finCost δ e b g) M)
        (fun i p j => δ * ((p:ℝ) - i) < ρ ∧ δ * ((j:ℝ) - p) < ρ) ≤
      3 * shortLen δ ρ (pts (finCost δ e b g) M)

/-- Lemma 8(a), `short_len_rare`. -/
def ShortLenRare : Prop := ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ ρ δ₀ : ℝ, 0 < ρ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (shortLen δ ρ (pts (finCost δ e (wall δ e S M g) g) M)) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M))

/-- A long bin close to 0, `start_rare`. -/
def StartRare : Prop := ∀ e ρ Y ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ), 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ b, Site b ∧ ∃ p j : ℕ, Next (pts (finCost δ e b g) M) p j ∧
        δ * p ≤ d ∧ ρ ≤ δ * ((j:ℝ) - p) ∧ |MeshExcess.slope g p j| ≤ Y * √δ} ≤
          ENNReal.ofReal ε

/-- A long bin close to M, `finish_rare`. -/
def FinishRare : Prop := ∀ e ρ Y ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ), 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ b, Site b ∧ ∃ i p : ℕ, Next (pts (finCost δ e b g) M) i p ∧
        δ * ((M:ℝ) - p) ≤ d ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ |MeshExcess.slope g i p| ≤ Y * √δ} ≤
          ENNReal.ofReal ε

/-! ### The count -/

/-- **Marked points.** The points of A have distance at least ρ, and each one is not calm or is
next to twins. Then the number of points is at most G, and the mean of G is small. G does not
depend on A. -/
theorem mark_count (h1 : TwinRare) (h2 : CalmRare) {K w c s η : ℝ} (hK : 0 < K) (hw : 0 < w)
    (hc : 0 < c) (hs : 0 < s) (hη : 0 < η) : ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧
      ∀ (δ ρ : ℝ) (M : ℕ), 0 < δ → δ ≤ δ₀ → 0 < ρ → ρ ≤ 1 → 1 ≤ δ * M →
        ∃ G : (ℕ → ℝ) → ℝ≥0∞, Measurable G ∧
          ∫⁻ g, G g ∂gaussLaw ≤ ENNReal.ofReal (12 * η / ρ * (δ * M)) ∧
          ∀ (g : ℕ → ℝ) (A : Finset ℕ), (∀ p ∈ A, p ≤ M) →
            (∀ p ∈ A, ∀ q ∈ A, p < q → ρ ≤ δ * ((q:ℝ) - p)) →
            (∀ p ∈ A, ¬ Calm δ s g p ∨ ∃ i j : ℕ, i ≤ p ∧ δ * ((p:ℝ) - i) ≤ 1 ∧
              c * √δ ≤ δ * ((j:ℝ) - i) ∧ δ * ((j:ℝ) - i) ≤ d ∧ Twins δ K w g i j) →
              (A.card : ℝ≥0∞) ≤ G g := by
  classical
  obtain ⟨d, δ₁, hd, hδ₁, htw⟩ := h1 K w c η hK hw hc hη
  obtain ⟨δ₂, hδ₂, hca⟩ := h2 s η hs hη
  refine ⟨d, min δ₁ δ₂, hd, lt_min hδ₁ hδ₂, fun δ ρ M hδ hδ' hρ hρ1 hM => ?_⟩
  let D (X : ℝ) : Set (ℕ → ℝ) := {g | ∃ i j : ℕ, X ≤ δ * i ∧ δ * i ≤ X + 1 ∧
    c * √δ ≤ δ * ((j:ℝ) - i) ∧ δ * ((j:ℝ) - i) ≤ d ∧ Twins δ K w g i j}
  let C (X : ℝ) : Set (ℕ → ℝ) := {g | ∃ p : ℕ, X ≤ δ * p ∧ δ * p ≤ X + 1 ∧ ¬ Calm δ s g p}
  let B (n : ℕ) : Set (ℕ → ℝ) := C n ∪ (D (n-1) ∪ D n)
  let T (n : ℕ) : Set (ℕ → ℝ) := toMeasurable gaussLaw (B n)
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_toMeasurable _ _
  have hB (n : ℕ) : gaussLaw (T n) ≤ ENNReal.ofReal (3*η) := by
    rw [measure_toMeasurable]
    calc gaussLaw (B n) ≤ gaussLaw (C n) + (gaussLaw (D (n-1)) + gaussLaw (D n)) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal η) :=
          add_le_add (hca δ n hδ (hδ'.trans (min_le_right _ _)))
            (add_le_add (htw δ _ hδ (hδ'.trans (min_le_left _ _)))
              (htw δ _ hδ (hδ'.trans (min_le_left _ _))))
      _ = _ := by
          rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
          congr 1; ring
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊δ*M⌋₊ + 1 := ⟨_, rfl⟩
  have hN2 : (N:ℝ) ≤ 2*(δ*M) := by
    have := Nat.floor_le (show 0 ≤ δ*(M:ℝ) by positivity)
    rw [hN]; push_cast; linarith
  refine ⟨fun g => ENNReal.ofReal (2/ρ) * ∑ n ∈ Finset.range N, (T n).indicator 1 g,
    (Finset.measurable_fun_sum _ fun n _ => measurable_one.indicator (hT n)).const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun n _ => measurable_one.indicator (hT n)]
    calc _ ≤ ENNReal.ofReal (2/ρ) * ∑ n ∈ Finset.range N, ENNReal.ofReal (3*η) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun n _ => ?_) _
          rw [lintegral_indicator_one (hT n)]; exact hB n
      _ = ENNReal.ofReal (2/ρ * (N*(3*η))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast N,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2/ρ * (N*(3*η)) ≤ 2/ρ * (2*(δ*M)*(3*η)) := by gcongr
            _ = _ := by ring
  · intro g A hAM hsp hmark
    have hf (p : ℕ) (hp : p ∈ A) : ⌊δ*p⌋₊ ∈ Finset.range N := by
      have : (p:ℝ) ≤ M := by exact_mod_cast hAM p hp
      rw [Finset.mem_range, hN, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (by gcongr)
    rw [Finset.card_eq_sum_card_fiberwise hf, Nat.cast_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    set F : Finset ℕ := A.filter fun p : ℕ => ⌊δ*(p:ℝ)⌋₊ = n
    have hF (p : ℕ) (hp : p ∈ F) : (n:ℝ) ≤ δ*p ∧ δ*p ≤ n + 1 := by
      have h := (Finset.mem_filter.1 hp).2
      rw [← h]
      exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
    rcases F.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · rw [h0]; simp
    have hg : g ∈ T n := by
      refine subset_toMeasurable _ _ ?_
      have hpn := hF p hp
      rcases hmark p (Finset.mem_filter.1 hp).1 with h | ⟨i, j, hip, h3, h4, h5, h6⟩
      · exact .inl ⟨p, hpn.1, hpn.2, h⟩
      · refine .inr ?_
        have h7 : δ*(i:ℝ) ≤ δ*p := by gcongr
        by_cases h8 : (n:ℝ) ≤ δ*i
        · exact .inr ⟨i, j, h8, h7.trans hpn.2, h4, h5, h6⟩
        · exact .inl ⟨i, j, by linarith, by linarith, h4, h5, h6⟩
    have h3 := spaced_card (A := F) (δ := δ) (x := n) (L := 1) hρ zero_le_one hF
      fun p hp q hq => hsp p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
    rw [indicator_of_mem hg, Pi.one_apply, mul_one, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
    have : 1 ≤ 1/ρ := by rw [le_div_iff₀ hρ]; linarith
    calc 1/ρ + 1 ≤ 1/ρ + 1/ρ := by linarith
      _ = _ := by ring

end OracleCount.PhiFinite
