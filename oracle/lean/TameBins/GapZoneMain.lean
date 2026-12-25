module

public import TameBins.GapZone
import Mathlib.Tactic

/-!
# All best histograms have nearly the same number of bins in a zone: the theorem

The zone gets a fixed number of places for shared knots (`Grid`), and `zoneAgree` puts the steps of
`GapZone.lean` together.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open Gap hiding inside
open FreeCuts (Knot below upto)
open Rest (inside)
open Zone (IsZone unit units few logs fuzz Envelops)

variable {f : ℝ → ℝ} {n : ℕ} {D : Set ℝ} {t t' : List Knot} {φ s a b g Δ c : ℝ} {M : ℕ}
  {x τ : ℕ → ℝ} {X : Fin n → ℝ}

/-! ## The places -/

/-- Places `x 0, …, x M` in a zone. The parts `[x i, x i + 64 g]` have a shared knot. -/
structure Grid (n : ℕ) (φ s a b c : ℝ) (M : ℕ) (g Δ : ℝ) (x : ℕ → ℝ) : Prop where
  pos : 0 < g
  unit_le : unit n φ s ≤ g
  ratio : g / unit n φ s = few n φ s a b / 24
  end_le : 3 * (few n φ s a b * unit n φ s) = 72 * g
  end_in : 72 * g ≤ b - a
  gap : 4000 * g ≤ Δ
  step : ∀ i, x (i + 1) = x i + Δ
  first : x 0 = a + g
  last : x M = b - 65 * g
  low : ∀ i, a + g ≤ x i
  high : ∀ i ≤ M, x i ≤ b - 65 * g
  small : 32 * (s * (Δ + 64 * g)) ≤ c * φ

theorem exists_grid (hZ : IsZone f φ s a b) (hn : 0 < n) (hK : 256 ≤ units n φ s a b) (hc : 0 < c)
    (hM : 64 ≤ c * M) (hM1 : 1 ≤ M) (hK' : (200 * M + 24 : ℝ) ^ 8 ≤ units n φ s a b) :
    ∃ g Δ x, Grid n φ s a b c M g Δ x := by
  have N := hZ.numbers hn hK
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := N.unit_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hsl := hZ.slope_le
  have hH : 200 * M + 24 ≤ few n φ s a b := by
    rw [N.pow] at hK'
    exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith [N.two]) hK'
  have e1 := N.length
  have e2 := N.pow
  clear N
  set H := few n φ s a b
  set ℓ := unit n φ s
  obtain ⟨g, hg⟩ : ∃ g, g = H / 24 * ℓ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact mul_pos (by linarith) hl
  have hlen : (4800 * M + 576) * g ≤ b - a := by
    have h7 : H ^ 2 ≤ H ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [e1, e2, hg]
    have : (4800 * M + 576) * (H / 24) ≤ H ^ 8 := by nlinarith
    calc _ = (4800 * M + 576) * (H / 24) * ℓ := by ring
      _ ≤ _ := by gcongr
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (b - a - 66 * g) / M := ⟨_, rfl⟩
  have hΔM : M * Δ = b - a - 66 * g := by rw [hΔ]; field_simp
  have hMg : 0 < M * g := mul_pos (by linarith) hg0
  have hΔg : 4000 * g ≤ Δ := by
    rw [hΔ, le_div_iff₀ (by linarith)]
    linarith
  have hΔ0 : 0 < Δ := by linarith
  refine ⟨g, Δ, fun i => a + g + i * Δ, hg0, ?_, ?_, ?_, by nlinarith, hΔg, fun i => ?_, by simp, ?_,
    fun i => ?_, fun i hi => ?_, ?_⟩
  · rw [hg]; nlinarith
  · show g / ℓ = H / 24
    rw [hg]; field_simp
  · rw [hg]; ring
  · push_cast; ring
  · linarith
  · have : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ0.le
    linarith
  · have h1 : (i : ℝ) ≤ M := by exact_mod_cast hi
    have : (i : ℝ) * Δ ≤ M * Δ := mul_le_mul_of_nonneg_right h1 hΔ0.le
    linarith
  · have h1 : M * (Δ + 64 * g) ≤ 2 * (b - a) := by linarith
    have h2 : s * (M * (Δ + 64 * g)) ≤ s * (2 * (b - a)) := mul_le_mul_of_nonneg_left h1 hs.le
    have h3 : 0 ≤ s * (Δ + 64 * g) := by positivity
    have h4 : 32 ≤ c * M / 2 := by linarith
    have h5 : s * (M * (Δ + 64 * g)) ≤ 2 * φ := by linarith
    calc 32 * (s * (Δ + 64 * g)) ≤ c * M / 2 * (s * (Δ + 64 * g)) :=
          mul_le_mul_of_nonneg_right h4 h3
      _ = c / 2 * (s * (M * (Δ + 64 * g))) := by ring
      _ ≤ c / 2 * (2 * φ) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring

/-! ## The sample -/

/-- **The same bins between two shared knots**, with places as in the grid. -/
theorem same_between {c₂ : ℝ} (H : ∀ (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (X : Fin n → ℝ) (a b : ℝ)
      (p q : Knot) (s s' : List Knot), Density f → 0 < n → Common f D X → Curved f a b → a < p.1 →
      p.1 < q.1 → q.1 < b → (∀ x ∈ Icc p.1 q.1, ∀ y ∈ Icc p.1 q.1, |f x - f y| ≤ c₂ * f y) →
      3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2 → IsBest f D X s → IsBest f D X s' →
      p ∈ s → q ∈ s → p ∈ s' → q ∈ s' →
        ∃ u v u' v' m, s = u ++ p :: (m ++ q :: v) ∧ s' = u' ++ p :: (m ++ q :: v'))
    (hf : Density f) (hn : 0 < n) (hZ : IsZone f φ s a b) (hcv : Curved f a b) (hc₂ : c ≤ c₂)
    (hc : c ≤ 1 / 100) (G : Grid n φ s a b c M g Δ x) (hCo : Common f D X) {i : ℕ} (hi : i < M)
    (few : 4 / 5 * (n * ∫ u in x i + 63 * g..x (i + 1) + g, f u) ≤
      (upto X (x (i + 1) + g) : ℝ) - below X (x i + 63 * g))
    (h1 : τ i ∈ Ioo (x i + g) (x i + 63 * g))
    (h2 : τ (i + 1) ∈ Ioo (x (i + 1) + g) (x (i + 1) + 63 * g)) (ht : IsBest f D X t)
    (ht' : IsBest f D X t') (k1 : (τ i, below X (τ i)) ∈ t) (k2 : (τ (i + 1), below X (τ (i + 1))) ∈ t)
    (k3 : (τ i, below X (τ i)) ∈ t') (k4 : (τ (i + 1), below X (τ (i + 1))) ∈ t') :
    τ i ≤ τ (i + 1) ∧ inside (Icc (τ i) (τ (i + 1))) t = inside (Icc (τ i) (τ (i + 1))) t' := by
  obtain ⟨r1, r2⟩ := h1
  obtain ⟨r3, r4⟩ := h2
  have xsi := G.step i
  have xa := G.low i
  have xb := G.high (i + 1) hi
  have hg := G.pos
  have hg' := G.gap
  have osc := zone_osc (c := c) (x := x i + g) (y := x (i + 1) + 63 * g) hZ (by linarith)
    (by linarith) (by
      have := G.small
      have e : x (i + 1) + 63 * g - (x i + g) = Δ + 62 * g := by rw [xsi]; ring
      have h0 : 0 < s * g := mul_pos hZ.slope_pos hg
      rw [e]; linarith)
  have hlt : τ i < τ (i + 1) := by linarith
  have sub : Icc (τ i) (τ (i + 1)) ⊆ Icc (x i + g) (x (i + 1) + 63 * g) := Icc_subset_Icc r1.le r4.le
  obtain ⟨u, v, u', v', m, e1, e2⟩ := H f D n X a b (τ i, below X (τ i))
    (τ (i + 1), below X (τ (i + 1))) t t' hf hn hCo hcv (by simp only; linarith) hlt
    (by simp only; linarith)
    (fun u hu v hv => (osc u (sub hu) v (sub hv)).trans
      (mul_le_mul_of_nonneg_right hc₂ (hf.nonneg v)))
    (count_mid hf hc osc (by linarith) (by linarith) (by linarith) (by linarith)
      few r1.le r2 r3 r4.le (FreeCuts.below_le_upto X _) le_rfl) ht ht' k1 k2 k3 k4
  refine ⟨hlt.le, ?_⟩
  have j1 := Rest.inside_part (e1 ▸ ht.1.chain)
  have j2 := Rest.inside_part (e2 ▸ ht'.1.chain)
  simp only at j1 j2
  rw [e1, e2, j1, j2]

/-- With a row of shared knots, only the bins at the two ends count. -/
theorem row_near (hI : Icc a b ⊆ D) (G : Grid n φ s a b c M g Δ x) (ht : IsBest f D X t)
    (ht' : IsBest f D X t') (h1 : ∀ i ≤ M, τ i ∈ Ioo (x i + g) (x i + 63 * g))
    (h2 : ∀ i ≤ M, (τ i, below X (τ i)) ∈ t) (h3 : ∀ i ≤ M, (τ i, below X (τ i)) ∈ t')
    (key : ∀ i < M, τ i ≤ τ (i + 1) ∧
      inside (Icc (τ i) (τ (i + 1))) t = inside (Icc (τ i) (τ (i + 1))) t') {Y₁ Y₂ : ℝ}
    (v1 : Envelops f X a (a + 3 * (few n φ s a b * unit n φ s)) Y₁)
    (v2 : Envelops f X (b - 3 * (few n φ s a b * unit n φ s)) b Y₂) :
    |(inside (Icc a b) t : ℝ) - inside (Icc a b) t'| ≤ Y₁ + Y₂ := by
  have q0 := h1 0 (Nat.zero_le _)
  have qM := h1 M le_rfl
  obtain ⟨w1, w2⟩ := row_eq ht.1.chain ht'.1.chain (z := fun i => (τ i, below X (τ i)))
    h2 h3 (fun i hi => (key i hi).1) (fun i hi => (key i hi).2) M le_rfl
  simp only at w1 w2
  rw [G.first] at q0
  rw [G.last] at qM
  rw [G.end_le] at v1 v2
  have hg := G.pos
  have hg' := G.end_in
  have a1 : a ≤ τ 0 := by linarith [q0.1]
  have a2 : τ M ≤ b := by linarith [qM.2]
  have spl {t} (ht : IsBest f D X t) (h2 : ∀ i ≤ M, (τ i, below X (τ i)) ∈ t) :
      inside (Icc a b) t = inside (Icc a (τ 0)) t +
      (inside (Icc (τ 0) (τ M)) t + inside (Icc (τ M) b) t) := by
    rw [Zone.inside_Icc ht.1.chain (h2 0 (Nat.zero_le _)) a1 (w1.trans a2),
      Zone.inside_Icc ht.1.chain (h2 M le_rfl) w1 a2]
  have en {t} (ht : IsBest f D X t) : (inside (Icc a (τ 0)) t : ℝ) ≤ Y₁ ∧
      (inside (Icc (τ M) b) t : ℝ) ≤ Y₂ := by
    constructor
    · exact (Nat.cast_le.2 (Rest.inside_mono (Icc_subset_Icc_right (by linarith [q0.2])) t)).trans
        (v1.core D ((Icc_subset_Icc_right (by linarith)).trans hI) t ht)
    · exact (Nat.cast_le.2 (Rest.inside_mono (Icc_subset_Icc_left (by linarith [qM.1])) t)).trans
        (v2.core D ((Icc_subset_Icc_left (by linarith)).trans hI) t ht)
  obtain ⟨u1, u2⟩ := en ht
  obtain ⟨u3, u4⟩ := en ht'
  rw [spl ht h2, spl ht' h3, w2, abs_le]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (inside (Icc a (τ 0)) t),
      Nat.cast_nonneg (α := ℝ) (inside (Icc a (τ 0)) t'),
      Nat.cast_nonneg (α := ℝ) (inside (Icc (τ M) b) t),
      Nat.cast_nonneg (α := ℝ) (inside (Icc (τ M) b) t')]

/-! ## The theorem -/

/-- `Zone.ZoneCompare` for two best histograms. -/
def ZoneAgree : Prop := ∃ C K₀ : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (D : Set ℝ)
  (φ s a b : ℝ), Density f → IsDomain f D → IsZone f φ s a b → Curved f a b →
    (law f).real (Icc a b) ≤ 1 / 2 → K₀ ≤ units n φ s a b →
    ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples f n) ∧
      ∫ X, E X ^ 2 ∂samples f n ≤ C * fuzz n φ s a b * n ∧
      ∀ᵐ X ∂samples f n, ∀ t t', IsBest f D X t → IsBest f D X t' →
        |(inside (Icc a b) t : ℝ) - inside (Icc a b) t'| ≤ E X

/-- **The best histograms in a class without long bins have nearly the same number of bins in a
zone.** The factor `L` is that of the probability of a long bin. -/
theorem zone_agree (hC : Zone.ZoneCuts) (hE : Zone.ZoneEnvelope) {c' : ℝ} (hc' : 0 < c') :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (D : Set ℝ) (φ s a b L : ℝ)
      (P : (Fin n → ℝ) → List Knot → Prop), Density f → IsDomain f D → IsZone f φ s a b →
      Curved f a b → (law f).real (Icc a b) ≤ 1 / 2 → K₀ ≤ units n φ s a b → 1 ≤ L →
      NoLong f D n φ s a b L c' P → ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples f n) ∧
        ∫ X, E X ^ 2 ∂samples f n ≤
          C * (φ * unit n φ s * units n φ s a b ^ (1 / 4 : ℝ) * L) * n ∧
        ∀ᵐ X ∂samples f n, ∀ t t', IsBest f D X t → P X t → IsBest f D X t' → P X t' →
          |(inside (Icc a b) t : ℝ) - inside (Icc a b) t'| ≤ E X := by
  obtain ⟨c₀, C₁, c₁, K₁, hc₀, hC₁, hc₁, H₁⟩ := block hC hc'
  obtain ⟨c₂, hc₂, H₂⟩ := agree
  obtain ⟨c₃, hc₃0, l1, l2, l3⟩ : ∃ c₃ : ℝ, 0 < c₃ ∧ c₃ ≤ c₀ ∧ c₃ ≤ c₂ ∧ c₃ ≤ 1 / 100 :=
    ⟨min c₀ (min c₂ (1 / 100)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (64 / c₃)
  have hM' : 64 ≤ c₃ * M := by rw [div_le_iff₀ hc₃0] at hM; linarith
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · norm_num at hM'
    · exact h
  obtain ⟨c, hc0, l4, l5⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ / 5 ∧ c ≤ 1 / 200 / 5 :=
    ⟨min (c₁ / 5) (1 / 200 / 5), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, hC0, H₃⟩ := zone_error hE (C₁ := (M + 1) * (C₁ + 1)) (by positivity) hc0
  refine ⟨C, max (max K₁ 256) ((200 * M + 24) ^ 8), hC0, ?_⟩
  filter_upwards [H₁, H₃, eventually_gt_atTop 0] with n H₁ H₃ hn f D φ s a b L P hf hD hZ hcv hm hK
    hlog1 hNL
  obtain ⟨hK, hK3⟩ := max_le_iff.1 hK
  obtain ⟨hK1, hK2⟩ := max_le_iff.1 hK
  have := hf.prob_samples n
  have N := hZ.numbers hn hK2
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := N.unit_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : Icc a b ⊆ D := (hZ.stretch le_rfl hZ.lt le_rfl).subset hf hD
  replace H₃ := H₃ f φ s a b L hlog1 hf hZ hm hK2
  have hobs : 1 ≤ n * φ * unit n φ s :=
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ units n φ s a b)).trans N.obs
  obtain ⟨g, Δ, x, G⟩ := exists_grid hZ hn hK2 hc₃0 hM' hM1 hK3
  have hg0 := G.pos
  have hgap := G.gap
  -- the events
  have bl (i : ℕ) (hi : i ≤ M) := H₁ f D φ s a b L P hf hD.closed hI hZ hm hK1 hcv
    hlog1 hNL (x i) g
    (by linarith [G.low i]) (by linarith [G.high i hi]) G.unit_le (by
      have h1 := G.small
      have h2 : c₃ * φ ≤ c₀ * φ := by gcongr
      have h3 : 0 ≤ s * Δ := mul_nonneg hs.le (by linarith)
      linarith)
  choose! B b1 b2 b3 using bl
  have fw (i : ℕ) := few_obs hf n (show x i + 63 * g ≤ x (i + 1) + g by rw [G.step]; linarith)
  choose F f1 f2 f3 using fw
  have hr1 : √(g / unit n φ s) ≤ g / unit n φ s := by
    have : 1 ≤ g / unit n φ s := (one_le_div hl).2 G.unit_le
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hr : √(few n φ s a b) / 5 ≤ √(g / unit n φ s) := by
    rw [G.ratio, div_le_iff₀ (by norm_num), show (5 : ℝ) = √25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by linarith [N.two])]
    exact Real.sqrt_le_sqrt (by linarith [N.two])
  have hR0 : 0 ≤ √(few n φ s a b) := Real.sqrt_nonneg _
  set R := √(few n φ s a b)
  have hX := Real.exp_pos (-(c * R))
  have b2' (i : ℕ) (hi : i ≤ M) : (samples f n).real (B i) ≤ C₁ * (L * Real.exp (-(c * R))) := by
    refine (b2 i hi).trans ?_
    have : c * R ≤ c₁ * √(g / unit n φ s) := by
      calc c * R ≤ c₁ / 5 * R := by gcongr
        _ = c₁ * (R / 5) := by ring
        _ ≤ _ := by gcongr
    rw [mul_assoc]
    gcongr
  have f2' (i : ℕ) (hi : i < M) : (samples f n).real (F i) ≤ L * Real.exp (-(c * R)) := by
    refine (f2 i).trans ((Real.exp_le_exp.2 (neg_le_neg ?_)).trans (le_mul_of_one_le_left hX.le hlog1))
    have k1 := zone_mass hf hZ (show a ≤ x i + 63 * g by linarith [G.low i])
      (show x i + 63 * g ≤ x (i + 1) + g by rw [G.step]; linarith) (by linarith [G.high (i + 1) hi])
    have k2 : g / unit n φ s ≤ n * ∫ u in x i + 63 * g..x (i + 1) + g, f u := by
      calc g / unit n φ s ≤ g / unit n φ s * (n * φ * unit n φ s) :=
            le_mul_of_one_le_right (by positivity) hobs
        _ = n * (φ * g) := by field_simp
        _ ≤ n * (φ / 4 * (x (i + 1) + g - (x i + 63 * g))) := by
            refine mul_le_mul_of_nonneg_left ?_ hn'.le
            rw [G.step]; nlinarith
        _ ≤ _ := by gcongr
    calc c * R ≤ 1 / 200 / 5 * R := by gcongr
      _ = 1 / 200 * (R / 5) := by ring
      _ ≤ _ := by gcongr; exact hr.trans (hr1.trans k2)
  set Bad := (⋃ i ∈ Finset.range (M + 1), B i) ∪ ⋃ i ∈ Finset.range M, F i with hBad
  have hBm : MeasurableSet Bad := by
    refine (Finset.measurableSet_biUnion _ fun i hi => b1 i ?_).union
      (Finset.measurableSet_biUnion _ fun i _ => f1 i)
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨Y₁, Y₂, Y₀, p1, p2, p0, henv, mE, hint⟩ := H₃ Bad hBm (by
    refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_biUnion_finset_le _ _)
      (measureReal_biUnion_finset_le _ _)).trans ?_)
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1)) =>
      b2' i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    have s2 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range M) => f2' i (Finset.mem_range.1 hi)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
    push_cast at s1
    have h0 : 0 < L * Real.exp (-(c * R)) := by positivity
    rw [mul_assoc]
    generalize L * Real.exp (-(c * R)) = w at *
    have h1 : 0 ≤ (M : ℝ) * (C₁ * w) := by positivity
    have h2 : 0 ≤ (M : ℝ) * w := by positivity
    have h3 : 0 ≤ C₁ * w := by positivity
    linarith)
  refine ⟨_, mE, hint, ?_⟩
  filter_upwards [henv, ae_injective f n, common_knots hf hD.interval n] with X ⟨v1, v2, v0⟩ hinj hCo
    t t' ht hP ht' hP'
  by_cases hXB : X ∈ Bad
  · rw [indicator_of_mem hXB]
    have k1 := v0.core D hI t ht
    have k2 := v0.core D hI t' ht'
    have := p1 X
    have := p2 X
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (inside (Icc a b) t),
      Nat.cast_nonneg (α := ℝ) (inside (Icc a b) t')]
  rw [indicator_of_notMem hXB, add_zero]
  simp only [hBad, mem_union, mem_iUnion, Finset.mem_range, not_or, not_exists] at hXB
  have ex (i : ℕ) (hi : i ≤ M) := b3 i hi X (hXB.1 i (by omega)) hinj hCo
  choose! τ τ1 τ2 using ex
  exact row_near hI G ht ht' τ1 (fun i hi => τ2 i hi t ht hP) (fun i hi => τ2 i hi t' ht' hP')
    (fun i hi => same_between H₂ hf hn hZ hcv l2 l3 G hCo hi (f3 i X (hXB.2 i hi)) (τ1 i hi.le)
      (τ1 (i + 1) hi) ht ht' (τ2 i hi.le t ht hP) (τ2 (i + 1) hi t ht hP) (τ2 i hi.le t' ht' hP')
      (τ2 (i + 1) hi t' ht' hP')) v1 v2

/-- **All best histograms have nearly the same number of bins in a zone.** -/
theorem zoneAgree (hL : Long.NoLongBin) (hC : Zone.ZoneCuts) (hE : Zone.ZoneEnvelope) :
    ZoneAgree := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := noLong_all hL
  obtain ⟨C, K₀, hC0, H⟩ := zone_agree hC hE hc₁
  refine ⟨C * C₁, K₀, by positivity, ?_⟩
  filter_upwards [H, eventually_gt_atTop 0] with n H hn f D φ s a b hf hD hZ hcv hm hK
  have hI : Icc a b ⊆ D := (hZ.stretch le_rfl hZ.lt le_rfl).subset hf hD
  obtain ⟨E, h1, h2, h3⟩ := H f D φ s a b _ _ hf hD hZ hcv hm hK
    (one_le_mul_of_one_le_of_one_le hC₁ Zone.one_le_logs) (H₁ f D φ s a b n hf hn hZ hD.interval hI)
  refine ⟨E, h1, h2.trans (le_of_eq ?_), h3.mono fun X h t t' ht ht' => h t t' ht trivial ht' trivial⟩
  rw [fuzz, logs]; ring

end TameBins.Agree
