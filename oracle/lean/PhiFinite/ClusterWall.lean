module

public import PhiFinite.ClusterCount
import Mathlib.Tactic

/-! # From site costs to forbidden points

`flat_clusters_rare` follows from the same statement for fixed site costs (`rare_of_site`). Take the
cost R at the points of S. For each path the chain is the one with walls when R is large
(`pts_eq_of_large`), and Fatou's lemma gives the bound. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {c c' : ℕ → ℕ → ℝ} {m M : ℕ}

theorem prev_least (c : ℕ → ℕ → ℝ) {m k : ℕ} (hk : k < m) (h : opt c m = opt c k + c k m) :
    prev c m ≤ k := by
  classical
  have hm : 0 < m := by omega
  rw [prev, dite_eq_left hm]
  exact Nat.find_min' _ ⟨hk, h⟩

/-- Two costs that are nonnegative, that agree at the bins that do not end in S, and that are larger
than B at the other ones, have the same chains of cost at most B. -/
theorem pts_eq_of_large {S : Set ℕ} {B : ℝ} (h0 : ∀ i j, i < j → j ≤ M → 0 ≤ c i j)
    (h0' : ∀ i j, i < j → j ≤ M → 0 ≤ c' i j)
    (he : ∀ i j, i < j → j ≤ M → j ∉ S → c i j = c' i j)
    (hS : ∀ i j, i < j → j ≤ M → j ∈ S → B < c i j)
    (hS' : ∀ i j, i < j → j ≤ M → j ∈ S → B < c' i j) :
    ∀ m ≤ M, opt c m ≤ B ∨ opt c' m ≤ B → opt c m = opt c' m ∧ pts c m = pts c' m := by
  have pos {c : ℕ → ℕ → ℝ} (h0 : ∀ i j, i < j → j ≤ M → 0 ≤ c i j) (m : ℕ) (hm : m ≤ M) :
      0 ≤ opt c m := by
    induction m using chain_ind c with
    | h0 => rw [opt_zero]
    | hs m hm0 ih =>
      have h1 := prev_lt c hm0
      rw [opt_prev c hm0]
      exact add_nonneg (ih (by omega)) (h0 _ _ h1 hm)
  -- one direction: the last bin of the chain of c is also there for c'
  have key {c c' : ℕ → ℕ → ℝ} (h0 : ∀ i j, i < j → j ≤ M → 0 ≤ c i j)
      (he : ∀ i j, i < j → j ≤ M → j ∉ S → c i j = c' i j)
      (hS : ∀ i j, i < j → j ≤ M → j ∈ S → B < c i j) (m : ℕ) (hm : m ≤ M) (hm0 : 0 < m)
      (ih : ∀ k < m, opt c k ≤ B ∨ opt c' k ≤ B → opt c k = opt c' k ∧ pts c k = pts c' k)
      (hB : opt c m ≤ B) : m ∉ S ∧ opt c' (prev c m) + c' (prev c m) m = opt c m ∧
        pts c (prev c m) = pts c' (prev c m) := by
    have h1 := prev_lt c hm0
    have h2 := opt_prev c hm0
    have h3 := pos h0 (prev c m) (by omega)
    have h4 := h0 _ _ h1 hm
    have h5 : m ∉ S := fun h => by linarith [hS _ _ h1 hm h]
    obtain ⟨h6, h7⟩ := ih _ h1 (.inl (by linarith))
    exact ⟨h5, by rw [← h6, ← he _ _ h1 hm h5, ← h2], h7⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hB
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [opt_zero, pts_zero, and_self]
    have ih1 : ∀ k < m, opt c k ≤ B ∨ opt c' k ≤ B → opt c k = opt c' k ∧ pts c k = pts c' k :=
      fun k hk => ih k hk (by omega)
    have ih2 : ∀ k < m, opt c' k ≤ B ∨ opt c k ≤ B → opt c' k = opt c k ∧ pts c' k = pts c k :=
      fun k hk h => ⟨(ih1 k hk h.symm).1.symm, (ih1 k hk h.symm).2.symm⟩
    have he' : ∀ i j, i < j → j ≤ M → j ∉ S → c' i j = c i j :=
      fun i j h1 h2 h3 => (he i j h1 h2 h3).symm
    have hb : opt c m ≤ B ∧ opt c' m ≤ B := by
      rcases hB with h | h
      · obtain ⟨-, h2, -⟩ := key h0 he hS m hm hm0 ih1 h
        exact ⟨h, (opt_le c' (prev_lt c hm0)).trans (h2.le.trans h)⟩
      · obtain ⟨-, h2, -⟩ := key h0' he' hS' m hm hm0 ih2 h
        exact ⟨(opt_le c (prev_lt c' hm0)).trans (h2.le.trans h), h⟩
    obtain ⟨-, a2, a3⟩ := key h0 he hS m hm hm0 ih1 hb.1
    obtain ⟨-, b2, -⟩ := key h0' he' hS' m hm hm0 ih2 hb.2
    have h1 : opt c m = opt c' m :=
      le_antisymm (b2 ▸ opt_le c (prev_lt c' hm0)) (a2 ▸ opt_le c' (prev_lt c hm0))
    have h2 : prev c m = prev c' m :=
      le_antisymm (prev_least c (prev_lt c' hm0) (by rw [b2, h1]))
        (prev_least c' (prev_lt c hm0) (by rw [a2, h1]))
    exact ⟨h1, by rw [pts_pos c hm0, pts_pos c' hm0, a3, h2]⟩

/-- The cost R at the points of S. -/
def siteR (S : Set ℕ) (R : ℝ) (k : ℕ) : ℝ := open scoped Classical in if k ∈ S then R else 0

theorem siteR_site {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) {R : ℝ} (hR : 0 ≤ R) : Site (siteR S R) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · unfold siteR; split_ifs; exacts [hR, le_rfl]
  · unfold siteR
    exact ite_eq_right fun h => Nat.not_even_iff_odd.2 (hS k h) hk

/-- A large cost gives the chain with walls. -/
theorem pts_siteR {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k)
    (hM : Even M) (hM0 : 0 < M) (g : ℕ → ℝ) {R : ℝ} (hR : 1 + finCost δ e 0 g 0 M ≤ R) :
    pts (finCost δ e (siteR S R) g) M = pts (finCost δ e (wall δ e S M g) g) M := by
  set B := finCost δ e 0 g 0 M with hBd
  have hB : 0 ≤ B := finCost_nonneg (b := 0) hδ he le_rfl g hM0
  have hw := wall_site hδ he hS M g
  have hs := siteR_site hS (show 0 ≤ R by linarith)
  have h0 {i j : ℕ} (h : i < j) : 0 ≤ finCost δ e 0 g i j := finCost_nonneg hδ he le_rfl g h
  refine (pts_eq_of_large (S := S) (B := B) (fun i j h _ => finCost_nonneg hδ he (hs.1 j) g h)
    (fun i j h _ => finCost_nonneg hδ he (hw.1 j) g h) (fun i j _ _ hj => ?_)
    (fun i j h _ hj => ?_) (fun i j h _ hj => ?_) M le_rfl (.inr ?_)).2
  · rw [finCost_site δ e (siteR S R), finCost_site δ e (wall δ e S M g)]
    simp only [siteR, wall, ite_eq_right hj]
  · rw [finCost_site]
    simp only [siteR, ite_eq_left hj]
    linarith [h0 h]
  · rw [finCost_site]
    simp only [wall, ite_eq_left hj]
    linarith [h0 h]
  · have h7 := opt_le_one (finCost δ e (wall δ e S M g) g) hM0
    rwa [finCost_site, hw.2 M hM, add_zero] at h7

/-- **Lemma 9 for forbidden points**, from the statement for fixed site costs. -/
theorem rare_of_site (h : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d₀ σ δ₀ : ℝ, 0 < d₀ ∧ 0 < σ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (b : ℕ → ℝ), 0 < δ → δ ≤ δ₀ →
      Even M → 1 ≤ δ * M → Site b →
        ∫⁻ g, (flatCount δ ρ d₀ σ g (pts (finCost δ e b g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M))) :
    ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d₀ σ δ₀ : ℝ, 0 < d₀ ∧ 0 < σ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ →
      Even M → 1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (flatCount δ ρ d₀ σ g (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  intro e ρ ε he he1 hρ hρ1 hε
  obtain ⟨d₀, σ, δ₀, h1, h2, h3, h4⟩ := h e ρ ε he he1 hρ hρ1 hε
  refine ⟨d₀, σ, δ₀, h1, h2, h3, fun δ M S hδ hδ₀ hM hl hS => ?_⟩
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, mul_zero] at hl; linarith
  let f (R : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ := flatCount δ ρ d₀ σ g (pts (finCost δ e (siteR S R) g) M)
  have hf (R : ℕ) : Measurable (f R) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (of_pts_measurable (finCost_measurable δ e (b := fun _ => siteR S R) fun _ =>
        measurable_const) M (count_measurable δ ρ d₀ σ))
  have hlim (g : ℕ → ℝ) : liminf (fun R => f R g) atTop =
      (flatCount δ ρ d₀ σ g (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) := by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (1 + finCost δ e 0 g 0 M)
    filter_upwards [eventually_ge_atTop n] with R hR
    simp only [f]
    rw [pts_siteR hδ he hS hM hM0 g (hn.trans (by exact_mod_cast hR))]
  calc _ = ∫⁻ g, liminf (fun R => f R g) atTop ∂gaussLaw := by simp only [hlim]
    _ ≤ liminf (fun R => ∫⁻ g, f R g ∂gaussLaw) atTop := lintegral_liminf_le hf
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (ε * (δ * M))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun R =>
          h4 δ M (siteR S R) hδ hδ₀ hM hl (siteR_site hS R.cast_nonneg))
    _ = _ := liminf_const _

end OracleCount.PhiFinite
