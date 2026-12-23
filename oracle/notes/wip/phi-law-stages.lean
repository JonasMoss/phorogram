import MeshExcess.UpperCost
import MeshExcess.LowerWalk

/-! # Statements for stages 1 to 4 of `oracle/notes/phi-law-finite.md`

Scratch file. All proofs are `sorry`. Lengths are counted in cells of width δ. The path of the note is
W(kδ) = √δ · psum g k, and its slopes and kinks are `slope g i j / √δ`. The cost F_* is the same in
both units, since L³ = η²n³ with η = δ√δ, and (ΔW)²/L = (Δ psum)²/n. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ## Stage 1. A walk stays on one side -/

/-- The walk with drift μ. -/
def drift (μ : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ := μ * k + psum g k

/-- Lemma 6, for one sequence. -/
theorem rotation (x : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ i ∈ Finset.range k, max 0 ((Finset.Icc 1 k).inf' ⟨1, by simp; omega⟩
      fun j => ∑ l ∈ Finset.range j, x ((i + l) % k)) = max 0 (∑ l ∈ Finset.range k, x l) := by
  sorry

/-- Lemma 6, for the normal walk with drift. -/
theorem mean_min (μ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∫ g, max 0 ((Finset.Icc 1 k).inf' ⟨1, by simp; omega⟩ fun j => drift μ g j) ∂gaussLaw =
      (∫ g, max 0 (drift μ g k) ∂gaussLaw) / k := by
  sorry

/-- (4.3). -/
theorem stay_side : ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (μ y : ℝ), 1 ≤ J → |μ| * √J ≤ 1 → 0 ≤ y →
    gaussLaw.real {g | ∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j} ≤ K * (1 + y) / √J := by
  sorry

/-- (4.3'). -/
theorem stay_end : ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (μ y z : ℝ), 1 ≤ J → |μ| * √J ≤ 1 → 0 ≤ y → 0 ≤ z →
    gaussLaw.real {g | (∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j) ∧
      y + drift μ g J ∈ Icc z (z + 1)} ≤ K * (1 + y) * (1 + z) / (J * √J) := by
  sorry

/-! ## Stage 2. Points of increase are rare -/

/-- The point k is a point of increase up to a, for n steps on both sides. -/
def IncAt (μ a : ℝ) (n : ℕ) (g : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 n, drift μ g (k - i) ≤ drift μ g k + a ∧ drift μ g k - a ≤ drift μ g (k + i)

/-- The claim in (7.7). The block is [n, n + n/4), so the walk has n steps before it. -/
theorem increase_rare : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (μ a : ℝ), 2 ≤ n → |μ| * √(2 * n) ≤ 1 → 1 ≤ a →
    gaussLaw.real {g | ∃ k, n ≤ k ∧ 4 * (k - n) < n ∧ IncAt μ a n g k} ≤
      K * (1 + a)^3 / Real.log n := by
  sorry

/-! ## Stage 3. Shape at a knot of the optimal chain -/

/-- The flag χ of the note. An odd point also looks at the second step to its left. -/
def flagF (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  open scoped Classical in
  if (1 ≤ k ∧ 8 < |g (k-1)|) ∨ (Odd k ∧ 2 ≤ k ∧ 8 < |g (k-2)|) then 1 else 0

/-- The cost F_* of one bin, with a site cost b at its right end. -/
def finCost (δ e : ℝ) (b : ℕ → ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  baseCost (δ * √δ) g i j + e / ((j:ℝ) - i) +
    √e * (δ * √δ) * ((j:ℝ) - i) * (flagF g i + flagF g j) + b j

/-- Site costs: nonnegative, and zero at the coarse points. -/
def Site (b : ℕ → ℝ) : Prop := (∀ k, 0 ≤ b k) ∧ ∀ k, Even k → b k = 0

/-- Site costs that forbid the points of S for chains from 0 to M: one such point costs more than
the chain without interior knots. They depend on the path. -/
def wall (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  open scoped Classical in if k ∈ S then 1 + finCost δ e 0 g 0 M else 0

/-- The points of the optimal chain from 0 to m, with both ends. Ties: the least predecessor. -/
def pts (c : ℕ → ℕ → ℝ) (m : ℕ) : Finset ℕ :=
  if _h : 0 < m then insert m (pts c (prev c m)) else {0}
termination_by m
decreasing_by exact prev_lt c ‹_›

/-- The points of S are not used, and the chain is optimal among those that do not use them. -/
theorem wall_avoid {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) {M : ℕ}
    (hM : Even M) (g : ℕ → ℝ) (k : ℕ) (hk : k ∈ pts (finCost δ e (wall δ e S M g) g) M) : k ∉ S := by
  sorry

/-- (2.1). -/
theorem flag_left (g : ℕ → ℝ) {k : ℕ} (hk : Odd k) : flagF g (k-1) ≤ flagF g k := by
  sorry

/-- Lemma 1. Here i, p, m are three neighbours in a chain of least cost, for every path. -/
theorem knot_shape {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {i p m : ℕ} (hm : 0 < m) (hp : p = prev (finCost δ e b g) m) (hp0 : 0 < p)
    (hi : i = prev (finCost δ e b g) p) :
    √e / (2 * (δ * √δ)) ≤ ((p:ℝ) - i) * ((m:ℝ) - p) ∧
    |slope g p m - slope g i p| ≤ 3/2 * (δ * √δ) * ((m:ℝ) - i) ∧
    1 / ((p:ℝ) - i) + 1 / ((m:ℝ) - p) ≤ 2 * (δ * √δ) * ((m:ℝ) - i) / √e := by
  sorry

/-- (5.1). A coarse point q in a bin (i, m) of length at least ρ, at distance u from the near end,
has distance at least ρu/6 from the chord, if u is not too small. -/
theorem one_side {δ e ρ : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ) {b : ℕ → ℝ}
    (hb : Site b) (g : ℕ → ℝ) {i q m : ℕ} (hi : i = prev (finCost δ e b g) m) (hiq : i < q)
    (hqm : q < m) (hq : Even q) (hL : ρ ≤ δ * ((m:ℝ) - i)) {u : ℝ}
    (hu : u = δ * min ((q:ℝ) - i) ((m:ℝ) - q)) (hu1 : 32 * √(e * δ) ≤ ρ * u) :
    ρ * u / 6 ≤ √δ * |psum g q - psum g i - ((q:ℝ) - i) * slope g i m| := by
  sorry

/-- The mean of the least cost, F_* ≤ 4ℓ. -/
theorem mean_price {δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e) (he1 : e ≤ 1) {M : ℕ}
    (hM : Even M) (hl : 1 ≤ δ * M) {b : (ℕ → ℝ) → ℕ → ℝ} (hb : ∀ g, Site (b g)) :
    ∫⁻ g, ENNReal.ofReal (opt (finCost δ e (b g) g) M) ∂gaussLaw ≤
      ENNReal.ofReal (4 * (δ * M)) := by
  sorry

/-- What the insertion of q saves in the bin (i, j) of the path h, without penalty and tax. -/
def saving (δ : ℝ) (h : ℕ → ℝ) (i q j : ℕ) : ℝ :=
  let F := fun x y : ℕ => (δ * ((y:ℝ) - x))^3 / 12 + (h y - h x)^2 / (δ * ((y:ℝ) - x))
  F i j - F i q - F q j

/-- Lemma 2a. One event for all paths at distance at most 2 from W, and for all their long bins
that meet [n, n+1]. -/
theorem long_bin : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (Λ δ : ℝ) (M n : ℕ), K ≤ Λ → 0 < δ → δ ≤ 1/K →
    Even M → ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ K * Real.exp (-c * Λ^3) ∧
      ∀ g ∉ E, ∀ h : ℕ → ℝ, (∀ k ≤ M, |h k - √δ * psum g k| ≤ 2) →
        ∀ i j : ℕ, i < j → j ≤ M → Λ ≤ δ * ((j:ℝ) - i) → δ * i ≤ n + 1 → (n:ℝ) ≤ δ * j →
          ∃ q, Even q ∧ i < q ∧ q < j ∧ 1 + δ * ((j:ℝ) - i) < saving δ h i q j := by
  sorry

/-! ## Stage 4. Lemma 9 -/

/-- i and j are neighbours in P. -/
def Next (P : Finset ℕ) (i j : ℕ) : Prop := i ∈ P ∧ j ∈ P ∧ i < j ∧ ∀ k ∈ P, k ≤ i ∨ j ≤ k

/-- p and q are the first and the last knot of an isolated cluster at threshold ρ, of size at most d,
with net kink at most σ. The outer bins exist, so a run that contains 0 or M is not isolated. -/
def FlatCluster (δ ρ d σ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (p q : ℕ) : Prop :=
  p ≤ q ∧ δ * ((q:ℝ) - p) ≤ d ∧
  (∀ a b, Next P a b → p ≤ a → b ≤ q → δ * ((b:ℝ) - a) < ρ) ∧
  ∃ i j, Next P i p ∧ Next P q j ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - q) ∧
    |slope g q j - slope g i p| ≤ σ * √δ

/-- The number of these clusters. -/
def flatCount (δ ρ d σ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) : ℕ :=
  open scoped Classical in
  ((P ×ˢ P).filter fun x => FlatCluster δ ρ d σ g P x.1 x.2).card

theorem flatCount_mono {δ ρ d d' σ σ' : ℝ} (hd : d ≤ d') (hσ : σ ≤ σ') (g : ℕ → ℝ) (P : Finset ℕ) :
    flatCount δ ρ d σ g P ≤ flatCount δ ρ d' σ' g P := by
  sorry

theorem flatCount_measurable (δ e ρ d σ : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => flatCount δ ρ d σ g (pts (finCost δ e (wall δ e S M g) g) M) := by
  sorry

/-- **Lemma 9.** Flat isolated clusters are rare. S is any set of forbidden odd points. -/
theorem flat_clusters_rare : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d₀ σ δ₀ : ℝ, 0 < d₀ ∧ 0 < σ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ →
      Even M → 1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (flatCount δ ρ d₀ σ g (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  sorry

/-- The same for fixed site costs in place of forbidden points. -/
theorem flat_clusters_site : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d₀ σ δ₀ : ℝ, 0 < d₀ ∧ 0 < σ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (b : ℕ → ℝ), 0 < δ → δ ≤ δ₀ →
      Even M → 1 ≤ δ * M → Site b →
        ∫⁻ g, (flatCount δ ρ d₀ σ g (pts (finCost δ e b g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  sorry

end OracleCount.PhiFinite
