import PhiFinite.ClusterMain

/-! # Statements for stage 5 of `oracle/notes/phi-law-finite.md`: Corollary 10

Scratch file. All proofs are `sorry`. Units as in `PhiFinite.Defs`: lengths are counted in cells of
width δ, the path of the note is W(kδ) = √δ · psum g k, its slopes and kinks are
`slope g i j / √δ`. The parts A, B and C do not depend on each other. Part D uses only the
statements of A, B, C and of stages 1 to 4. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ## Definitions -/

/-- The sum of |κ| over the interior knots p of P with left neighbour i and right neighbour j for
which Q i p j holds. Every interior knot occurs once. -/
def kinkSum (δ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) : ℝ :=
  open scoped Classical in
  ∑ x ∈ (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧ Q x.1 x.2.1 x.2.2,
    |MeshExcess.slope g x.2.1 x.2.2 - MeshExcess.slope g x.1 x.2.1| / √δ

/-- The sum of |κ| over the knots with a bin shorter than ρ. -/
def shortKink (δ ρ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  kinkSum δ g P fun i p j => δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ

/-- The total length of the bins shorter than ρ. -/
def shortLen (δ ρ : ℝ) (P : Finset ℕ) : ℝ :=
  open scoped Classical in
  ∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ δ * ((x.2:ℝ) - x.1) < ρ, δ * ((x.2:ℝ) - x.1)

/-- p and q are the first and the last knot of an isolated cluster at threshold ρ, of size at
most d. This is `FlatCluster` without the condition on the net kink. -/
def Isolated (δ ρ d : ℝ) (P : Finset ℕ) (p q : ℕ) : Prop :=
  p ≤ q ∧ δ * ((q:ℝ) - p) ≤ d ∧
  (∀ a b, Next P a b → p ≤ a → b ≤ q → δ * ((b:ℝ) - a) < ρ) ∧
  ∃ i j, Next P i p ∧ Next P q j ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - q)

/-- The number of isolated clusters with at least two knots. -/
def pairCount (δ ρ d : ℝ) (P : Finset ℕ) : ℕ :=
  open scoped Classical in
  ((P ×ˢ P).filter fun x : ℕ × ℕ => x.1 < x.2 ∧ Isolated δ ρ d P x.1 x.2).card

/-- The steps at distance at most 1 from p are at most s. -/
def Calm (δ s : ℝ) (g : ℕ → ℝ) (p : ℕ) : Prop := ∀ k : ℕ, δ * |(k:ℝ) - p| ≤ 1 → √δ * |g k| ≤ s

/-- i and j are nearly equal local maxima: W(i) and W(j) differ by at most K(j-i), and at the
coarse points t at distance at most w from i the path is at most W(i) + K(j-i) + K|t-i|. -/
def Twin (δ K w : ℝ) (g : ℕ → ℝ) (i j : ℕ) : Prop :=
  i < j ∧ w ≤ δ * i ∧ √δ * |psum g j - psum g i| ≤ K * (δ * ((j:ℝ) - i)) ∧
  ∀ t : ℕ, Even t → δ * |(t:ℝ) - i| ≤ w →
    √δ * (psum g t - psum g i) ≤ K * (δ * ((j:ℝ) - i) + δ * |(t:ℝ) - i|)

/-- The same for W or for -W. -/
def Twins (δ K w : ℝ) (g : ℕ → ℝ) (i j : ℕ) : Prop :=
  Twin δ K w g i j ∨ Twin δ K w (fun l => -g l) i j

/-! ## Part A. Every path: what the optimal chain says -/

/-- The left bin of a knot p with a right bin of length at most Y is not too short. This gives the
least distance of the twins in part D. -/
theorem bin_ge_left {δ e Y : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {M i p j : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p)
    (h2 : Next (pts (finCost δ e b g) M) p j) (hY : δ * ((j:ℝ) - p) ≤ Y) :
    √e / (2 * Y) * √δ ≤ δ * ((p:ℝ) - i) := by
  sorry

/-- The right bin of a knot p with a left bin of length at most Y is not too short. -/
theorem bin_ge_right {δ e Y : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {M i p j : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p)
    (h2 : Next (pts (finCost δ e b g) M) p j) (hY : δ * ((p:ℝ) - i) ≤ Y) :
    √e / (2 * Y) * √δ ≤ δ * ((j:ℝ) - p) := by
  sorry

/-- **One point for several.** a and z are points of the chain, a' is the right neighbour of a, z'
the left neighbour of z, and i ≤ j are points between them. All points between a and z are replaced
by one coarse point t. The old chain is estimated from below: the squares of (a, i) and (j, z), and
the cubes of the first and of the last bin. -/
theorem exchange {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {M a a' i j z' z t : ℕ} (ha : Next (pts (finCost δ e b g) M) a a') (hai : a' ≤ i)
    (hi : i ∈ pts (finCost δ e b g) M) (hij : i ≤ j) (hj : j ∈ pts (finCost δ e b g) M)
    (hjz : j ≤ z') (hz : Next (pts (finCost δ e b g) M) z' z) (hat : a < t) (htz : t < z)
    (ht : Even t) :
    (√δ * (psum g i - psum g a))^2 / (δ * ((i:ℝ) - a)) +
        (√δ * (psum g z - psum g j))^2 / (δ * ((z:ℝ) - j)) +
        ((δ * ((a':ℝ) - a))^3 + (δ * ((z:ℝ) - z'))^3) / 12 ≤
      (√δ * (psum g t - psum g a))^2 / (δ * ((t:ℝ) - a)) +
        (√δ * (psum g z - psum g t))^2 / (δ * ((z:ℝ) - t)) +
        ((δ * ((t:ℝ) - a))^3 + (δ * ((z:ℝ) - t))^3) / 12 +
        (e * δ / (δ * ((t:ℝ) - a)) + e * δ / (δ * ((z:ℝ) - t))) +
        2 * √(e * δ) * (δ * ((z:ℝ) - a)) := by
  sorry

/-- **(5.2), the peak.** An isolated cluster with net kink at least τ, first knot p and last knot q
(p = q is allowed). Its inner bins need no condition. -/
theorem peak_of_cluster : ∀ e Y τ ρ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ →
    ∃ K w s d₁ δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < d₁ ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p q j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) q j → p ≤ q →
        δ * ((q:ℝ) - p) ≤ d₁ → ρ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        ρ ≤ δ * ((j:ℝ) - q) → δ * ((j:ℝ) - q) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g q j| ≤ Y * √δ →
        τ * √δ ≤ MeshExcess.slope g q j - MeshExcess.slope g i p → Calm δ s g p →
          ∀ t : ℕ, Even t → δ * |(t:ℝ) - p| ≤ w →
            √δ * (psum g t - psum g p) ≤ K * (δ * ((q:ℝ) - p) + √δ + δ * |(t:ℝ) - p|) := by
  sorry

/-- An isolated cluster with at least two knots and net kink at least τ in absolute value. -/
theorem twin_of_cluster : ∀ e Y τ ρ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ →
    ∃ K w s d₁ δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < d₁ ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p q j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) q j → p < q →
        δ * ((q:ℝ) - p) ≤ d₁ → ρ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        ρ ≤ δ * ((j:ℝ) - q) → δ * ((j:ℝ) - q) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g q j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g q j - MeshExcess.slope g i p| → Calm δ s g p →
          Twins δ K w g p q := by
  sorry

/-- **(5.3), the run on the left.** p has a right bin of length at least ρ₁, a kink of at least τ,
and all bins between a and p are shorter than ρ₂, where a is a point of the chain at distance at
least d₁. The left bin of p itself is at most w. ρ₂ does not depend on d₁. -/
theorem twin_of_run_left : ∀ e Y τ ρ₁ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ₁ →
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ d₁ : ℝ, 0 < d₁ → ∃ K w s δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (a i p j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) p j →
        ρ₁ ≤ δ * ((j:ℝ) - p) → δ * ((j:ℝ) - p) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g p j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p| →
        a ∈ pts (finCost δ e b g) M → d₁ ≤ δ * ((p:ℝ) - a) → δ * ((p:ℝ) - i) ≤ w →
        (∀ x y, Next (pts (finCost δ e b g) M) x y → a ≤ x → y ≤ p → δ * ((y:ℝ) - x) < ρ₂) →
        Calm δ s g p → Twins δ K w g i p := by
  sorry

/-- (5.3), the run on the right. -/
theorem twin_of_run_right : ∀ e Y τ ρ₁ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ₁ →
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ d₁ : ℝ, 0 < d₁ → ∃ K w s δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j a : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) p j →
        ρ₁ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g p j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p| →
        a ∈ pts (finCost δ e b g) M → d₁ ≤ δ * ((a:ℝ) - p) → δ * ((j:ℝ) - p) ≤ w →
        (∀ x y, Next (pts (finCost δ e b g) M) x y → p ≤ x → y ≤ a → δ * ((y:ℝ) - x) < ρ₂) →
        Calm δ s g p → Twins δ K w g p j := by
  sorry

/-- The knots with a long bin or a steep bin. -/
theorem kink_steep {δ e Y : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hY : 0 < Y) {b : ℕ → ℝ}
    (hb : Site b) (g : ℕ → ℝ) (M : ℕ) :
    kinkSum δ g (pts (finCost δ e b g) M) (fun i p j => Y < δ * ((j:ℝ) - i) ∨
        Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|) ≤
      1400 / Y^2 * opt (finCost δ e b g) M := by
  sorry

/-- The knots with two short bins. -/
theorem kink_short {δ e ρ : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) (M : ℕ) :
    kinkSum δ g (pts (finCost δ e b g) M)
        (fun i p j => δ * ((p:ℝ) - i) < ρ ∧ δ * ((j:ℝ) - p) < ρ) ≤
      3 * shortLen δ ρ (pts (finCost δ e b g) M) := by
  sorry

/-! ## Part B. Pairs of nearly equal maxima are rare -/

/-- **The count.** d depends on K, w, c, ε and not on δ. The pairs may be as close as c√δ. -/
theorem twin_rare : ∀ K w c ε : ℝ, 0 < K → 0 < w → 0 < c → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ δ X : ℝ, 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ i j : ℕ, X ≤ δ * i ∧ δ * i ≤ X + 1 ∧ c * √δ ≤ δ * ((j:ℝ) - i) ∧
        δ * ((j:ℝ) - i) ≤ d ∧ Twins δ K w g i j} ≤ ENNReal.ofReal ε := by
  sorry

/-- Large steps. -/
theorem calm_rare : ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ X : ℝ, 0 < δ → δ ≤ δ₀ →
    gaussLaw {g | ∃ p : ℕ, X ≤ δ * p ∧ δ * p ≤ X + 1 ∧ ¬ Calm δ s g p} ≤ ENNReal.ofReal ε := by
  sorry

/-! ## Part C. Short bins cover little, and the ends -/

/-- The path makes a small step from the first to the last piece of length ρ of an interval of H
cells. A depends on Y and ε only. -/
theorem flat_step : ∀ Y ε : ℝ, 0 < Y → 0 < ε → ∃ A h₀ : ℝ, 1 ≤ A ∧ 0 < h₀ ∧
    ∀ (δ ρ : ℝ) (H x : ℕ), 0 < δ → δ ≤ ρ → A * ρ ≤ δ * H → δ * H ≤ h₀ →
      gaussLaw {g | ∃ u v : ℕ, x ≤ u ∧ δ * ((u:ℝ) - x) ≤ ρ ∧ v ≤ x + H ∧
        δ * ((x:ℝ) + H - v) ≤ ρ ∧ √δ * |psum g v - psum g u| ≤ Y * (δ * H)} ≤
          ENNReal.ofReal ε := by
  sorry

/-- **Lemma 8(a).** -/
theorem short_len_rare : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ ρ δ₀ : ℝ, 0 < ρ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (shortLen δ ρ (pts (finCost δ e (wall δ e S M g) g) M)) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  sorry

/-- **A long bin close to 0.** The site cost may depend on the path in any way. -/
theorem start_rare : ∀ e ρ Y ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ), 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ b, Site b ∧ ∃ p j : ℕ, Next (pts (finCost δ e b g) M) p j ∧
        δ * p ≤ d ∧ ρ ≤ δ * ((j:ℝ) - p) ∧ |MeshExcess.slope g p j| ≤ Y * √δ} ≤
          ENNReal.ofReal ε := by
  sorry

/-- A long bin close to M. -/
theorem finish_rare : ∀ e ρ Y ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ), 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ b, Site b ∧ ∃ i p : ℕ, Next (pts (finCost δ e b g) M) i p ∧
        δ * ((M:ℝ) - p) ≤ d ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ |MeshExcess.slope g i p| ≤ Y * √δ} ≤
          ENNReal.ofReal ε := by
  sorry

/-! ## Part D. Corollary 10 -/

/-- The run on the left of a point p: it begins at 0 or behind a bin of length at least ρ. -/
theorem run_left (δ ρ : ℝ) (c : ℕ → ℕ → ℝ) {M p : ℕ} (hp : p ∈ pts c M) :
    ∃ a ∈ pts c M, a ≤ p ∧
      (∀ x y, Next (pts c M) x y → a ≤ x → y ≤ p → δ * ((y:ℝ) - x) < ρ) ∧
      (a = 0 ∨ ∃ i, Next (pts c M) i a ∧ ρ ≤ δ * ((a:ℝ) - i)) := by
  sorry

/-- The run on the right of a point p. -/
theorem run_right (δ ρ : ℝ) (c : ℕ → ℕ → ℝ) {M p : ℕ} (hp : p ∈ pts c M) :
    ∃ a ∈ pts c M, p ≤ a ∧
      (∀ x y, Next (pts c M) x y → p ≤ x → y ≤ a → δ * ((y:ℝ) - x) < ρ) ∧
      (a = M ∨ ∃ j, Next (pts c M) a j ∧ ρ ≤ δ * ((j:ℝ) - a)) := by
  sorry

/-- **Clusters with at least two knots are rare.** Lemma 9 and Lemma 8(b) together. -/
theorem clusters_rare : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (pairCount δ ρ d (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  sorry

/-- The sum is monotone in ρ. So Corollary 10 holds for all smaller ρ₀ with the same δ₀. -/
theorem shortKink_mono {δ ρ ρ' : ℝ} (h : ρ ≤ ρ') (g : ℕ → ℝ) (P : Finset ℕ) :
    shortKink δ ρ g P ≤ shortKink δ ρ' g P := by
  sorry

theorem shortKink_measurable (δ e ρ : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => shortKink δ ρ g (pts (finCost δ e (wall δ e S M g) g) M) := by
  sorry

/-- **Corollary 10.** -/
theorem short_kinks_rare : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ ρ₀ δ₀ : ℝ, 0 < ρ₀ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (shortKink δ ρ₀ g (pts (finCost δ e (wall δ e S M g) g) M))
          ∂gaussLaw ≤ ENNReal.ofReal (ε * (δ * M)) := by
  sorry

end OracleCount.PhiFinite
