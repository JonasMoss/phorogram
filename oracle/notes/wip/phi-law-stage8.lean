import PhiFinite.LawMain
import PhiFinite.CorollaryCases

/-! # Statements for stage 8 of `oracle/notes/phi-law-finite.md`: rounding

Scratch file. All proofs are `sorry`. Sections 2, 6 and 9.1 to 9.3 of the note.

Every statement is for one fixed set S of forbidden odd points, uniformly. The rounding is stated
for any set A of odd points at once (`round_set`). With A = one window it is the crude bound for
G_c, and with A = all windows of a random set it gives the two ends of [0,1]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ## Definitions, for stage 9 too -/

/-- V(S) on the path g. -/
def cost (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : ℝ := opt (finCost δ e (wall δ e S M g) g) M

/-- E V(S). -/
def meanCost (δ e : ℝ) (S : Set ℕ) (M : ℕ) : ℝ := ∫ g, cost δ e S M g ∂gaussLaw

/-- The sum of f i p j over the interior knots p of P with neighbours i and j. -/
def knotSum (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  open scoped Classical in
  ∑ x ∈ (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2, f x.1 x.2.1 x.2.2

/-- The kink κ of the note at p, with its sign. -/
def kink (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  (MeshExcess.slope g p j - MeshExcess.slope g i p) / √δ

/-- A good knot: bins of length at least ρ, λ and both slopes at most Y, σ ≤ |κ| ≤ U. -/
def GoodKnot (δ ρ σ U Y : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : Prop :=
  ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - p) ∧ δ * ((j:ℝ) - i) ≤ Y ∧
    |MeshExcess.slope g i p| ≤ Y * √δ ∧ |MeshExcess.slope g p j| ≤ Y * √δ ∧
    σ ≤ |kink δ g i p j| ∧ |kink δ g i p j| ≤ U

/-- The two main terms of the price of moving p one step to the left. -/
def moveMain (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  √δ * |kink δ g i p j| * |g (p-1)| +
    δ * g (p-1)^2 * (1 / (δ * ((p:ℝ) - i)) + 1 / (δ * ((j:ℝ) - p)))

/-- The error terms: δ times the length, the cubes and the squares of the two bins. -/
def moveRest (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  δ * (δ * ((j:ℝ) - i) + (δ * ((j:ℝ) - i))^3 +
    (MeshExcess.slope g i p)^2 * ((p:ℝ) - i) + (MeshExcess.slope g p j)^2 * ((j:ℝ) - p))

/-! ## Lemma 1, the price, and Lemma 2 -/

/-- **The price.** A larger factor e costs little, for the same forbidden points. -/
theorem cost_price {δ e e' : ℝ} (hδ : 0 < δ) (he' : 0 < e') (h : e' ≤ e) (he : e ≤ 1) {S : Set ℕ}
    (hS : ∀ k ∈ S, Odd k) {M : ℕ} (hM : Even M) (hM0 : 0 < M) (g : ℕ → ℝ) :
    cost δ e S M g ≤ cost δ e' S M g + 6 * √(e*δ) * (δ*M) + e/M := by
  sorry

theorem cost_mono_e {δ e e' : ℝ} (hδ : 0 < δ) (he' : 0 < e') (h : e' ≤ e) (he : e ≤ 1) {S : Set ℕ}
    (hS : ∀ k ∈ S, Odd k) {M : ℕ} (hM : Even M) (hM0 : 0 < M) (g : ℕ → ℝ) :
    cost δ e' S M g ≤ cost δ e S M g := by
  sorry

/-- More forbidden points cost more. -/
theorem cost_mono {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) {S S' : Set ℕ} (h : S ⊆ S')
    (hS : ∀ k ∈ S', Odd k) {M : ℕ} (hM : Even M) (g : ℕ → ℝ) :
    cost δ e S M g ≤ cost δ e S' M g := by
  sorry

/-- (2.2), with integrability. -/
theorem cost_integrable {δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e) (he1 : e ≤ 1)
    {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) {M : ℕ} (hM : Even M) (hl : 1 ≤ δ*M) :
    Integrable (cost δ e S M) gaussLaw ∧ meanCost δ e S M ≤ 4*(δ*M) := by
  sorry

/-- **Lemma 2.** The only place where the tax is needed. -/
theorem knot_mass : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → 1 ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g)
        fun i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) ∂gaussLaw ≤
          ENNReal.ofReal (K/e * (δ*M)) := by
  sorry

/-- By Lemma 1 the main terms are at most K_e √δ λ (1 + g²). With `knot_mass` and
1 + g² ≤ 1/x + x(1 + g⁴) for 0 < x ≤ 1, a set of knots of small mass has a small price. -/
theorem move_mass : ∃ K : ℝ, 0 < K ∧ ∀ (δ e x : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j : ℕ), 0 < δ →
    0 < e → e ≤ 1 → 0 < x → x ≤ 1 → Site b → Next (pts (finCost δ e b g) M) i p →
      Next (pts (finCost δ e b g) M) p j →
        moveMain δ g i p j ≤ K/√e * √δ * (δ * ((j:ℝ) - i) * (1/x + x * (1 + g (p-1)^4))) := by
  sorry

/-- The error terms are of order δ and not √δ, for every path. -/
theorem rest_sum : ∃ K : ℝ, 0 < K ∧ ∀ (δ e : ℝ) (M : ℕ) (b g : ℕ → ℝ), 0 < δ → 0 < e → e ≤ 1 →
    Site b → knotSum (pts (finCost δ e b g) M) (moveRest δ g) ≤
      K * δ * (δ*M + opt (finCost δ e b g) M) := by
  sorry

/-! ## Rounding -/

/-- **Rounding.** All knots of P(S) in A move one step to the left. S and A are any sets of odd
points. This is `round_le` with the price given knot by knot. -/
theorem round_set : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ Kₑ : ℝ, 0 < Kₑ ∧
    ∀ (δ : ℝ) (M : ℕ) (S A : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ 1 → Even M → (∀ k ∈ S, Odd k) →
      (∀ k ∈ A, Odd k) → cost δ e (S ∪ A) M g ≤ cost δ e S M g +
        knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
          if p ∈ A then K * moveMain δ g i p j + Kₑ * moveRest δ g i p j else 0) := by
  sorry

/-! ## Knots that are not good -/

theorem good_mono {δ ρ ρ' σ σ' U U' Y Y' : ℝ} (h1 : ρ' ≤ ρ) (h2 : σ' ≤ σ) (h3 : U ≤ U')
    (h4 : Y ≤ Y') {g : ℕ → ℝ} {i p j : ℕ} (h : GoodKnot δ ρ σ U Y g i p j) :
    GoodKnot δ ρ' σ' U' Y' g i p j := by
  sorry

/-- **9.3.** The knots that are not good give little. By `good_mono` it holds for all smaller ρ, σ
and larger U, Y with the same δ₀ and L. -/
theorem bad_round : ∀ e ζ : ℝ, 0 < e → e ≤ 1 → 0 < ζ →
    ∃ ρ σ U Y δ₀ L : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 < U ∧ 0 < Y ∧ 0 < δ₀ ∧ 1 ≤ L ∧
    ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → L ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
        if GoodKnot δ ρ σ U Y g i p j then 0 else moveMain δ g i p j)) ∂gaussLaw ≤
          ENNReal.ofReal (ζ * √δ * (δ*M)) := by
  sorry

/-- The kinks of the knots that are not good are small in sum. ρ is chosen before σ, and U before
both. This is `short_kinks_rare` with `kink_steep`. -/
theorem bad_kinks : ∀ e ζ : ℝ, 0 < e → e ≤ 1 → 0 < ζ → ∃ U₀ ρ₀ : ℝ, 0 < U₀ ∧ 0 < ρ₀ ∧
    ∀ U ρ : ℝ, U₀ ≤ U → 0 < ρ → ρ ≤ ρ₀ → ∃ σ₀ Y₀ δ₀ : ℝ, 0 < σ₀ ∧ 0 < Y₀ ∧ 0 < δ₀ ∧
    ∀ σ Y : ℝ, 0 < σ → σ ≤ σ₀ → Y₀ ≤ Y →
    ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → 1 ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫⁻ g, ENNReal.ofReal (kinkSum δ g (chain δ e S M g)
        fun i p j => ¬ GoodKnot δ ρ σ U Y g i p j) ∂gaussLaw ≤ ENNReal.ofReal (ζ * (δ*M)) := by
  sorry

/-- **(6.1).** The good knots in a set A of points that does not depend on the path. -/
theorem good_count : ∀ e ρ σ Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < σ → 0 < Y →
    ∃ K δ₀ : ℝ, 0 < K ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ) (A : Finset ℕ) (U : ℝ), 0 < δ →
      δ ≤ δ₀ → Even M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
          if p ∈ A ∧ GoodKnot δ ρ σ U Y g i p j then 1 else 0)) ∂gaussLaw ≤
            ENNReal.ofReal (K * δ * A.card) := by
  sorry

/-! ## Random windows -/

/-- 9.1, the derivative. No probability space for the windows is needed. -/
theorem winMean_deriv (m : ℕ) (F : Finset ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (fun x => winMean m x F)
      (∑ c ∈ Finset.range m, winMean m θ fun T => F (insert c T) - F (T.erase c)) θ := by
  sorry

/-- If H does not depend on whether c is in T, then this event is independent of H. -/
theorem winMean_mem {m c : ℕ} (hc : c < m) {H : Finset ℕ → ℝ}
    (h : ∀ T, H (insert c T) = H (T.erase c)) (θ : ℝ) :
    winMean m θ (fun T => if c ∈ T then H T else 0) = θ * winMean m θ H ∧
      winMean m θ (fun T => if c ∈ T then 0 else H T) = (1 - θ) * winMean m θ H := by
  sorry

theorem winMean_mono {m : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {F H : Finset ℕ → ℝ}
    (h : ∀ T ⊆ Finset.range m, F T ≤ H T) : winMean m θ F ≤ winMean m θ H := by
  sorry

/-- **9.11, the ends of [0,1]**, for a fixed e. θ₀ depends on e. -/
theorem ends_small : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ θ₀ δ₀ L : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (δ : ℝ) (N m : ℕ), 0 < δ → δ ≤ δ₀ →
      0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ₀ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ₀) F ≤ ε * √δ * (δ*(N*m : ℕ)) := by
  sorry

/-- **9.11 for a smaller tax.** θ₀ depends on ε only, and every small e may be used. By the price
both ends for e differ from those for a fixed e₀ = cε² by little. This breaks the circle between
the tax and θ₀. θ₀ ≤ ε is for the integral of β over the two ends in `local_law`. A smaller θ₀ is
allowed, since the mean increases with θ. -/
theorem ends_small_all : ∀ ε : ℝ, 0 < ε → ∃ θ₀ e₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ θ₀ ≤ ε ∧
    0 < e₀ ∧ e₀ ≤ 1 ∧ ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (e δ : ℝ) (N m : ℕ), 0 < e → e ≤ e₀ →
      0 < δ → δ ≤ δ₀ → 0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ₀ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ₀) F ≤ ε * √δ * (δ*(N*m : ℕ)) := by
  sorry

/-- **9.1.** The difference of the two ends is `dgap`, up to the price. -/
theorem dgap_cost {δ e ε : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) {N : ℕ}
    (hN : 0 < N) (hN2 : Even N) : ∀ᶠ m : ℕ in atTop,
      |dgap (1/(2*δ)) - √(1/2) * ((meanCost δ e (odds N (Finset.range m)) (N*m) -
        meanCost δ e ∅ (N*m)) / (√δ * (δ*(N*m : ℕ))))| ≤ 6*√e + ε := by
  sorry

end OracleCount.PhiFinite
