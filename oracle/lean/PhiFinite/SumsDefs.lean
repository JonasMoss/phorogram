module

public import PhiFinite.FinalLaw
import Mathlib.Tactic

/-! # The three claims of `window_sums`, in one order of the constants

9.10 and 9.11 of `oracle/notes/phi-law-finite.md`. `InOrder P` says that P holds for the constants
chosen in the order x and e, U, ρ, s, Y, N, δ, length, each one large or small enough. All
internal constants (the height h, the relative error of the level, the truncation T) are chosen
inside the proof of each claim.

* `KinkHalf`: the kinks counted by the level are half of all kinks.
* `SumAbove`: from above, coarsening one more window.
* `SumBelow`: from below, refining one window.
* `window_sums_of`: the three claims give `WindowSums`. -/

open MeasureTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The arguments are x e U ρ s Y N δ m T. -/
abbrev SumClaim := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → ℕ → Finset ℕ → Prop

/-- P holds in the order of the constants of `window_sums`. -/
def InOrder (P : SumClaim) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x e : ℝ, 0 < x → x ≤ 1 → 0 < e → e ≤ c₀ * x^2 → e ≤ 1 →
  ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∃ L : ℝ, ∀ m : ℕ, L ≤ δ*(N*m : ℕ) → ∀ T ⊆ Finset.range m, P x e U ρ s Y N δ m T

/-- (1) of `window_sums`. -/
def KinkHalf : SumClaim := fun x e U ρ s Y N δ m T =>
  |2 * ∑ c ∈ Finset.range m, levelKink δ e ρ Y s U N m c T -
    beta δ e (odds N T) (N*m) * (δ * (N*m : ℕ))| ≤ x * (δ * (N*m : ℕ))

/-- The upper half of (1). -/
def KinkUpper : SumClaim := fun x e U ρ s Y N δ m T =>
  2 * ∑ c ∈ Finset.range m, levelKink δ e ρ Y s U N m c T ≤
    beta δ e (odds N T) (N*m) * (δ * (N*m : ℕ)) + x * (δ * (N*m : ℕ))

/-- The lower half of (1). -/
def KinkLower : SumClaim := fun x e U ρ s Y N δ m T =>
  beta δ e (odds N T) (N*m) * (δ * (N*m : ℕ)) - x * (δ * (N*m : ℕ)) ≤
    2 * ∑ c ∈ Finset.range m, levelKink δ e ρ Y s U N m c T

/-- (2) of `window_sums`. -/
def SumAbove : SumClaim := fun x e U ρ s Y N δ m T =>
  ∑ c ∈ Finset.range m \ T, (meanCost δ e (odds N (insert c T)) (N*m) -
    meanCost δ e (odds N T) (N*m)) ≤ √δ * (4 * gammaTwo *
      ∑ c ∈ Finset.range m \ T, levelKink δ e ρ Y s U N m c T + x * (δ * (N*m : ℕ)))

/-- (3) of `window_sums`. -/
def SumBelow : SumClaim := fun x e U ρ s Y N δ m T =>
  √δ * (4 * gammaTwo * ∑ c ∈ T, levelKink δ e ρ Y s U N m c T - x * (δ * (N*m : ℕ))) ≤
    ∑ c ∈ T, (meanCost δ e (odds N T) (N*m) - meanCost δ e (odds N (T.erase c)) (N*m))

/-- The means of `level_err` over the levels of all u in (s, U), for one window. -/
def LevelMeans : Prop :=
  ∀ x : ℝ, 0 < x → ∃ T : ℝ, 0 < T ∧ ∀ e ρ s U Y h K w : ℝ, 0 < e → e ≤ 1 →
    0 < s → s < U → 1 ≤ Y → 1 ≤ h → 0 < K → 0 < w → ∀ y : ℝ, 0 < y → ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ), 0 < δ →
      δ ≤ δ₀ → Even M → (c+1)*N ≤ M → (∀ k ∈ S, Odd k) →
      (∀ g, Quiet δ Y (c*N) g → LevelUnder δ e ρ s U Y h K w S (c*N) N M g) →
      let l := fun u g => lev δ e ρ Y S (c*N) N M u g
      let J := ∫ u in s..U, gaussLaw.real {g | l u g < high (c*N) N g}
      (∫⁻ g, volume {u | u ∈ Ioo s U ∧ l u g ≤ high (c*N) N g + h ∧
          highEven (c*N) N g ≤ l u g + h} ∂gaussLaw ≤ ENNReal.ofReal (y * (N*δ))) ∧
      (∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | l u g ≤ high (c*N) N g + h}.indicator
          (fun _ => gap (c*N) N g) u)) ∂gaussLaw ≤ ENNReal.ofReal (gammaTwo * J + y * (N*δ))) ∧
      (ENNReal.ofReal (gammaTwo * J - y * (N*δ)) ≤ ∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal
          ({u | Firm δ e ρ Y h S (c*N) N M u g}.indicator (fun _ => gap (c*N) N g) u)) ∂gaussLaw) ∧
      (∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | Firm δ e ρ Y h S (c*N) N M u g ∧
          T < gap (c*N) N g}.indicator (fun _ => gap (c*N) N g) u)) ∂gaussLaw ≤
            ENNReal.ofReal (x * J + y * (N*δ)))

theorem InOrder.and {P Q : SumClaim} (hP : InOrder P) (hQ : InOrder Q) :
    InOrder fun x e U ρ s Y N δ m T => P x e U ρ s Y N δ m T ∧ Q x e U ρ s Y N δ m T := by
  obtain ⟨c₁, a1, P1⟩ := hP
  obtain ⟨c₂, a2, Q1⟩ := hQ
  refine ⟨min c₁ c₂, lt_min a1 a2, fun x e hx hx1 he hec he1 => ?_⟩
  have hx2 : 0 ≤ x^2 := sq_nonneg x
  obtain ⟨U₁, b1, P2⟩ := P1 x e hx hx1 he (hec.trans (by gcongr; exact min_le_left _ _)) he1
  obtain ⟨U₂, b2, Q2⟩ := Q1 x e hx hx1 he (hec.trans (by gcongr; exact min_le_right _ _)) he1
  refine ⟨max U₁ U₂, lt_max_of_lt_left b1, fun U hU => ?_⟩
  obtain ⟨ρ₁, d1, P3⟩ := P2 U ((le_max_left _ _).trans hU)
  obtain ⟨ρ₂, d2, Q3⟩ := Q2 U ((le_max_right _ _).trans hU)
  refine ⟨min ρ₁ ρ₂, lt_min d1 d2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨s₁, f1, P4⟩ := P3 ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨s₂, f2, Q4⟩ := Q3 ρ hρ (hρ'.trans (min_le_right _ _))
  refine ⟨min s₁ s₂, lt_min f1 f2, fun s hs hs' => ?_⟩
  obtain ⟨Y₁, k1, P5⟩ := P4 s hs (hs'.trans (min_le_left _ _))
  obtain ⟨Y₂, k2, Q5⟩ := Q4 s hs (hs'.trans (min_le_right _ _))
  refine ⟨max Y₁ Y₂, k1.trans (le_max_left _ _), fun Y hY => ?_⟩
  obtain ⟨N₁, P6⟩ := P5 Y ((le_max_left _ _).trans hY)
  obtain ⟨N₂, Q6⟩ := Q5 Y ((le_max_right _ _).trans hY)
  refine ⟨max N₁ N₂, fun N hN hN0 hN2 => ?_⟩
  obtain ⟨δ₁, l1, P7⟩ := P6 N ((le_max_left _ _).trans hN) hN0 hN2
  obtain ⟨δ₂, l2, Q7⟩ := Q6 N ((le_max_right _ _).trans hN) hN0 hN2
  refine ⟨min δ₁ δ₂, lt_min l1 l2, fun δ hδ hδ' => ?_⟩
  obtain ⟨L₁, P8⟩ := P7 δ hδ (hδ'.trans (min_le_left _ _))
  obtain ⟨L₂, Q8⟩ := Q7 δ hδ (hδ'.trans (min_le_right _ _))
  exact ⟨max L₁ L₂, fun m hm T hT => ⟨P8 m ((le_max_left _ _).trans hm) T hT,
    Q8 m ((le_max_right _ _).trans hm) T hT⟩⟩

theorem InOrder.mono {P Q : SumClaim} (hP : InOrder P)
    (h : ∀ x e U ρ s Y N δ m T, P x e U ρ s Y N δ m T → Q x e U ρ s Y N δ m T) : InOrder Q := by
  obtain ⟨c₀, a0, H⟩ := hP
  refine ⟨c₀, a0, fun x e hx hx1 he hec he1 => ?_⟩
  obtain ⟨U₀, a1, H⟩ := H x e hx hx1 he hec he1
  refine ⟨U₀, a1, fun U hU => ?_⟩
  obtain ⟨ρ₀, a2, H⟩ := H U hU
  refine ⟨ρ₀, a2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨s₀, a3, H⟩ := H ρ hρ hρ'
  refine ⟨s₀, a3, fun s hs hs' => ?_⟩
  obtain ⟨Y₀, a4, H⟩ := H s hs hs'
  refine ⟨Y₀, a4, fun Y hY => ?_⟩
  obtain ⟨N₀, H⟩ := H Y hY
  refine ⟨N₀, fun N hN hN0 hN2 => ?_⟩
  obtain ⟨δ₀, a5, H⟩ := H N hN hN0 hN2
  refine ⟨δ₀, a5, fun δ hδ hδ' => ?_⟩
  obtain ⟨L, H⟩ := H δ hδ hδ'
  exact ⟨L, fun m hm T hT => h _ _ _ _ _ _ _ _ _ _ (H m hm T hT)⟩

/-- (1) from its two halves. -/
theorem kink_half_of (h1 : InOrder KinkUpper) (h2 : InOrder KinkLower) : InOrder KinkHalf :=
  (h1.and h2).mono fun _ _ _ _ _ _ _ _ _ _ ⟨a, b⟩ => by
    unfold KinkUpper at a; unfold KinkLower at b; unfold KinkHalf
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **`window_sums` from its three claims.** -/
theorem window_sums_of (h1 : InOrder KinkHalf) (h2 : InOrder SumAbove) (h3 : InOrder SumBelow) :
    WindowSums := by
  obtain ⟨c₀, a0, H⟩ := (h1.and h2).and h3
  refine ⟨c₀, a0, fun x hx hx1 e he hec he1 => ?_⟩
  obtain ⟨U, aU, H⟩ := H x e hx hx1 he hec he1
  obtain ⟨ρ, aρ, H⟩ := H U le_rfl
  obtain ⟨s₀, as, H⟩ := H ρ aρ le_rfl
  obtain ⟨Y, aY, H⟩ := H (min s₀ (U/2)) (lt_min as (by linarith)) (min_le_left _ _)
  obtain ⟨N₀, H⟩ := H Y le_rfl
  refine ⟨U, ρ, min s₀ (U/2), Y, aρ, lt_min as (by linarith),
    (min_le_right _ _).trans_lt (by linarith), aY, 2*(N₀+1), by omega, ⟨N₀+1, by ring⟩, ?_⟩
  obtain ⟨δ₀, aδ, H⟩ := H (2*(N₀+1)) (by omega) (by omega) ⟨N₀+1, by ring⟩
  refine ⟨δ₀, aδ, fun δ hδ hδ' => ?_⟩
  obtain ⟨L, H⟩ := H δ hδ hδ'
  refine eventually_atTop.2 ⟨⌈L/δ⌉₊, fun m hm T hT => ?_⟩
  have hL : L ≤ δ * ((2*(N₀+1)*m : ℕ) : ℝ) := by
    have h1 : L/δ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have h2 : (m:ℝ) ≤ ((2*(N₀+1)*m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left m (by omega)
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  obtain ⟨⟨k1, k2⟩, k3⟩ := H m hL T hT
  exact ⟨k1, k2, k3⟩

end OracleCount.PhiFinite
