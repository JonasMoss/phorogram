module

public import PhiFinite.LawSum
public import PhiFinite.LawWindows
public import PhiFinite.LossDefs
import Mathlib.Tactic

/-! # The reduction to two propositions

Section 3 of `oracle/notes/phi-law-finite.md`. `LocalLaw` is Proposition 4 and `KinksAgree` is
Proposition 5. They are hypotheses in this file, proved as `local_law` in SumsMain and as
`kinks_agree` in SlopesKinks. `phi_law_of`: the two together give `PhiLaw c` for some c > 0. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- **Proposition 4.** For each tolerance some penalty e and some even window size N are good for
all fine meshes, on m windows if m is large. How large depends on δ too. -/
def LocalLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (e δ₀ : ℝ) (N : ℕ), 0 < e ∧ e ≤ 1 ∧ 0 < δ₀ ∧ 0 < N ∧ Even N ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop,
      |dgap (1 / (2*δ)) - 2 * √(1/2) * gammaTwo *
        ∫ θ in (0:ℝ)..1, winMean m θ fun T => beta δ e (odds N T) (N*m)| ≤ ε

/-- **Proposition 5.** On fine meshes with a rational ratio β depends neither on the mesh nor on the
forbidden points, up to ε, if the length is large. How large depends on the two meshes. -/
def KinksAgree : Prop :=
  ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ δ' : ℝ) (a a' : ℕ), 0 < δ → δ ≤ δ₀ → 0 < δ' → δ' ≤ δ₀ → 0 < a → 0 < a' →
      δ * a = δ' * a' → ∃ L : ℝ, ∀ (M M' : ℕ) (S S' : Set ℕ), Even M → Even M' →
        δ * M = δ' * M' → L ≤ δ * M → (∀ k ∈ S, Odd k) → (∀ k ∈ S', Odd k) →
          |beta δ e S M - beta δ' e S' M'| ≤ ε

/-- The two values of β cancel. For meshes with a rational ratio take a common length. -/
theorem dgap_ratio (h4 : LocalLaw) (h5 : KinksAgree) : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ (r r' : ℝ) (a a' : ℕ), R ≤ r → R ≤ r' → 0 < a → 0 < a' → r * a = r' * a' →
      |dgap r - dgap r'| ≤ ε := by
  intro ε hε
  obtain ⟨e, δ₀, N, he, he1, hδ₀, hN, hN2, H4⟩ := h4 (ε/4) (by positivity)
  set C := 2 * √(1/2) * gammaTwo
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨δ₁, hδ₁, H5⟩ := h5 e (ε/(2*(|C|+1))) he he1 (by positivity)
  set d := min δ₀ δ₁
  have hd : 0 < d := lt_min hδ₀ hδ₁
  refine ⟨1/(2*d), by positivity, fun r r' a a' hr hr' ha ha' hra => ?_⟩
  -- the meshes
  have small {s : ℝ} (hs : 1/(2*d) ≤ s) : 0 < s ∧ 0 < 1/(2*s) ∧ 1/(2*s) ≤ d ∧
      1/(2*(1/(2*s))) = s := by
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    refine ⟨hs0, by positivity, ?_, by field_simp⟩
    rw [div_le_iff₀ (by positivity)] at hs ⊢
    linarith
  obtain ⟨hr0, p1, p2, p3⟩ := small hr
  obtain ⟨hr0', q1, q2, q3⟩ := small hr'
  have m4 := H4 _ p1 (p2.trans (min_le_left _ _))
  have m4' := H4 _ q1 (q2.trans (min_le_left _ _))
  rw [p3] at m4
  rw [q3] at m4'
  set δ := 1/(2*r) with hδ
  set δ' := 1/(2*r') with hδ'
  have hc : δ * a' = δ' * a := by
    rw [hδ, hδ']; field_simp; linarith
  obtain ⟨L, HL⟩ := H5 δ δ' a' a p1 (p2.trans (min_le_right _ _)) q1 (q2.trans (min_le_right _ _))
    ha' ha hc
  -- a common length
  have t1 : Tendsto (fun t : ℕ => a' * t) atTop atTop :=
    tendsto_id.const_mul_atTop' ha'
  have t2 : Tendsto (fun t : ℕ => a * t) atTop atTop :=
    tendsto_id.const_mul_atTop' ha
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have t3 : Tendsto (fun t : ℕ => δ * ((N * (a' * t) : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (t1.const_mul_atTop' hN)).const_mul_atTop p1
  obtain ⟨t, h1, h2, h3⟩ := ((t1.eventually m4).and ((t2.eventually m4').and
    (t3.eventually_ge_atTop L))).exists
  have hlen : δ * ((N * (a' * t) : ℕ) : ℝ) = δ' * ((N * (a * t) : ℕ) : ℝ) := by
    push_cast; linear_combination (N * t : ℝ) * hc
  have h6 := winMean_integral (m := a' * t) (m' := a * t)
    (F := fun T => beta δ e (odds N T) (N * (a' * t)))
    (F' := fun T => beta δ' e (odds N T) (N * (a * t))) fun T T' =>
      HL _ _ (odds N T) (odds N T') (hN2.mul_right _) (hN2.mul_right _) hlen h3
        (fun _ hk => hk.1) fun _ hk => hk.1
  set I := ∫ θ in (0:ℝ)..1, winMean (a' * t) θ fun T => beta δ e (odds N T) (N * (a' * t))
  set I' := ∫ θ in (0:ℝ)..1, winMean (a * t) θ fun T => beta δ' e (odds N T) (N * (a * t))
  have h7 : |C * I - C * I'| ≤ ε/2 := by
    rw [← mul_sub, abs_mul]
    calc |C| * |I - I'| ≤ (|C| + 1) * (ε/(2*(|C|+1))) :=
          mul_le_mul (by linarith) h6 (abs_nonneg _) hC.le
      _ = ε/2 := by field_simp
  rw [abs_le] at h1 h2 h7 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h7.1, h7.2]

/-- All pairs, by continuity. -/
theorem dgap_cauchy (h4 : LocalLaw) (h5 : KinksAgree) : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ r r' : ℝ, R ≤ r → R ≤ r' → |dgap r - dgap r'| ≤ ε :=
  gap_cauchy (dgap_ratio h4 h5)

/-- **Proposition 3.** -/
theorem dgap_limit (h4 : LocalLaw) (h5 : KinksAgree) : ∃ b : ℝ, Tendsto dgap atTop (𝓝 b) :=
  gap_limit (dgap_cauchy h4 h5)

/-- **The reduction.** -/
theorem phi_law_of (h4 : LocalLaw) (h5 : KinksAgree) :
    ∃ c : ℝ, 0 < c ∧ ScoreWeight.PhiLaw c := by
  obtain ⟨b, hb⟩ := dgap_limit h4 h5
  exact ⟨_, law_pos (law_of_gap hb), law_of_gap hb⟩

end OracleCount.PhiFinite
