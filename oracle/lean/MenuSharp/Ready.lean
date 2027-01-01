module

public import MenuSharp.WindowEnds
public import MenuSharp.WindowReal
public import PhiFinite.ConstDensity
import PhiFinite.LevelMeans
import PhiFinite.SumsLower
import PhiFinite.WedgeShape
import PhiFinite.MissingMain
import PhiFinite.ClusterConst
import Mathlib.Tactic

/-! # What the levels give for a fine enough mesh

`ready_exists`: the facts on the levels of the reference curve, with all constants in one order. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The facts on the levels for a path of m windows of N cells. -/
structure Ready (e ρ s U Y h Kw w x y₁ y₂ y₅ δ : ℝ) (N Kn m : ℕ) : Prop where
  shape : ∀ g, ∀ c < m, Quiet δ Y (c*N) g → LevelKnot δ e ρ s U Y h x ∅ (c*N) N (N*m) g ∧
    LevelUnder δ e ρ s U Y h Kw w ∅ (c*N) N (N*m) g
  near : ∀ c < m, ∫⁻ g, nearVol δ e ρ s U Y h ∅ N (N*m) c g ∂gaussLaw ≤ ENNReal.ofReal (y₁*(N*δ))
  miss : ∫⁻ g, ∑ c ∈ Finset.range m, missVol δ e ρ s U Y h N (N*m) c g ∂gaussLaw ≤
    ENNReal.ofReal (y₂*(δ*(N*m : ℕ)))
  quiet : ∀ c < m, gaussLaw.real {g | ¬ Quiet δ Y (c*N) g} ≤ δ^4
  ends : ∀ c < m, ∀ u ∈ Ioo s U, gaussLaw {g | lev δ e ρ Y ∅ (c*N) N (N*m) u g < high (c*N) N g ∧
    stepsFrom (c*N) g ∈ Ends (N-1) Kn} ≤ ENNReal.ofReal (y₅*(N*δ))
  kinks : (kinkLim - 2*x)*(δ*(N*m : ℕ)) ≤ 2*∑ c ∈ Finset.range m, levelKink δ e ρ Y s U N m c ∅

theorem odds_empty (N : ℕ) : odds N ∅ = ∅ := by ext k; simp [odds]

theorem ready_exists : ∀ x y₂ : ℝ, 0 < x → x < 1 → 0 < y₂ → ∃ e U ρ s Y h Kw w : ℝ, 0 < e ∧ e ≤ 1 ∧
    0 < ρ ∧ ρ ≤ 1 ∧ 0 < s ∧ s < U ∧ 1 ≤ Y ∧ 1 ≤ h ∧ 0 < Kw ∧ 0 < w ∧
    ∀ (y₁ y₅ : ℝ) (Kn : ℕ), 0 < y₁ → 0 < y₅ → ∃ N : ℕ, 0 < N ∧ Even N ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ L : ℝ, ∀ m : ℕ, L ≤ δ*(N*m : ℕ) →
        Ready e ρ s U Y h Kw w x y₁ y₂ y₅ δ N Kn m := by
  intro x y₂ hx hx1 hy₂
  obtain ⟨c₀, hc₀, H⟩ := kink_lower_of level_means
  obtain ⟨e, he2, he3, he4⟩ := ((kinkLim_spec x hx).and ((small_ev (a := c₀*x^2) (by positivity)).and
    (small_ev one_pos))).exists
  obtain ⟨he, hec⟩ := he3
  have he1 := he4.2
  obtain ⟨U₀, hU₀, H⟩ := H x e hx hx1.le he hec he1
  obtain ⟨ρ₁, hρ₁, H⟩ := H U₀ le_rfl
  obtain ⟨ρ₂, hρ₂, F⟩ := firm_missing e U₀ y₂ he he1 hU₀ hy₂
  set ρ := min (min ρ₁ ρ₂) 1 with hρe
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  obtain ⟨s₀, hs₀, H⟩ := H ρ hρ ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨Y₂, hY₂, F⟩ := F ρ hρ ((min_le_left _ _).trans (min_le_right _ _))
  set s := min s₀ (U₀/2) with hse
  have hs : 0 < s := by positivity
  have hsU : s < U₀ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨Y₁, hY₁, H⟩ := H s hs (min_le_left _ _)
  set Y := max Y₁ Y₂ with hYe
  have hY : 1 ≤ Y := hY₁.trans (le_max_left _ _)
  obtain ⟨h₂, hh₂, F⟩ := F Y s (le_max_right _ _) hs hsU
  obtain ⟨h₁, hh₁, W⟩ := window_shape e ρ s U₀ Y x he he1 hρ hρ1 hs hsU hY hx hx1
  set h := max h₁ h₂ with hhe
  have hh : 1 ≤ h := hh₁.trans (le_max_left _ _)
  obtain ⟨Kw, w, hKw, hw, -, W⟩ := W h (le_max_left _ _)
  refine ⟨e, U₀, ρ, s, Y, h, Kw, w, he, he1, hρ, hρ1, hs, hsU, hY, hh, hKw, hw,
    fun y₁ y₅ Kn hy₁ hy₅ => ?_⟩
  obtain ⟨N₁, H⟩ := H Y (le_max_left _ _)
  obtain ⟨_, _, V⟩ := level_means 1 one_pos
  obtain ⟨N₂, V⟩ := V e ρ s U₀ Y h Kw w he he1 hs hsU hY hh hKw hw y₁ hy₁
  obtain ⟨N₃, D⟩ := ends_mean Kw w Y hKw hw (by linarith) Kn y₅ hy₅
  obtain ⟨N, hNe⟩ : ∃ N, N = 2*(N₁+N₂+N₃+1) := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hN2 : Even N := ⟨N₁+N₂+N₃+1, by omega⟩
  obtain ⟨δ₁, hδ₁, H⟩ := H N (by omega) hN0 hN2
  obtain ⟨δ₂, hδ₂, V⟩ := V N (by omega) hN0 hN2
  obtain ⟨δ₃, hδ₃, D⟩ := D N (by omega) hN0 hN2
  obtain ⟨δ₄, hδ₄, F⟩ := F h N (le_max_right _ _) hN0 hN2
  obtain ⟨δ₅, hδ₅, W⟩ := W 1 1 N one_pos one_pos hN0 hN2
  obtain ⟨δ₆, hδ₆, Q⟩ := quiet_prob Y (by linarith)
  obtain ⟨δ₇, hδ₇, he2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 he2
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, δ₄, δ₅, δ₆, δ₇]
    (by simp [hδ₁, hδ₂, hδ₃, hδ₄, hδ₅, hδ₆, mem_Ioi.1 hδ₇])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hδl
  refine ⟨N, hN0, hN2, δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨L₁, H⟩ := H δ hδ (hδ'.trans m1)
  obtain ⟨L₂, F⟩ := F δ hδ (hδ'.trans m4)
  obtain ⟨M₀, he2⟩ := eventually_atTop.1 (he2 ⟨hδ, hδ'.trans m7⟩)
  refine ⟨max (max L₁ L₂) (max 1 (δ*M₀)), fun m hl => ?_⟩
  have l1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hl
  have l2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hl
  have l3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have l4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have hMe : Even (N*m) := hN2.mul_right m
  have hcM {c : ℕ} (hc : c < m) : (c+1)*N ≤ N*m := by
    rw [mul_comm N m]; exact Nat.mul_le_mul_right N hc
  have hS : ∀ k ∈ (∅ : Set ℕ), Odd k := fun k hk => absurd hk (notMem_empty k)
  have sh (g : ℕ → ℝ) (c : ℕ) (hc : c < m) (hq : Quiet δ Y (c*N) g) :=
    W δ (N*m) c ∅ g hδ (hδ'.trans m5) hMe (hcM hc) hS hq
  refine ⟨fun g c hc hq => ⟨(sh g c hc hq).2.1, (sh g c hc hq).1⟩, fun c hc => ?_, ?_, fun c _ =>
    Q δ _ hδ (hδ'.trans m6), fun c hc u hu => ?_, ?_⟩
  · exact (V δ (N*m) c ∅ hδ (hδ'.trans m2) hMe (hcM hc) hS fun g hq => (sh g c hc hq).1).1
  · exact F m ∅ l2 hS
  · have h2 := (lev_measurable hδ he ρ Y ∅ (c*N) N (N*m)).comp
      (measurable_const.prodMk measurable_id : Measurable fun g : ℕ → ℝ => (u, g))
    refine D δ (c*N) _ hδ (hδ'.trans m3) (hN2.mul_left c) h2
      fun g hq hl => (sh g c hc hq).1 u hu (hl.trans (by linarith))
  · have k1 := H m l1 ∅ (Finset.empty_subset _)
    unfold KinkLower at k1
    rw [odds_empty] at k1
    have hM0 : M₀ ≤ N*m := by exact_mod_cast le_of_mul_le_mul_left l4 hδ
    have k2 := (abs_le.1 (he2 _ hM0 hMe)).1
    have k3 : (kinkLim - x)*(δ*(N*m : ℕ)) ≤ beta δ e ∅ (N*m)*(δ*(N*m : ℕ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end OracleCount.MenuSharp
