module
public import GridCounts.StableRevealRange
public import GridCounts.StableRevealRegular
import Mathlib.Tactic

/-! # Adaptive signed prefixes visit almost every reference knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The target can depend on the grid and observed heights through a stable test.
The radius is a fixed multiple of a typical bin width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : RevealPlan v} {p : Path × Path}

private theorem reveal_round {d t : ℝ} (hu : 0 < u) (he : t = (1/u)^((1:ℝ)/5))
    (hd : 0 < d) (ht : 1 ≤ t) (ht' : 1/d ≤ t) :
    ∃ D : ℝ, ∃ H : ℕ, d/t^2 ≤ D ∧ D ≤ 2*(d/t^2) ∧ D = H*u := by
  have ht₀ := zero_lt_one.trans_le ht
  have hut : u ≤ d/t^2 := by
    rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr (jump_units hu he).1]
    have h : 1 ≤ d*t^3 := (div_le_iff₀' hd).mp (ht'.trans (le_self_pow₀ ht (by decide : 3 ≠ 0)))
    field_simp
    linarith only [h]
  let H := ⌈d/t^2/u⌉₊
  refine ⟨H*u,H,(div_le_iff₀ hu).mp (Nat.le_ceil _),?_,rfl⟩
  have h₀ : (H:ℝ) < d/t^2/u+1 := Nat.ceil_lt_add_one (by positivity)
  have h₁ := mul_lt_mul_of_pos_right h₀ hu
  rw [add_mul,div_mul_cancel₀ _ hu.ne'] at h₁
  linarith only [hut,h₁]

/-- For most zero-price knots, every signed optimum to a later knot selected
by a stable plan visits a neighborhood of uniformly bounded microscopic width. -/
theorem stable_reveal_plan {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ α > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β : ℝ, |β| ≤ α → ∀ rule : RevealPlan (linePrice u β),
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route (latticeSites 0 u) 0 (u*k) x j →
        BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*L*t ∧
          ∀ i ∉ I, ∀ b : ℕ, i+2 ≤ b → b ≤ j →
          rule.test (latticeSites 0 u) (linePath p) (x (i+1)) (x b) x j →
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route (latticeSites 0 u) 0 (x b) y m →
          BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) y m →
          ∃ l ≤ m, |y l-x (i+1)| ≤ M/t^2 := by
  have hq' : 0 < q/3 := by positivity
  have hε' : 0 < ε/5 := by positivity
  obtain ⟨a,ha,B,hB,δ,hδ,hb⟩ := stable_triples hR hε' hq'
  obtain ⟨g,hg,hturn⟩ := stable_visit_signed_turns ha hB hε' hq'
  let d := a/(2*B)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨α,hα,M,hM,hwin⟩ := stable_reveal_range hR hq' hε' hd hB hg
  refine ⟨α,hα,M,hM,?_⟩
  filter_upwards [hb,hturn,hwin,stable_large_scale.eventually_ge_atTop (1/(ε/5)),
    stable_large_scale.eventually_ge_atTop 1,stable_large_scale.eventually_ge_atTop (1/d),
    self_mem_nhdsWithin] with u hb hturn hwin ht ht₀ ht₁ hu k hk hl hr β hβ rule t L
  change 0 < u at hu
  have ht' : 0 < t := by unfold t; positivity
  have hl' : 1 ≤ L := hl
  obtain ⟨D,H,hD,hD',hDu⟩ := reveal_round hu (show t = _ from rfl) hd ht₀ ht₁
  have hD₀ : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hDs : D*(B/t^2) ≤ a/t^4 := by
    refine (mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ B/t^2)).trans_eq ?_
    unfold d
    field_simp
  obtain ⟨E,hE,he⟩ := hb k hk hl hr
  obtain ⟨F,hF,hf'⟩ := hturn k hk hl 0 (by simp)
  obtain ⟨G,hG,hg'⟩ := hwin k hk hl hr hD hD' hDu β hβ rule
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp₂
  obtain ⟨P,hP,hc⟩ := hf' p hp₂
  obtain ⟨J,hJ,hj⟩ := hg' p hp₃ hx ox
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hc
  have hs := sampleSites_finite 0 0 (u*k) hu
  obtain ⟨I,hI,hreg⟩ := hx.reveal_regular hs ox hD₀ (by positivity) hDs hc (by positivity) J
  have hx' := he p hp₁ (hx.turnNear_of_best hs ox (by positivity))
  refine ⟨I,((Nat.cast_le (α:=ℝ)).mpr hI).trans ?_,?_⟩
  · push_cast
    have h₁ : 1 ≤ ε/5*t := (div_le_iff₀' hε').mp ht
    have htL := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε'.le hl') ht'.le
    unfold L t at *
    linarith only [hx',hP,hJ,h₁,htL]
  intro i hi b hib hb hrule y m hy oy
  obtain ⟨hw,hw',hl₁,hr₁,hm,hn⟩ := hreg i hi (hib.trans hb)
  exact hj i hw hw' hl₁ hr₁ hm hn b hib hb hrule hy oy

/-- An assigned rule can inspect all the zero-price knot times. For most knots, every
signed optimum ending at the selected later knot visits a bounded neighborhood. -/
theorem stable_reveal_rule {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ α > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β : ℝ, |β| ≤ α → ∀ rule : ℝ → Finset ℝ → ℝ,
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route (latticeSites 0 u) 0 (u*k) x j →
        BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*L*t ∧
          ∀ i ∉ I, ∀ b : ℕ, i+2 ≤ b → b ≤ j → tollEndpoint rule (x (i+1)) x j = x b →
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route (latticeSites 0 u) 0 (x b) y m →
          BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) y m →
          ∃ l ≤ m, |y l-x (i+1)| ≤ M/t^2 := by
  obtain ⟨α,hα,M,hM,h⟩ := stable_reveal_plan hR hε hq
  refine ⟨α,hα,M,hM,?_⟩
  filter_upwards [h] with u h k hk hl hr β hβ rule
  exact h k hk hl hr β hβ (RevealPlan.times (linePrice u β) rule)

end OracleCount.GridCone
