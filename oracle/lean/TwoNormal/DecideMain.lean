module

public import TwoNormal.DecideEvent
import Mathlib.Tactic

/-!
# The decision

`decision : Decision`. The constants are chosen in the order of `events`: first `ε₁` and `g` so
that `phiT` and `phiN` with `ε₀ = δ = 0` are below `η / 2` (`small_one`), then `ε₀` and `δ` so that
they are below `η` (`small_two`). Then `local_one` applies for large `n`.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open TameBins

/-- The first choice: `ε₁` and `g`. -/
theorem small_one {K : ℕ} (Rc η : ℝ) (hη : 0 < η) (ℓ p : Fin K → ℝ) (hℓ : ∀ k, 0 < ℓ k) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ k, phiT Rc q.1 q.2 0 0 (ℓ k) (p k) < η / 2 ∧
      phiN Rc q.1 q.2 0 0 (ℓ k) (p k) < η / 2 ∧ 8 * q.2 < ℓ k := by
  refine eventually_all.2 fun k => ?_
  have e1 : ∀ q : ℝ × ℝ, phiT Rc q.1 q.2 0 0 (ℓ k) (p k) =
      2 * (48 * Rc * (q.1 + Rc * q.2 / ℓ k) / ℓ k) := by
    intro q; simp only [phiT, phi₁]; ring
  have e2 : ∀ q : ℝ × ℝ, phiN Rc q.1 q.2 0 0 (ℓ k) (p k) =
      2 * (8 * (q.1 + Rc * q.2 / ℓ k) * (4 * Rc + (q.1 + Rc * q.2 / ℓ k)) / ℓ k +
        192 * Rc ^ 2 * q.2 / (ℓ k * p k)) := by
    intro q; simp only [phiN]; ring
  simp only [e1, e2]
  have c1 : Continuous fun q : ℝ × ℝ => 2 * (48 * Rc * (q.1 + Rc * q.2 / ℓ k) / ℓ k) := by
    fun_prop
  have c2 : Continuous fun q : ℝ × ℝ =>
      2 * (8 * (q.1 + Rc * q.2 / ℓ k) * (4 * Rc + (q.1 + Rc * q.2 / ℓ k)) / ℓ k +
        192 * Rc ^ 2 * q.2 / (ℓ k * p k)) := by fun_prop
  have c3 : Continuous fun q : ℝ × ℝ => 8 * q.2 := by fun_prop
  have h2 : 0 < η / 2 := by positivity
  refine ((c1.tendsto 0).eventually_lt_const (by simpa using h2)).and
    (((c2.tendsto 0).eventually_lt_const (by simpa using h2)).and
      ((c3.tendsto 0).eventually_lt_const (by simpa using hℓ k)))

/-- The second choice: `ε₀` and `δ`. -/
theorem small_two {K : ℕ} (Rc ε₁ g η : ℝ) (ℓ p : Fin K → ℝ)
    (h1 : ∀ k, phiT Rc ε₁ g 0 0 (ℓ k) (p k) < η ∧ phiN Rc ε₁ g 0 0 (ℓ k) (p k) < η) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, (∀ k, phiT Rc ε₁ g q.1 q.2 (ℓ k) (p k) < η ∧
      phiN Rc ε₁ g q.1 q.2 (ℓ k) (p k) < η) ∧ q.1 < 1 / 10 := by
  refine (eventually_all.2 fun k => ?_).and ?_
  · have c1 : Continuous fun q : ℝ × ℝ => phiT Rc ε₁ g q.1 q.2 (ℓ k) (p k) := by
      unfold phiT phi₁; fun_prop
    have c2 : Continuous fun q : ℝ × ℝ => phiN Rc ε₁ g q.1 q.2 (ℓ k) (p k) := by
      unfold phiN; fun_prop
    exact ((c1.tendsto 0).eventually_lt_const (h1 k).1).and
      ((c2.tendsto 0).eventually_lt_const (h1 k).2)
  · have c3 : Continuous fun q : ℝ × ℝ => q.1 := by fun_prop
    exact (c3.tendsto 0).eventually_lt_const (by norm_num)

/-- A point near `0` in the plane, from two small positive numbers. -/
theorem near_zero {P : ℝ × ℝ → Prop} (hP : ∀ᶠ q in 𝓝 0, P q) :
    ∃ r > 0, ∀ a b : ℝ, 0 < a → a < r → 0 < b → b < r → P (a, b) := by
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨r, hr, fun a b a0 a1 b0 b1 => H ?_⟩
  rw [Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, abs_of_pos a0, abs_of_pos b0]
  exact max_lt a1 b1

/-- **The decision.** -/
theorem decision : Decision := by
  intro h K J hh hJ η hη
  set ℓ : Fin K → ℝ := fun k => sSup (J k) - sInf (J k)
  set p : Fin K → ℝ := fun k => (law h).real (J k)
  have hℓ : ∀ k, 0 < ℓ k := fun k => sub_pos.2 (Bump.flat_level hh hJ k).1
  obtain ⟨Rc, hR1, hev⟩ := events hh hJ hη
  obtain ⟨r, hr, HA⟩ := near_zero (small_one Rc η hη ℓ p hℓ)
  obtain ⟨g, g0, g1, hev2⟩ := hev (r / 2) (by positivity) (r / 2) (by positivity)
  have hA := HA (r / 2) g (by positivity) (by linarith) g0 (by linarith)
  have hB := small_two Rc (r / 2) g η ℓ p fun k =>
    ⟨(hA k).1.trans (by linarith), (hA k).2.1.trans (by linarith)⟩
  obtain ⟨r', hr', HB⟩ := near_zero hB
  set ε₀ := r' / 2
  have e0 : 0 < ε₀ := by positivity
  have hR0 : 0 < Rc + 1 := by linarith
  obtain ⟨δ, d0, d1, hL⟩ := hev2 ε₀ e0 (min (r' / 2) (min (g / 2) (ε₀ * g / (Rc + 1))))
    (by positivity)
  have d2 : δ ≤ r' / 2 := d1.trans (min_le_left _ _)
  have d3 : δ ≤ g / 2 := d1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ ε₀ * g / (Rc + 1) := d1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC := HB ε₀ δ e0 (by simp only [ε₀]; linarith) d0 (by linarith)
  filter_upwards [hL, Bump.ready hh hJ, n_conds hh hJ (by linarith : 0 ≤ Rc) e0] with
    n ⟨S, hS, hSη, hQ⟩ hRd hN
  refine ⟨S, hS, hSη, fun X hX s hs k => ?_⟩
  obtain ⟨hinj, hglob, hgood⟩ := hQ X hX
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hN k
  have L := local_one hRd hh hJ k hR1 e0 hC.2.le (by positivity) g0 ((hA k).2.2.le) d0
    (by linarith) (by rw [le_div_iff₀ hR0] at d4; linarith) n1 n2 n3 n4 n5 n6 n7 hinj hglob
    (hgood k) hs
  exact ⟨fun t => (L.1 t).trans (by linarith [(hC.1 k).1]),
    fun t => (L.2 t).trans (by linarith [(hC.1 k).2])⟩

end TwoNormal.Decide
