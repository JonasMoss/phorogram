import Pilot

/-! Alignment of the final histogram with the two pilot step functions. -/
namespace Phorograms.Pilot
open MeasureTheory ProbabilityTheory Histogram Refinement
noncomputable section

variable {P : Grid} {k L N : ℕ} {f g d : ℝ → ℝ} {δ r : ℝ}

/-- A certificate that the fine cells tile each of the specified intervals
and carry its constant pilot value. -/
structure Tiling (P : Grid) (k : ℕ) (left right value tag : ℕ → ℝ) where
  start : ℕ → ℕ
  first : start 0 = 0
  last : start k = P.m
  step : ∀ i < k, start i ≤ start (i+1) ∧ start (i+1) ≤ P.m
  endpoints : ∀ i < k, P.t (start i) = left i ∧ P.t (start (i+1)) = right i
  tags : ∀ i < k, ∀ j ∈ Finset.Ico (start i) (start (i+1)), tag j = value i

lemma tiled_loss {l b c v : ℕ → ℝ} (T : Tiling P k l b c v)
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1) :
    (∑ j ∈ Finset.range P.m, loss f (P.t j) (P.t (j+1)) (v j)) =
    ∑ i ∈ Finset.range k, loss f (l i) (b i) (c i) := by
  let z := fun j => loss f (P.t j) (P.t (j+1)) (v j)
  let F := fun i => ∑ j ∈ Finset.range (T.start i), z j
  have eq (i : ℕ) (hi : i ∈ Finset.range k) :
      loss f (l i) (b i) (c i) = F (i+1) - F i := by
    have h := Finset.mem_range.mp hi
    have hs := T.step i h
    unfold F
    rw [← Finset.sum_Ico_eq_sub z hs.1]
    have he : (∑ j ∈ Finset.Ico (T.start i) (T.start (i+1)), z j) =
        ∑ j ∈ Finset.Ico (T.start i) (T.start (i+1)),
          loss f (P.t j) (P.t (j+1)) (c i) :=
      Finset.sum_congr rfl fun j hj => by unfold z; rw [T.tags i h j hj]
    rw [he, ← (T.endpoints i h).1, ← (T.endpoints i h).2]
    unfold loss
    symm
    apply intervalIntegral.sum_integral_adjacent_intervals_Ico hs.1
    intro j hj
    obtain ⟨ha,hab,hb⟩ := P.ends j (hj.2.trans_le hs.2)
    simp_rw [show ∀ x, (f x-c i)^2 = f x^2-2*c i*f x+(c i)^2 by intro x; ring]
    exact ((subint hf2 ha hab.le hb).sub
      ((subint hf ha hab.le hb).const_mul _)).add intervalIntegrable_const
  rw [Finset.sum_congr rfl eq, Finset.sum_range_sub]
  simp [F,T.first,T.last,z]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Fin L → Ω → ℝ} {Y : Fin N → Ξ → ℝ}

structure Aligned (X : Fin L → Ω → ℝ) (ω : Ω) (k : ℕ)
    (A : Refinement P r (1/k) δ) where
  heights : Tiling P k (knot k) (fun j => knot k (j+1)) (fun j => height X k j ω) A.F
  slopes : Tiling P (k-1) (fun j => j*(1/(k:ℝ)))
    (fun j => if j+2 = k then j*(1/(k:ℝ))+1/k+1/k else j*(1/(k:ℝ))+1/k)
    (fun j => slope X (j*(1/(k:ℝ))) (1/k) ω) A.D

theorem pilot_risk (hL : 0 < L) (hN : 0 < N) (hk : 2 ≤ k)
    (H : Density f g) (H2 : Second g d) (S : Sample μ X f) (T : Sample ν Y f)
    (hr : 0 < r) (hn : r^3 = N) (hd : 0 < δ) (h1 : δ ≤ 1)
    (G : Ω → Grid) (A : ∀ ω, Refinement (G ω) r (1/k) δ)
    (tiles : ∀ ω, Aligned X ω k (A ω))
    (u : Ω → ℕ → ℝ) {M base : ℝ}
    (hu : ∀ ω j, j < (G ω).m → δ ≤ u ω j ∧ u ω j ≤ M)
    (hc : ∀ ω, designCost (G ω) f g (u ω) ≤ base)
    (hi : Integrable (fun ω => r^2 * ν[(G ω).error Y f]) μ) :
    (∫ ω, r^2 * ν[(G ω).error Y f] ∂μ) ≤
      Refinement.upper δ base (∫ x in (0:ℝ)..1, g x ^ 2) (1/(r*(1/k))) M
        ((∫ x in (0:ℝ)..1, g x ^ 2)/(k:ℝ)^2 + k/(L:ℝ))
        (16*(k:ℝ)^3/L + 16*(∫ x in (0:ℝ)..1, d x ^ 2)/(k:ℝ)^2) := by
  have hk' : 0 < k := by omega
  have hu' := mise hL H S k hk'
  have hv' := slope_risk hL S H H2 hk
  apply average_bound hd hi hu'.1 hv'.1 hu'.2 hv'.2
  apply Filter.Eventually.of_forall
  intro ω
  exact (A ω).conditional_bound hr (by positivity) hd h1 H hN T hn (u ω) (hu ω) (hc ω)
    (tiled_loss (tiles ω).heights H.hf H.hf2).le (tiled_loss (tiles ω).slopes H.hd H.hd2).le
end
end Phorograms.Pilot
