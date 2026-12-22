module

public import Count.Mass
public import Count.Cuts
public import Count.Drift
public import Count.Triples

/-! Exact realization of one physical curve at one scale. Each segment
accounts for its left jump, the intervening drift and the change at its
right knot. In particular the last step of one segment precedes the jump
of the next if a knot and a jump coincide. -/

open MeasureTheory Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {τ : Finset ℝ} {u v : ℝ → ℝ} {ε : ℝ} {n j : ℕ} {t : ℕ → ℝ}

theorem Cuts.mixed_sum (h : Cuts τ v n t) {F : ℕ → ℝ} (f g : ℝ → ℝ) (c : ℝ)
    (hg : IntervalIntegrable g volume 0 1)
    (hF : ∀ i < n, F i = (if t i ∈ τ then f (t i) else 0) +
      c * (∫ x in t i..t (i+1), g x)) :
    ∑ i ∈ Finset.range n, F i = (∑ s ∈ τ, f s) + c * (∫ x in (0:ℝ)..1, g x) := by
  have hi (i : ℕ) (hi : i < n) : IntervalIntegrable g volume (t i) (t (i+1)) := by
    apply hg.mono_set
    rw [uIcc_of_le (h.inc hi).le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (h.mem hi.le).1 (h.mem (i := i+1) hi).2
  rw [Finset.sum_congr rfl (fun i hi => hF i (Finset.mem_range.mp hi)),
    Finset.sum_add_distrib, h.jump_sum, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals hi, h.start, h.finish]

/-- Auxiliary values outside the n segments never contribute. -/
def segmentDrift (s t : ℝ) : Tube.Move :=
  if h : s ≤ t then .drift (t-s) (sub_nonneg.mpr h) else .step 0

theorem segmentDrift_eq {s t : ℝ} (h : s < t) :
    segmentDrift s t = .drift (t-s) (sub_nonneg.mpr h.le) := by
  simp [segmentDrift, h.le]

/-- The finite moves reproduce the joint mass and the actual
compensated sum for the terminal test, with no loss in either identity. -/
theorem realize_scale (he : 0 < ε) (ha : ε ≤ width j)
    (hτ : ∀ s ∈ τ, s ∈ Ico (0:ℝ) 1) (hu : HasEnergyOn u 0 1 1) (hv : Rounded u j v) :
    ∃ p : Tube.Path ε, p.a = width j ∧
      p.X 0 = preState ε τ 0 - v 0 ∧ p.X p.n = preState ε τ 1 - v 1 ∧
      (∑ i ∈ Finset.range p.n, Tube.variation (p.m i)) ≤ 2 ∧
      p.total = (τ.card:ℝ) * ε^2 + 1 ∧
      p.integral = realization ε τ (fun x => Tube.test (width j) ε (preState ε τ x - v x)) ∧
      p.ratio * width j = tubeMass ε τ u (width j) := by
  classical
  obtain ⟨n,t,h⟩ := exists_cuts hτ hu hv
  let Z := preState ε τ
  let X (i : ℕ) := Z (t i) - v (t i)
  let Y (i : ℕ) := Z (t i) + (if t i ∈ τ then ε else 0) - v (t i)
  let W (i : ℕ) := Z (t (i+1)) - v (t i)
  let J (i : ℕ) : Tube.Move := if t i ∈ τ then .jump else .step 0
  let D (i : ℕ) := segmentDrift (t i) (t (i+1))
  let K (i : ℕ) := Tube.Move.step (v (t i) - v (t (i+1)))
  let U (i : ℕ) (_ : ℝ) := Z (t i) - u (t i)
  let H (x : ℝ) := Tube.test (width j) ε (Z x - v x)
  let A (x : ℝ) := if |Z x - u x| ≤ width j then (1:ℝ) else 0
  have drift (i : ℕ) (hi : i < n) : ∃ z : ℝ → ℝ,
      Tube.close (width j) ε (Y i) z (D i) ∧
      Tube.mass (width j) ε z (D i) = (∫ x in t i..t (i+1), A x) ∧
      Tube.comp (width j) ε (Y i) (D i) = -(∫ x in t i..t (i+1), H x) / ε := by
    unfold D
    rw [segmentDrift_eq (h.inc hi)]
    exact drift_realization (h.mem hi.le).1 (h.inc hi) (h.mem (i := i+1) hi).2 hu
      (h.flat i hi) hv.approx (fun _ hx => h.pre ε hi hx)
  choose! z hc hm hi using drift
  have h₀ (i : ℕ) (_ : i < n) : Y i = Tube.advance ε (X i) (J i) := by
    by_cases hj : t i ∈ τ <;> simp [X,Y,J,hj,Tube.advance]; ring
  have h₁ (i : ℕ) (hi : i < n) : W i = Tube.advance ε (Y i) (D i) := by
    unfold D
    rw [segmentDrift_eq (h.inc hi)]
    have eq := h.pre ε hi (show t (i+1) ∈ Ioc (t i) (t (i+1)) from ⟨h.inc hi,le_rfl⟩)
    simp only [Tube.advance, W, Y, Z, eq]
    ring
  have h₂ (i : ℕ) (_ : i < n) : X (i+1) = Tube.advance ε (W i) (K i) := by
    unfold W X K Tube.advance
    ring
  have hJ (i : ℕ) (hi : i < n) : Tube.close (width j) ε (X i) (U i) (J i) := by
    by_cases hj : t i ∈ τ
    · simp only [J, hj, ite_true, Tube.close, X, U]
      rw [show Z (t i) - v (t i) - (Z (t i) - u (t i)) = u (t i) - v (t i) by ring]
      exact hv.approx _ (h.mem hi.le)
    · simp [J,hj,Tube.close]
  obtain ⟨p,hp,hstart,hend,hvar,htotal,hcomp,hmass⟩ :=
    triples_path n J D K U z (fun _ _ => 0) X Y W he ha h₀ h₁ h₂ hJ hc (fun _ _ => True.intro)
  refine ⟨p,hp,by simpa [X,h.start] using hstart,by simpa [X,h.finish] using hend,?_,?_,?_,?_⟩
  · rw [hvar]
    refine le_trans (Finset.sum_le_sum fun i hi' => ?_) (h.variation hv)
    have hd := segmentDrift_eq (h.inc (Finset.mem_range.mp hi'))
    by_cases hj : t i ∈ τ <;> simp [J,hj,D,hd,K,Tube.variation]
  · rw [htotal]
    trans (∑ _ ∈ τ, ε^2) + 1 * (∫ _ in (0:ℝ)..1, (1:ℝ))
    · apply h.mixed_sum (fun _ => ε^2) (fun _ => 1) 1 intervalIntegrable_const
      intro i hi'
      have hd := segmentDrift_eq (h.inc hi')
      by_cases hj : t i ∈ τ <;> simp [J,hj,D,hd,K,Tube.budget]
    · simp
  · rw [hcomp]
    have hH : IntervalIntegrable H volume 0 1 :=
      hv.rule_integrable hu (Tube.continuous_test _ _).measurable (Tube.test_mem he ha)
        (measurable_preState ε τ)
    trans (∑ s ∈ τ, ε * H s) + (-(1/ε)) * (∫ x in (0:ℝ)..1, H x)
    · apply h.mixed_sum (fun x => ε * H x) H (-(1/ε)) hH
      intro i hi'
      rw [hi i hi']
      by_cases hj : t i ∈ τ <;> simp [J,hj,X,K,Tube.comp,H] <;> ring
    · change _ = realization ε τ H
      rw [realization, ← Finset.mul_sum]
      ring
  · rw [hmass]
    obtain ⟨hint,heq⟩ := tubeTime_integral hu ε (width j) τ
    trans (∑ s ∈ τ, if |Z s - u s| ≤ width j then ε^2 else 0) +
      1 * (∫ x in (0:ℝ)..1, A x)
    · apply h.mixed_sum _ A 1 hint
      intro i hi'
      rw [hm i hi']
      by_cases hj : t i ∈ τ <;> simp [J,hj,U,K,Tube.mass]
    · unfold A Z
      rw [heq, one_mul, add_comm]
      rfl

end OracleCount
