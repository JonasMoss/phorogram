module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Length of a quadratic near tie

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
On each side of the vertex the permitted distances from it lie in
one interval. The width bound is uniform in the height of the vertex.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {d ε : ℝ}

/-- The length bound on one piece, also valid when the target equals the minimum. -/
theorem quadratic_tie_volume {a : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (ha : 2/d ≤ a)
    (b c v : ℝ) :
    volume {z : ℝ | |a*z^2 + b*z + c - v| ≤ 2*ε} ≤ ENNReal.ofReal (4*√(ε*d)) := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have had : 2 ≤ a*d := (div_le_iff₀ hd).mp ha
  let t := -b/(2*a)
  let q := (v - c + a*t^2 - 2*ε) / a
  let R := √q
  let w := 2*√(ε*d)
  have hR : 0 ≤ R := sqrt_nonneg _
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : 4*ε ≤ a*w^2 := by
    rw [show w^2 = 4*(ε*d) by unfold w; rw [mul_pow, sq_sqrt (by positivity)]; ring]
    linarith only [mul_le_mul_of_nonneg_left had hε, hε]
  have hsub : {z : ℝ | |a*z^2 + b*z + c - v| ≤ 2*ε} ⊆
      Icc (t-R-w) (t-R) ∪ Icc (t+R) (t+R+w) := by
    intro z hz
    change |a*z^2 + b*z + c - v| ≤ 2*ε at hz
    have he : a*(z-t)^2 - a*q = a*z^2 + b*z + c - v + 2*ε := by
      dsimp only [q,t]
      field_simp
      ring
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    have h₁ : R ≤ |z-t| := by
      rw [← sq_le_sq₀ hR (abs_nonneg _), sq_abs, show R^2 = max q 0 from sq_sqrt']
      exact max_le ((mul_le_mul_iff_right₀ ha').mp (by linarith only [hl,he])) (sq_nonneg _)
    have h₂ : |z-t| ≤ R+w := by
      rw [← sq_le_sq₀ (abs_nonneg _) (add_nonneg hR hw), sq_abs]
      have hzu : (z-t)^2 ≤ q + w^2 :=
        (mul_le_mul_iff_right₀ ha').mp (by linarith only [hu,he,hw'])
      have hq : q ≤ R^2 := by rw [show R^2 = max q 0 from sq_sqrt']; exact le_max_left _ _
      linarith only [hzu,hq,mul_nonneg hR hw]
    rcases le_abs.mp h₁ with h|h
    · exact Or.inr ⟨by linarith, by linarith [(abs_le.mp h₂).2]⟩
    · exact Or.inl ⟨by linarith [(abs_le.mp h₂).1], by linarith⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, show t-R-(t-R-w) = w by ring,
    show t+R+w-(t+R) = w by ring, ← ENNReal.ofReal_add hw hw]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold w; ring))

theorem quadratic_tie_length {a : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (ha : 2/d ≤ a)
    (b c v : ℝ) :
    volume.real {z : ℝ | |a*z^2 + b*z + c - v| ≤ 2*ε} ≤ 4*√(ε*d) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (quadratic_tie_volume hd hε ha b c v)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- A cover by possible active quadratics suffices. Overlaps and ties are allowed. -/
theorem quadratic_tie_cover {ι : Type*} (I : Finset ι) (a b c : ι → ℝ)
    {s : Set ℝ} {v : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (ha : ∀ i ∈ I, 2/d ≤ a i)
    (hs : ∀ z ∈ s, ∃ i ∈ I, |a i*z^2 + b i*z + c i - v| ≤ 2*ε) :
    volume s ≤ ENNReal.ofReal (I.card * (4*√(ε*d))) := by
  let E := fun i => {z : ℝ | |a i*z^2 + b i*z + c i - v| ≤ 2*ε}
  have hsub : s ⊆ ⋃ i ∈ I, E i := by
    intro z hz
    obtain ⟨i,hi,he⟩ := hs z hz
    exact mem_biUnion hi he
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul I _ (ENNReal.ofReal (4*√(ε*d)))
    (fun i hi => quadratic_tie_volume hd hε (ha i hi) (b i) (c i) v)).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end OracleCount.GridCone
