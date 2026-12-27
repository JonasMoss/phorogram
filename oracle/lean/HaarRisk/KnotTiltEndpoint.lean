module

public import HaarRisk.KnotTiltScore
import Mathlib.Tactic

/-! # Comparing endpoint scores by a change of signal

See oracle/notes/knot-stein.md, "Tilting the score", equation (8).
The original maximum dominates the original score of a winner at the
tilted endpoint. This gives the lower bound by a single application of
the fixed-tree inequality, without differentiating a maximum. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory

variable {ι : Type} (M : Menu ι)

/-- Rescale the signal by 1/(1−q) and choose prices to match the tilted score. -/
private def scaled (base target b q : ℝ) : Menu ι where
  sets := M.sets
  ne := M.ne
  cover := M.cover
  μ := fun i => M.μ i / (1-q)
  price := fun S => (∑ i ∈ S, (M.μ i / (1-q))^2) -
    (M.score 0 S - q * M.tiltedCost base target b 0 S) / (1-q)

private theorem scaled_score (base target b q : ℝ) (hq : q < 1) (z : ι → ℝ) (S : Finset ι) :
    (1-q) * (M.scaled base target b q).score z S =
      M.score z S - q * M.tiltedCost base target b z S := by
  have hq' : 1-q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have h (i : ι) : (1-q) * ((M.μ i / (1-q) + z i)^2 - (M.μ i / (1-q))^2) =
      (M.μ i + z i)^2 - (M.μ i)^2 - q * z i^2 := by
    field_simp
    ring
  have he := Finset.sum_congr (s₁ := S) rfl (fun i _ => h i)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at he
  simp only [score, scaled, tiltedCost, loss, Pi.zero_apply, add_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_sub_distrib, Finset.sum_const_zero]
  rw [← sub_add, mul_add, mul_div_cancel₀ _ hq']
  linarith only [he]

private theorem scaled_fixed (base target b q : ℝ) (S : Finset ι) :
    (M.scaled base target b q).fixed (base / (1-q)^2) S =
      M.fixed base S + (1/(1-q)^2 - 1) * (M.fixed base S - S.card) := by
  simp only [scaled, fixed, div_pow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div]
  ring

private theorem scaled_loss (base target b q : ℝ) (z : ι → ℝ) (S : Finset ι) :
    (M.scaled base target b q).loss (base / (1-q)^2) z S =
      M.loss base z S + (1/(1-q)^2 - 1) * (M.fixed base S - S.card) := by
  simp only [scaled, fixed, loss, div_pow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div]
  ring

private theorem scale_range {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) :
    b^3 < 1 ∧ 0 ≤ 1/(1-b^3)^2 - 1 ∧ 1/(1-b^3)^2 - 1 ≤ 4*b^3 := by
  have hp : 0 ≤ b^3 := by positivity
  have hq : b^3 ≤ 1/4 :=
    (pow_le_pow_left₀ hb.le hb' 3).trans (by norm_num)
  have hu : 0 < 1-b^3 := by linarith
  refine ⟨by linarith, sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr ?_),
    sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).mpr ?_)⟩
  · nlinarith
  · have he : 0 ≤ b^3 * (2 - 7*b^3 + 4*(b^3)^2) :=
      mul_nonneg hp (by linarith [sq_nonneg (b^3)])
    linarith only [he]

private theorem scaled_cost {base target b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16)
    (z : ι → ℝ) (S : Finset ι) (ht : target ≤ M.fixed base S)
    (hg : (S.card : ℝ) ≤ M.fixed base S) :
    let q := b^3
    let N := M.scaled base target b q
    let c := base / (1-q)^2
    N.loss c z S - b^2*(N.fixed c S - target) + 8*q*S.card ≤
      M.tiltedCost base target b z S + 8*q*target := by
  obtain ⟨_, hl, hu⟩ := scale_range hb hb'
  dsimp only
  rw [scaled_loss, scaled_fixed, tiltedCost]
  have hq : 8*b^3 ≤ b^2/2 := by
    linarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg b)]
  have h0 := sub_nonneg.mpr hg
  have h1 := mul_nonneg (sq_nonneg b) (mul_nonneg hl h0)
  have h2 := mul_le_mul_of_nonneg_right hu h0
  have h3 := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr ht)
  have h4 := mul_nonneg (pow_nonneg hb.le 3) h0
  linarith only [h1, h2, h3, h4]

private theorem compare_winner {base target b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16)
    (z : ι → ℝ) (S : Finset ι) (ht : target ≤ M.fixed base S)
    (hg : (S.card : ℝ) ≤ M.fixed base S) (hw : (M.scaled base target b (b^3)).Wins z S) :
    let q := b^3
    let N := M.scaled base target b q
    let c := base / (1-q)^2
    q*(N.loss c z S - b^2*(N.fixed c S - target) + 8*q*S.card) ≤
      M.H M.sets M.ne base target b 0 z - M.H M.sets M.ne base target b q z +
        q*(8*q*target) := by
  intro q N c
  have hl : M.score z S ≤ M.H M.sets M.ne base target b 0 z := by
    simpa only [zero_mul, sub_zero] using M.score_le_H (hs := M.ne) hw.1 base target b 0 z
  have hq : q < 1 := (scale_range hb hb').1
  have hu : M.H M.sets M.ne base target b q z ≤ M.score z S - q * M.tiltedCost base target b z S := by
    apply Finset.sup'_le
    intro U hU
    rw [← M.scaled_score base target b q hq z U, ← M.scaled_score base target b q hq z S]
    exact mul_le_mul_of_nonneg_left (hw.2 U hU) (sub_nonneg.mpr hq.le)
  have hc : N.loss c z S - b^2*(N.fixed c S - target) + 8*q*S.card ≤
      M.tiltedCost base target b z S + 8*q*target :=
    M.scaled_cost hb hb' z S ht hg
  linarith only [hl, hu, mul_le_mul_of_nonneg_left hc (show 0 ≤ q from pow_nonneg hb.le _)]

variable [DecidableEq ι] [Fintype ι]

/-- Equation (8) on the full menu, with arbitrary deterministic prices. -/
theorem tilt_full {base target b : ℝ}
    (hjoin : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets →
      target ≤ M.fixed base (A.biUnion id))
    (hbias : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets →
      ((A.biUnion id).card : ℝ) ≤ M.fixed base (A.biUnion id))
    (hb : 0 < b) (hb' : b ≤ 1/16) :
    (1-8*b^3)*target*b^3 ≤ (∫ z, M.H M.sets M.ne base target b 0 z ∂law ι) -
      ∫ z, M.H M.sets M.ne base target b (b^3) z ∂law ι := by
  let q := b^3
  let N := M.scaled base target b q
  let c := base / (1-q)^2
  obtain ⟨pick, hp⟩ := N.has_winner
  have hN (A : Finset (Finset ι)) (ha : A.Nonempty) (hs : A ⊆ N.sets) :
      target ≤ N.fixed c (A.biUnion id) := by
    unfold N c
    rw [M.scaled_fixed]
    exact le_add_of_le_of_nonneg (hjoin A ha hs)
      (mul_nonneg (scale_range hb hb').2.1 (sub_nonneg.mpr (hbias A ha hs)))
  have hc (z : ι → ℝ) :
      q*(N.loss c z (pick z) - b^2*(N.fixed c (pick z) - target) + 8*q*(pick z).card) ≤
      M.H M.sets M.ne base target b 0 z - M.H M.sets M.ne base target b q z +
        q*(8*q*target) := by
    have hs : {pick z} ⊆ M.sets := Finset.singleton_subset_iff.mpr (hp z).1
    exact M.compare_winner hb hb' z _ (by simpa using hjoin _ (Finset.singleton_nonempty _) hs)
      (by simpa using hbias _ (Finset.singleton_nonempty _) hs) (hp z)
  have hl := N.loss_int c pick hp
  have hf := N.fixed_int c pick hp
  have ht := integrable_const (μ := law ι) target
  have hcard := (N.count_int pick hp).const_mul (8*q)
  have hw : Integrable (fun z => b^2 * (N.fixed c (pick z) - target)) (law ι) :=
    (hf.sub ht).const_mul _
  have hd : Integrable (fun z => N.loss c z (pick z) - b^2 * (N.fixed c (pick z) - target))
      (law ι) := hl.sub hw
  have hH := M.H_int M.sets M.ne base target b
  have hh : Integrable (fun z => M.H M.sets M.ne base target b 0 z -
      M.H M.sets M.ne base target b q z) (law ι) := (hH 0).sub (hH q)
  have he := integral_mono ((hd.fun_add hcard).const_mul q)
    (hh.fun_add (integrable_const (q*(8*q*target)))) hc
  rw [integral_const_mul, integral_add hd hcard, integral_sub hl hw,
    integral_const_mul, integral_sub hf ht, integral_const_mul,
    integral_add hh (integrable_const _), integral_sub (hH 0) (hH q)] at he
  simp only [integral_const, probReal_univ, one_smul] at he
  have hr := N.retained pick hp hN b hb hb'
  unfold q at he
  linarith only [he, mul_le_mul_of_nonneg_left hr (pow_nonneg hb.le 3)]

end OracleCount.Knot.Menu
