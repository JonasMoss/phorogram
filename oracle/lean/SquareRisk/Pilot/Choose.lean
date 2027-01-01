module

public import SquareRisk.Pilot.Tail
public import JumpRisk.Tree.Clip

/-! # The choice by a second sample

The candidates have values in [0,G]. The density is not bounded, so the variance of the score has
two parts: f ≤ t, and the rest of mass μ. `choose_risk`: the mean error of the chosen candidate is
at most three times that of any candidate, plus 8tS/m + G²μ/(2t) for S candidates. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk GeneralPilot
variable {f g g' : ℝ → ℝ} {m : ℕ} {G t μ : ℝ}

theorem cand_mul (h : QDens f) (hg : Cand G g) :
    IntervalIntegrable (fun x => f x * g x) volume 0 1 := by
  have h1 := (h.nice 0 1 le_rfl zero_le_one le_rfl).1
  refine (h1.mul_const G).mono_fun (h.meas.mul hg.meas).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h2 := h.nonneg x
  have h3 := hg.nonneg x
  have h4 := hg.le x
  beta_reduce
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (mul_nonneg h2 (h3.trans h4))]
  gcongr

theorem dist_int (h : QDens f) (hg : Cand G g) :
    IntervalIntegrable (fun x => (g x - f x) ^ 2) volume 0 1 := by
  have h1 := (h.nice 0 1 le_rfl zero_le_one le_rfl).2
  refine ((hg.sq.sub ((cand_mul h hg).const_mul 2)).add h1).congr fun x _ => ?_
  ring

theorem dist_expand (h : QDens f) (hg : Cand G g) : sqDist g f =
    (∫ x in (0:ℝ)..1, g x ^ 2) - 2 * (∫ x, g x ∂densLaw f) + ∫ x in (0:ℝ)..1, f x ^ 2 := by
  have h1 := (h.nice 0 1 le_rfl zero_le_one le_rfl).2
  have e : ∀ x, (g x - f x) ^ 2 = g x ^ 2 - 2 * (f x * g x) + f x ^ 2 := fun x => by ring
  rw [law_int h, sqDist]
  simp only [e]
  rw [intervalIntegral.integral_add (hg.sq.sub ((cand_mul h hg).const_mul 2)) h1,
    intervalIntegral.integral_sub hg.sq ((cand_mul h hg).const_mul 2),
    intervalIntegral.integral_const_mul]

theorem dist_two (h : QDens f) (hg : Cand G g) (hg' : Cand G g') :
    sqDist g g' ≤ 2 * sqDist g f + 2 * sqDist g' f := by
  have i1 := dist_int h hg
  have i2 := dist_int h hg'
  unfold sqDist
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine intervalIntegral.integral_mono_on zero_le_one (hg.sq_sub hg')
    ((i1.const_mul 2).add (i2.const_mul 2)) fun x _ => ?_
  nlinarith [sq_nonneg (g x + g' x - 2 * f x)]

open Classical in
/-- f where it is above t. -/
def over (f : ℝ → ℝ) (t x : ℝ) : ℝ := if t < f x then f x else 0

theorem over_int (h : QDens f) (t : ℝ) : IntervalIntegrable (over f t) volume 0 1 := by
  classical
  have h1 := (h.nice 0 1 le_rfl zero_le_one le_rfl).1
  have hm : Measurable (over f t) :=
    Measurable.ite (measurableSet_lt measurable_const h.meas) h.meas measurable_const
  refine h1.mono_fun hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  beta_reduce
  unfold over; split_ifs <;> simp

/-- The second moment of a difference. -/
theorem diff_var (h : QDens f) (hg : Cand G g) (hg' : Cand G g') (ht : 0 ≤ t)
    (hμ : ∫ x in (0:ℝ)..1, over f t x ≤ μ) :
    ∫ x, (g x - g' x) ^ 2 ∂densLaw f ≤ t * sqDist g g' + G ^ 2 * μ := by
  have i1 := hg.sq_sub hg'
  have i2 := over_int h t
  have hb : ∀ x, (g x - g' x) ^ 2 ≤ G ^ 2 := fun x => by
    refine sq_le_sq' ?_ ?_ <;> linarith [hg.nonneg x, hg.le x, hg'.nonneg x, hg'.le x]
  rw [law_int h]
  calc _ ≤ ∫ x in (0:ℝ)..1, (t * (g x - g' x) ^ 2 + G ^ 2 * over f t x) := by
        have hr := (i1.const_mul t).add (i2.const_mul (G ^ 2))
        have hp : ∀ x, 0 ≤ f x * (g x - g' x) ^ 2 ∧
            f x * (g x - g' x) ^ 2 ≤ t * (g x - g' x) ^ 2 + G ^ 2 * over f t x := fun x => by
          have h0 := h.nonneg x
          refine ⟨by positivity, ?_⟩
          unfold over
          split_ifs with c
          · nlinarith [hb x, sq_nonneg (g x - g' x), mul_nonneg ht (sq_nonneg (g x - g' x))]
          · nlinarith [sq_nonneg (g x - g' x), not_lt.mp c]
        refine intervalIntegral.integral_mono_on zero_le_one (hr.mono_fun
          (h.meas.mul ((hg.meas.sub hg'.meas).pow_const 2)).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)) hr fun x _ => (hp x).2
        beta_reduce
        rw [Real.norm_of_nonneg (hp x).1, Real.norm_of_nonneg ((hp x).1.trans (hp x).2)]
        exact (hp x).2
    _ = t * sqDist g g' + G ^ 2 * ∫ x in (0:ℝ)..1, over f t x := by
        rw [intervalIntegral.integral_add (i1.const_mul t) (i2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sqDist]
    _ ≤ _ := by gcongr

/-- **The chosen candidate.** -/
theorem choose_risk {ι : Type*} [Fintype ι] (h : QDens f) (hm : 0 < m) (hG : 0 < G) (ht : 0 < t)
    (hμ0 : 0 < μ) (hμ : ∫ x in (0:ℝ)..1, over f t x ≤ μ) {g : ι → ℝ → ℝ} (hg : ∀ j, Cand G (g j))
    (i : ι) {s : (Fin m → ℝ) → ι} (hs : ∀ W, score (g (s W)) 0 W ≤ score (g i) 0 W) :
    ∫ W, sqDist (g (s W)) f ∂(Measure.pi fun _ : Fin m => densLaw f) ≤
      3 * sqDist (g i) f + (8 * t * Fintype.card ι / m + G ^ 2 * μ / (2 * t)) := by
  have := h.law
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let Δ : ι → ℝ → ℝ := fun j x => g j x - g i x
  let V : ι → ℝ := fun j => t * sqDist (g j) (g i) + G ^ 2 * μ
  have hV : ∀ j, 0 < V j := fun j => by
    have := sqDist_nonneg (g j) (g i); positivity
  have hΔm : ∀ j, Measurable (Δ j) := fun j => (hg j).meas.sub (hg i).meas
  have hΔ : ∀ j x, |Δ j x| ≤ G := fun j x => abs_le.mpr
    ⟨by simp only [Δ]; linarith [(hg j).nonneg x, (hg i).le x],
      by simp only [Δ]; linarith [(hg j).le x, (hg i).nonneg x]⟩
  let ν : ι → (Fin m → ℝ) → ℝ := fun j W => emp W (Δ j) - ∫ x, Δ j x ∂densLaw f
  have hν : ∀ j, Integrable (fun W => ν j W ^ 2) (Measure.pi fun _ : Fin m => densLaw f) ∧
      ∫ W, ν j W ^ 2 ∂(Measure.pi fun _ : Fin m => densLaw f) ≤ V j / m := fun j => by
    have h4 : MemLp (fun W : Fin m → ℝ => emp W (Δ j)) 2 (Measure.pi fun _ => densLaw f) :=
      .of_bound (measurable_emp (φ := fun _ => Δ j) measurable_id
        ((hΔm j).comp measurable_snd)).aestronglyMeasurable G
        (ae_of_all _ (abs_emp_le hG.le (hΔ j)))
    refine ⟨(h4.sub (memLp_const _)).integrable_sq, ?_⟩
    have h5 := emp_var (ι := Fin m) (P := densLaw f) (hΔm j) (hΔ j)
    rw [Fintype.card_fin] at h5
    refine h5.trans ?_
    gcongr
    exact diff_var h (hg j) (hg i) ht.le hμ
  let Z : (Fin m → ℝ) → ℝ := fun W => ∑ j, ν j W ^ 2 / V j
  have hZi : Integrable Z (Measure.pi fun _ : Fin m => densLaw f) :=
    integrable_finsetSum _ fun j _ => (hν j).1.div_const _
  have hZ : ∫ W, Z W ∂(Measure.pi fun _ : Fin m => densLaw f) ≤ Fintype.card ι / m := by
    simp only [Z]
    rw [integral_finsetSum _ fun j _ => (hν j).1.div_const _]
    refine (Finset.sum_le_sum (g := fun _ => 1 / (m:ℝ)) fun j _ => ?_).trans_eq (by simp; ring)
    rw [integral_div, div_le_iff₀ (hV j)]
    exact (hν j).2.trans_eq (by ring)
  have key : ∀ W, sqDist (g (s W)) f ≤
      3 * sqDist (g i) f + G ^ 2 * μ / (2 * t) + 8 * t * Z W := fun W => by
    have h1 := hs W
    set j := s W
    have e1 := dist_expand h (hg j)
    have e2 := dist_expand h (hg i)
    have e3 : ν j W = (emp W (g j) - ∫ x, g j x ∂densLaw f) -
        (emp W (g i) - ∫ x, g i x ∂densLaw f) := by
      have e4 : emp W (Δ j) = emp W (g j) - emp W (g i) := by
        simp only [emp, Δ, Finset.sum_sub_distrib, sub_div]
      simp only [ν]
      rw [e4, integral_sub (hg j).integrable (hg i).integrable]; ring
    have h2 : ν j W ^ 2 / V j ≤ Z W :=
      Finset.single_le_sum (f := fun j => ν j W ^ 2 / V j)
        (fun j _ => div_nonneg (sq_nonneg _) (hV j).le) (Finset.mem_univ j)
    have h3 : 2 * ν j W ≤ 4 * t * (ν j W ^ 2 / V j) + V j / (4 * t) := by
      have hv := hV j
      have : 4 * t * (ν j W ^ 2 / V j) + V j / (4 * t) - 2 * ν j W =
          (4 * t * ν j W - V j) ^ 2 / (4 * t * V j) := by field_simp; ring
      have : 0 ≤ (4 * t * ν j W - V j) ^ 2 / (4 * t * V j) := by positivity
      linarith
    have h4 : V j / (4 * t) = sqDist (g j) (g i) / 4 + G ^ 2 * μ / (2 * t) / 2 := by
      simp only [V]; field_simp; ring
    have h5 := dist_two h (hg j) (hg i)
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * t)
    unfold score at h1
    linarith
  have h7 := integral_mono_of_nonneg (ae_of_all _ fun _ => sqDist_nonneg _ _)
    ((integrable_const (3 * sqDist (g i) f + G ^ 2 * μ / (2 * t))).add (hZi.const_mul (8 * t)))
    (ae_of_all _ key)
  have e := integral_add (integrable_const (μ := Measure.pi fun _ : Fin m => densLaw f)
    (3 * sqDist (g i) f + G ^ 2 * μ / (2 * t))) (hZi.const_mul (8 * t))
  simp only [Pi.add_apply] at e h7
  rw [e, integral_const_mul] at h7
  simp only [integral_const, probReal_univ, one_smul] at h7
  have h8 := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 8 * t)
  have h9 : 8 * t * (Fintype.card ι / m) = 8 * t * Fintype.card ι / m := by ring
  linarith

end OracleCount.SquareRisk.Pilot
