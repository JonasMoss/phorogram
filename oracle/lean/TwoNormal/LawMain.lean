module

public import TwoNormal.LawChar
public import TwoNormal.LawOuter
public import TwoNormal.BumpMain
import Mathlib.Tactic

/-!
# Independence and the central limit theorem

`lawLimit` is the statement `TwoNormal.LawLimit`. The number `guess` is a statistic of the data
outside of the flat intervals plus one term for each of these. The first one is nearly normal
(`rest_normal`), and given the data outside the others are independent and nearly centred.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open CantorBins.Stair (Stage)
open TameBins.FlatPiece (num smp Outside Restricts)
open OracleCount (iidLaw draw)
namespace Law

variable {n K : ℕ} {μ : Measure ℝ} {κ : Fin K → Measure ℝ} {a b p : Fin K → ℝ}
  {T : Fin K → ∀ m : ℕ, (Fin m → ℝ) → ℝ} {s B C A e ε ε₁ ϖ : ℝ}

/-- The error of the characteristic function that tends to 0 with `e`. -/
def errC (K : ℕ) (B τ e : ℝ) : ℝ := τ * (K * Row.rad B e) + K * (tiny τ e + 2 * e)

/-- The error of the second moment. -/
def errS (K : ℕ) (s B M e : ℝ) : ℝ := K * (Row.rad B e * (M + 1)) +
  K * (K * (Row.rad B e * (B + 1) / 2) + (e + (B + s) * e)) + (K * Row.rad B e) ^ 2

/-- **The sum is nearly normal.** -/
theorem Row.stage (H : Row n μ κ a b p T s B C A e) {U : (Fin n → ℝ) → ℝ} (hU : Measurable U)
    (hU2 : MemLp U 2 (iidLaw μ n)) (ho : ∀ k, Outside (Ico (a k) (b k)) fun X => (U X : ℂ))
    (h0 : ∫ X, U X ∂iidLaw μ n = 0) {v w : ℝ≥0}
    (hS : Stage ε₁ ((iidLaw μ n).map U) (gaussianReal 0 v)) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε)
    (hϖ0 : 0 ≤ ϖ) (hϖ : ∀ k, p k ≤ ϖ) (h1 : ∑ k, p k ≤ 1) (hw : (w : ℝ) = v + ∑ k, p k * s)
    (q1 : ε₁ + errC K B (1 / ε) e + lump s C (1 / ε) ϖ ≤ ε) (q2 : ε₁ + errS K s B (v + ε₁) e ≤ ε) :
    Stage ε ((iidLaw μ n).map fun X => U X + ∑ k, st T a b k X -
      ∑ k, ∫ Y, st T a b k Y ∂iidLaw μ n) (gaussianReal 0 w) := by
  have := H.prob
  have hs := H.s_pos
  have hε0 : 0 < ε := hε₁.trans_le hε
  set P := iidLaw μ n
  set c := ∑ k, ∫ Y, st T a b k Y ∂P
  have ms : Measurable fun X : Fin n → ℝ => U X + ∑ k, st T a b k X :=
    hU.add (Finset.measurable_sum _ fun k _ => H.st_meas k)
  have mV : Measurable fun X : Fin n → ℝ => U X + ∑ k, st T a b k X - c := ms.sub_const c
  constructor
  · intro t ht
    have h2 := hS.char t (ht.trans (one_div_le_one_div_of_le hε₁ hε))
    have h3 := H.char_sum hU ho hϖ0 hϖ h1 ht
    have eU : charFun (P.map U) t = ∫ X, Complex.exp ((t * U X : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hU.aemeasurable (by fun_prop)]
      simp
    have eV : charFun (P.map fun X => U X + ∑ k, st T a b k X - c) t =
        Complex.exp ((-(t * c) : ℝ) * Complex.I) *
          ∫ X, Complex.exp ((t * (U X + ∑ k, st T a b k X) : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map mV.aemeasurable (by fun_prop), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have eN : charFun (gaussianReal 0 w) t =
        charFun (gaussianReal 0 v) t * ∏ k, fac s t (p k) := by
      simp only [fac]
      rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.ofReal_prod, ← Real.exp_sum,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have e1 : ∑ k, -(p k * s * t ^ 2 / 2) = -((∑ k, p k * s) * t ^ 2 / 2) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      have e2 : ((w : ℝ≥0) : ℂ) = ((v + ∑ k, p k * s : ℝ) : ℂ) := by rw [← hw]
      rw [e1, e2]; push_cast; ring
    rw [eV, eN]
    set I := ∫ X, Complex.exp ((t * (U X + ∑ k, st T a b k X) : ℝ) * Complex.I) ∂P
    set Q := ∏ k, fac s t (p k)
    have hI : ‖I‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun X => ?_)).trans (by simp)
      rw [Complex.norm_exp_ofReal_mul_I]
    have hQ : ‖Q‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ =>
        fac_norm hs.le (H.p_pos k).le
    have hc : |c| ≤ K * rad B e := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        H.mean_st k).trans (by simp))
    have k1 : ‖Complex.exp ((-(t * c) : ℝ) * Complex.I) * I - I‖ ≤ 1 / ε * (K * rad B e) := by
      rw [← sub_one_mul, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) hI).trans ?_
      rw [mul_comm _ Complex.I]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_neg, abs_mul]
      gcongr
    have k2 : ‖(∫ X, Complex.exp ((t * U X : ℝ) * Complex.I) ∂P) * Q -
        charFun (gaussianReal 0 v) t * Q‖ ≤ ε₁ := by
      rw [← eU, ← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hQ).trans h2
    refine ((norm_sub_le_norm_sub_add_norm_sub _ I _).trans (add_le_add k1
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 k2)))).trans ?_
    unfold errC at q1
    linarith
  · have h2 := hS.second
    rw [integral_map hU.aemeasurable (by fun_prop), (gauss_sq v).2] at h2
    have h3 := H.sum_sq hU hU2 ho h0 (M := v + ε₁) (by linarith [(abs_le.1 h2).2])
    rw [integral_map mV.aemeasurable (by fun_prop), (gauss_sq w).2, hw]
    unfold errS at q2
    have h4 := abs_le.1 h2
    have h5 := abs_le.1 h3
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

theorem small_after {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ≤ ε :=
  ((hf.tendsto' 0 0 h0).eventually_le_const hε).filter_mono nhdsWithin_le_nhds

theorem errC_cont (K : ℕ) (B τ : ℝ) : Continuous (errC K B τ) ∧ errC K B τ 0 = 0 := by
  constructor
  · unfold errC Row.rad tiny; fun_prop
  · simp [errC, Row.rad, tiny]

theorem errS_cont (K : ℕ) (s B M : ℝ) : Continuous (errS K s B M) ∧ errS K s B M 0 = 0 := by
  constructor
  · unfold errS Row.rad; fun_prop
  · simp [errS, Row.rad]

theorem lump_cont (s C τ : ℝ) : Continuous (lump s C τ) ∧ lump s C τ 0 = 0 := by
  constructor
  · unfold lump; fun_prop
  · simp [lump]

/-- The flat intervals with bumps form a row. -/
theorem row_bumped {h : ℝ → ℝ} {J : Fin K → Set ℝ} {N : ℕ → ℕ} {e₁ : ℝ} (hN : StrictMono N)
    (hP : PinLaw N s e₁ C) (hs : 0 < s) (hh : Level h) (hJ : Flats h J) (he : 0 < e) :
    ∀ᶠ j in atTop, Twin h J (bumped h J (N j)) ∧
      Row (N j) (law (bumped h J (N j))) (fun k => flatLaw (N j) ((law h).real (J k)))
        (fun k => sInf (J k)) (fun k => sSup (J k)) (fun k => (law h).real (J k))
        (fun k => pinT (N j) ((law h).real (J k)) e₁) s (|C| + 1 + 2 * e₁ ^ 2)
        (8 * (4 * |C| + e₁ ^ 4)) (1 / √e) e := by
  obtain ⟨-, -, C', hB⟩ := bumped_all h K J hh hJ
  have hB' := hN.tendsto_atTop.eventually hB
  have hd := hh.shape.density
  have hse : 0 < √e := Real.sqrt_pos.2 he
  have near : ∀ᶠ j in atTop, ∀ k, Nearly (N j) (flatLaw (N j) ((law h).real (J k)))
      (pinT (N j) ((law h).real (J k)) e₁) ((law h).real (J k)) s (|C| + 1 + 2 * e₁ ^ 2)
      (8 * (4 * |C| + e₁ ^ 4)) (1 / √e) e := eventually_all.2 fun k =>
    pin_nearly hN hP hs (flat_facts hh hJ k).1 (flat_facts hh hJ k).2.1
      (hB'.mono fun j hj => (hj.2.2.2 k).1) (by positivity) he
  filter_upwards [hB', near, hN.tendsto_atTop.eventually_gt_atTop 0] with j ⟨_, hT, _, hR⟩ near hn
  have hg := hT.density
  refine ⟨hT, ⟨hg.prob, fun k => (hR k).1, fun k => (flat_facts hh hJ k).2.2.1, fun i j hij => ?_,
    fun k => (hR k).2, near, fun k => ?_, fun k => (flat_facts hh hJ k).1,
    fun k => (flat_facts hh hJ k).2.1, hs, by positivity, by positivity, he⟩⟩
  · have h1 : Disjoint (J i) (J j) := flats_disjoint hJ hij
    change Disjoint (Ico _ _) (Ico _ _)
    rw [(flat_facts hh hJ i).2.2.2, (flat_facts hh hJ j).2.2.2] at h1
    rw [Ioo_disjoint_Ioo] at h1
    rwa [Ico_disjoint_Ico]
  · have h1 := num_far hg (sInf (J k)) (sSup (J k)) hn (A := 1 / √e) (by positivity)
    rw [real_ico (flat_facts hh hJ k).2.2.2, hT.mass k] at h1
    have h2 : 1 / (1 / √e) ^ 2 = e := by rw [div_pow, Real.sq_sqrt he.le]; simp
    rw [h2] at h1
    have : IsProbabilityMeasure (iidLaw (law (bumped h J (N j))) (N j)) := hg.prob_samples (N j)
    exact (measureReal_mono fun X hX => (not_le.1 hX).le).trans h1

end Law
open Law Law.Row

/-- **Independence and the central limit theorem.** -/
theorem lawLimit : LawLimit := by
  intro N s e₁ C hN hs hP ε hε
  set B : ℝ := |C| + 1 + 2 * e₁ ^ 2
  set C₀ : ℝ := 8 * (4 * |C| + e₁ ^ 4)
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨ϖ, hϖ, hϖ0⟩ := ((small_after (lump_cont s C₀ (1 / ε)).1 (lump_cont s C₀ (1 / ε)).2
    h3).and self_mem_nhdsWithin).exists
  have hϖ0 : 0 < ϖ := hϖ0
  refine ⟨ϖ, hϖ0, fun h K J hh hJ hp => ?_⟩
  set v : ℝ≥0 := limitVar * (slopeMass h).toNNReal with hv
  obtain ⟨δ, hδ, hR⟩ := rest_normal hh hJ h3
  obtain ⟨e, ⟨he1, he2⟩, he⟩ := (((small_after (errC_cont K B (1 / ε)).1
    (errC_cont K B (1 / ε)).2 h3).and (small_after (errS_cont K s B (v + ε / 3)).1
      (errS_cont K s B (v + ε / 3)).2 h3)).and self_mem_nhdsWithin).exists
  have he : 0 < e := he
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [row_bumped hN hP hs hh hJ he, hN.tendsto_atTop.eventually hR,
    hN.tendsto_atTop.eventually_gt_atTop 0] with j ⟨hT, H⟩ hR hn R hO
  have hS := hR R hO
  have := hh.shape.density.prob_samples (N j)
  have hPg := hT.density.prob_samples (N j)
  set n := N j
  set q : Fin K → ℝ := fun k => (law h).real (J k)
  set P := samples (bumped h J n) n
  obtain ⟨F, f1, f2, f3, f4⟩ := outer_twin hh hJ hT hO
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have mR : AEMeasurable (fun X => R (draw n X)) (samples h n) :=
    hO.2.1.aestronglyMeasurable.aemeasurable
  have hP' : IsProbabilityMeasure (iidLaw (law (bumped h J n)) n) := hPg
  -- the first term
  set c := ∫ Y, R (draw n Y) ∂samples h n
  have hF2 : MemLp F 2 P := by
    have h1 := (memLp_map_measure_iff aestronglyMeasurable_id mR (p := 2)).2 hO.2.1
    rw [← f4] at h1
    exact (memLp_map_measure_iff aestronglyMeasurable_id f1.aemeasurable).1 h1
  have hFc : ∫ X, F X ∂P = c := by
    have h1 : ∫ x, x ∂P.map F = ∫ X, F X ∂P := integral_map f1.aemeasurable (by fun_prop)
    have h2 : ∫ x, x ∂(samples h n).map (fun X => R (draw n X)) = c :=
      integral_map mR (by fun_prop)
    rw [← h1, f4, h2]
  let U (X : Fin n → ℝ) : ℝ := (F X - c) / √n
  have hU : Measurable U := (f1.sub_const c).div_const _
  have hU2 : MemLp U 2 P := by
    have := (hF2.sub (memLp_const c)).mul_const (√(n : ℝ))⁻¹
    exact this
  have hU0 : ∫ X, U X ∂P = 0 := by
    simp only [U]
    rw [integral_div, integral_sub (hF2.integrable one_le_two) (integrable_const _), hFc]
    simp
  have hUo (k) : Outside (Ico (sInf (J k)) (sSup (J k))) fun X => (U X : ℂ) := fun X Y h1 h2 => by
    have : F X = F Y := Complex.ofReal_injective (f2 k X Y h1 h2)
    simp only [U, this]
  have hUS : Stage (ε / 3) (P.map U) (gaussianReal 0 v) := by
    have hm : Measurable fun x : ℝ => (x - c) / √n := by fun_prop
    have h1 : P.map U = (P.map F).map fun x => (x - c) / √n := (Measure.map_map hm f1).symm
    rw [h1, f4, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable mR]
    exact hS
  -- the variance
  have hsum : slopeMass h + ∑ k, q k = 1 := masses hh.shape hJ
  have hq0 : 0 ≤ slopeMass h := measureReal_nonneg
  have hqs : 0 ≤ ∑ k, q k := Finset.sum_nonneg fun k _ => measureReal_nonneg
  have hw : (mixedWith s (slopeMass h) : ℝ) = v + ∑ k, q k * s := by
    rw [mixedWith, NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg (by linarith) hs.le),
      ← Finset.sum_mul, show ∑ k, q k = 1 - slopeMass h by linarith]
  have key := H.stage hU hU2 hUo hU0 hUS h3 (by linarith) hϖ0.le hp (by linarith) hw
    ((add_le_add (add_le_add le_rfl he1) hϖ).trans (by linarith))
    ((add_le_add le_rfl he2).trans (by linarith))
  -- the two sums
  let W (X : Fin n → ℝ) : ℝ := U X + ∑ k, st (fun k => pinT n (q k) e₁)
    (fun k => sInf (J k)) (fun k => sSup (J k)) k X
  have hW2 : MemLp W 2 P := hU2.add (memLp_finsetSum _ fun k _ => H.st_memLp k)
  set d := c + ∑ k, e₁ * √(n * q k)
  have eG : guess h J n R =ᵐ[P] fun X => √n * W X + d := by
    filter_upwards [f3] with X hX
    have h1 (k : Fin K) : √(n : ℝ) * st (fun k => pinT n (q k) e₁) (fun k => sInf (J k))
        (fun k => sSup (J k)) k X = pinNo n (q k) (part (J k) X) - e₁ * √(n * q k) := by
      simp only [st, pinT, part]; field_simp
    simp only [guess, W, d, U]
    rw [← hX, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun k _ => h1 k,
      Finset.sum_sub_distrib]
    field_simp; ring
  have hG2 : MemLp (fun X => √n * W X + d) 2 P := (hW2.const_mul _).add (memLp_const d)
  refine ⟨hG2.ae_eq eG.symm, ?_⟩
  have m0 : ∫ X, ∑ k, st (fun k => pinT n (q k) e₁) (fun k => sInf (J k)) (fun k => sSup (J k)) k X
      ∂P = ∑ k, ∫ Y, st (fun k => pinT n (q k) e₁) (fun k => sInf (J k))
        (fun k => sSup (J k)) k Y ∂P :=
    integral_finsetSum _ fun k _ => (H.st_memLp k).integrable one_le_two
  have m1 : ∫ X, guess h J n R X ∂P = √n * ∑ k, ∫ Y, st (fun k => pinT n (q k) e₁)
      (fun k => sInf (J k)) (fun k => sSup (J k)) k Y ∂P + d := by
    rw [integral_congr_ae eG, integral_add ((hW2.integrable one_le_two).const_mul _)
      (integrable_const _), integral_const_mul]
    simp only [W]
    rw [integral_add (hU2.integrable one_le_two)
      (integrable_finsetSum _ fun k _ => (H.st_memLp k).integrable one_le_two), hU0, zero_add, m0]
    simp
  have m2 : spread (bumped h J n) n (guess h J n R) = P.map fun X => W X -
      ∑ k, ∫ Y, st (fun k => pinT n (q k) e₁) (fun k => sInf (J k))
        (fun k => sSup (J k)) k Y ∂P := by
    refine Measure.map_congr ?_
    filter_upwards [eG] with X hX
    rw [hX, m1]; field_simp; ring
  rw [m2]
  exact key

end TwoNormal
