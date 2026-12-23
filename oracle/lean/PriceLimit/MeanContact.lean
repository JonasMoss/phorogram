module

public import PriceLimit.VisitMean
public import PriceLimit.CutBlocks
public import PriceLimit.OneList
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The function m_N

`mN N p x` is the mean cost of thinning the contacts in a block of length N, for the price 1, the
mesh 1/p and the start √N x. It is measurable, between 0 and 12 exp(-x²/2), and integrable. So its
integral `aN N p` is between 0 and 31. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {s d : ℝ} {N p : ℕ}

/-! ### Measurability -/

/-- Any function of the set of contacts is measurable. -/
theorem zer_measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ → ℝ}
    (h : ∀ x, Measurable fun ω => f ω x) (j p q : ℕ) (G : Finset ℕ → ℝ) :
    Measurable fun ω => G (zer (f ω) j p q) := by
  let _ : MeasurableSpace (Finset ℕ) := ⊤
  have h1 : Measurable fun ω => zer (f ω) j p q := by
    refine measurable_to_countable' fun T => ?_
    have h2 : (fun ω => zer (f ω) j p q) ⁻¹' {T} = {ω | ∀ x, x ∈ T ↔
        x = p ∨ x = q ∨ (p ≤ x ∧ x < q) ∧ j ∣ x ∧ f ω x * f ω (x+j) ≤ 0} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      rw [eq_comm, Finset.ext_iff]
      simp only [zer, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    rw [h2]
    refine measurableSet_setOfPred.2 (Measurable.forall fun x => measurable_const.iff
      (measurable_const.or (measurable_const.or (measurable_const.and (measurable_const.and
        (measurableSet_setOfPred.1 (measurableSet_le ((h x).mul (h (x+j))) measurable_const)))))))
  exact measurable_from_top.comp h1

theorem blk_measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ → ℝ}
    (h : ∀ x, Measurable fun ω => f ω x) (s d : ℝ) (j p q : ℕ) :
    Measurable fun ω => blk s d (f ω) j p q :=
  (zer_measurable h j p q fun Z => mrg s d Z p q).sub_const s

/-- The cost as a function of the path and the level, jointly. -/
theorem blk_path_measurable (s d d' c : ℝ) (j p q : ℕ) :
    Measurable (Function.uncurry fun (g : ℕ → ℝ) (x : ℝ) =>
      blk s d (fun k => c*x + path d' g k) j p q) :=
  blk_measurable (fun x => (measurable_snd.const_mul c).add
    ((path_measurable d' x).comp measurable_fst)) s d j p q

theorem mN_measurable (N p : ℕ) : Measurable (mN N p) :=
  (mean_measurable (blk_path_measurable 1 (1/p) (1/p) (√N) 1 0 (N*p))).const_mul _

/-! ### Bounds -/

theorem blk_nonneg (hs : 0 ≤ s) (hd : 0 < d) (e : ℕ → ℝ) (j : ℕ) {p q : ℕ} (h : p < q) :
    0 ≤ blk s d e j p q :=
  sub_nonneg.2 (le_mrg hs hd (left_mem_zer e j p q) (right_mem_zer e j p q) h)

theorem blk_le (hd : 0 < d) (e : ℕ → ℝ) (j : ℕ) {p q : ℕ} (h : p < q) :
    blk s d e j p q ≤ wid d p q^3/12 := by
  have := mrg_le_one (s := s) hd (left_mem_zer e j p q) (right_mem_zer e j p q) h
  unfold blk; linarith

theorem mN_nonneg (hN : 0 < N) (hp : 0 < p) (x : ℝ) : 0 ≤ mN N p x :=
  mul_nonneg (by positivity) (integral_nonneg fun _ =>
    blk_nonneg zero_le_one (by positivity) _ _ (by positivity))

theorem near_zero_of_contact {e : ℕ → ℝ} {x : ℕ} (h : e x * e (x+1) ≤ 0) : Near 0 e x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact absurd (mul_pos h1 h2) (not_lt.2 h)
  · rintro ⟨h1, h2⟩
    rw [neg_zero] at h1 h2
    exact absurd (mul_pos_of_neg_of_neg h1 h2) (not_lt.2 h)

/-- (2.2) for one block, with the price 1. -/
theorem blk_visited (hN : 0 < N) (hp : 0 < p) (e : ℕ → ℝ)
    [DecidablePred fun i => ∃ x ∈ Finset.Ico (i*p) ((i+1)*p), Near 0 e x] :
    blk 1 (1/p) e 1 0 (N*p) ≤ 3*((Finset.range N).filter fun i =>
      ∃ x ∈ Finset.Ico (i*p) ((i+1)*p), Near 0 e x).card := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  set Y := (Finset.Ico 0 (N*p)).filter fun x => 1 ∣ x ∧ e x * e (x+1) ≤ 0 with hY
  have h1 := mrg_visited (d := 1/(p:ℝ)) (b := p) (k := N) (by positivity) hp hN Y (by
    rw [Finset.range_eq_Ico]; exact Finset.filter_subset _ _)
  rw [mul_one_div_cancel hp0, one_pow] at h1
  have h2 : ((Finset.range N).filter fun i => (Y ∩ Finset.Ico (i*p) ((i+1)*p)).Nonempty).card ≤
      ((Finset.range N).filter fun i =>
        ∃ x ∈ Finset.Ico (i*p) ((i+1)*p), Near 0 e x).card := by
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨h0, x, hx⟩ := Finset.mem_filter.1 hi
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hx
    rw [Finset.mem_filter]
    exact ⟨h0, x, h4, near_zero_of_contact (Finset.mem_filter.1 h3).2.2⟩
  have h3 : blk 1 (1/p) e 1 0 (N*p) =
      mrg 1 (1/p) (insert 0 (insert (N*p) Y)) 0 (N*p) - 1 := rfl
  have h4 := (Nat.cast_le (α := ℝ)).2 h2
  rw [h3]
  linarith

/-- Lemma D(b). -/
theorem mN_le (hN : 0 < N) (hp : 0 < p) (x : ℝ) : mN N p x ≤ 12*Real.exp (-x^2/2) := by
  classical
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hN0 : 0 < √(N:ℝ) := by positivity
  have hd : (0:ℝ) < 1/p := by positivity
  obtain ⟨h1, h2⟩ := card_filter_mean (Finset.range N) (fun i => {g | ∃ y ∈
    Finset.Ico (i*p) ((i+1)*p), Near 0 (fun k => √N*x + path (1/p) g k) y})
    fun i _ => visit_measurable (1/p) 0 (√N*x) _
  have h3 := integral_mono_of_nonneg (μ := gaussLaw) (ae_of_all _ fun g =>
    blk_nonneg zero_le_one hd (fun k => √N*x + path (1/p) g k) 1 (p := 0) (q := N*p)
      (by positivity)) (h1.const_mul 3) (ae_of_all _ fun g =>
        (blk_visited hN hp _).trans_eq (by simp only [mem_ofPred_eq]))
  rw [integral_const_mul, h2] at h3
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => visit_zero hd hp i (√N*x)
  rw [mul_one_div_cancel hp0, Real.sqrt_one, div_one, ← Finset.mul_sum] at h4
  have h5 := visit_sum (R := N) (√N*x)
  have h6 : (√N*x)^2/(2*N) = x^2/2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; field_simp
  rw [h6] at h5
  rw [mN, inv_mul_le_iff₀ hN0, neg_div]
  linarith

theorem gauss_exp_integrable : Integrable fun x : ℝ => Real.exp (-x^2/2) := by
  refine (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).congr (ae_of_all _ fun x => ?_)
  simp only; congr 1; ring

theorem mN_integrable (hN : 0 < N) (hp : 0 < p) : Integrable (mN N p) := by
  refine (gauss_exp_integrable.const_mul 12).mono' (mN_measurable N p).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mN_nonneg hN hp x)]
  exact mN_le hN hp x

theorem gauss_exp_integral : ∫ x : ℝ, Real.exp (-x^2/2) = √(2*Real.pi) := by
  have h := integral_gaussian (1/2)
  rw [show Real.pi/(1/2) = 2*Real.pi by ring] at h
  rw [← h]
  congr 1; funext x; congr 1; ring

theorem aN_zero (h : N = 0 ∨ p = 0) : aN N p = 0 := by
  rcases h with rfl | rfl
  · simp [aN, mN]
  · have h0 (e : ℕ → ℝ) : blk 1 0 e 1 0 0 = -1 := by
      obtain ⟨K, -, -, -, h⟩ := exists_mrg 1 0 (left_mem_zer e 1 0 0) (right_mem_zer e 1 0 0)
      rw [blk, h]; simp [cub, tot]
    have h1 : mN N 0 = fun _ => mN N 0 0 := by
      funext x
      simp only [mN, Nat.cast_zero, div_zero, mul_zero, h0]
    rw [aN, h1, integral_const, measureReal_def, Real.volume_univ]
    simp

/-- **The constants are bounded.** -/
theorem aN_bounds (N p : ℕ) : 0 ≤ aN N p ∧ aN N p ≤ 31 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [aN_zero (.inl hN)]; norm_num
  rcases Nat.eq_zero_or_pos p with hp | hp
  · rw [aN_zero (.inr hp)]; norm_num
  refine ⟨integral_nonneg (mN_nonneg hN hp), ?_⟩
  refine (integral_mono (mN_integrable hN hp) (gauss_exp_integrable.const_mul 12)
    (mN_le hN hp)).trans ?_
  rw [integral_const_mul, gauss_exp_integral]
  have h1 : √(2*Real.pi) ≤ 31/12 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  linarith

end OracleCount.PriceLimit
