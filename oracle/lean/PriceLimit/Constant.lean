module

public import PriceLimit.Contacts
public import PriceLimit.Escape
import Mathlib.Tactic

/-! # Lemma E: constant levels in place of curves

`miss_prob` bounds the probability that the path does not reach both sides after the first near
cell of one interval. `bad_prob` is the sum over the intervals and the large steps, and `near_prob`
is the decay in the height. `lemE` puts them together. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {b d z B : ℝ} {j w m : ℕ}

theorem level_meas (z d : ℝ) (x : ℕ) : Measurable fun g : ℕ → ℝ => z + path d g x :=
  measurable_const.add (path_measurable d x)

/-- One interval of w cells. -/
theorem miss_prob (hB : 0 ≤ B)
    (h : ∀ a, gaussLaw.real (Stuck d (3*b) j w a) ≤ B) (i : ℕ) :
    gaussLaw.real {g | ∃ x, Miss b (fun x => z + path d g x) j w m i x ∧
      |z + path d g (x+1)| ≤ 2*b} ≤ B := by
  let S (x : ℕ) : Set (ℕ → ℝ) := {g | Miss b (fun x => z + path d g x) j w m i x ∧
    |z + path d g (x+1)| ≤ 2*b}
  let A (x : ℕ) : Set (ℕ → ℝ) := {g | First b (fun x => z + path d g x) (i*w) x}
  have hA (x : ℕ) : MeasurableSet (A x) :=
    measurableSet_setOfPred.2 (first_meas (level_meas z d) b _ x)
  have hS (x : ℕ) : MeasurableSet (S x) := measurableSet_setOfPred.2
    ((measurable_const.and ((first_meas (level_meas z d) b _ x).and
      (both_meas (level_meas z d) b j _ w).not)).and (measurableSet_setOfPred.1
        (measurableSet_le (continuous_abs.measurable.comp (level_meas z d (x+1)))
          measurable_const)))
  have h1 : {g | ∃ x, Miss b (fun x => z + path d g x) j w m i x ∧
      |z + path d g (x+1)| ≤ 2*b} ⊆ ⋃ x ∈ Finset.Ico (i*w) ((i+1)*w), S x := by
    rintro g ⟨x, hx⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hx.1.1.1, hx.1.1.2.1⟩)) hx
  have h2 (x : ℕ) : gaussLaw.real (S x) ≤ gaussLaw.real (A x) * B := by
    refine (glue_le (x+1) (A := A x) (D := Stuck d (3*b) j w (x+1)) (hS x) ?_).trans
      (mul_le_mul_of_nonneg_left (h _) measureReal_nonneg)
    rintro g g' ⟨⟨-, ⟨h3, h4⟩, h5⟩, h6⟩
    have hc : ∀ y ≤ x+1, z + path d (glue (x+1) (g, g')) y = z + path d g y := fun y hy => by
      rw [path_glue_left hy]
    refine ⟨⟨(Near.congr hc (Nat.lt_succ_self x)).1 h3, fun y h7 h8 h9 =>
      h4 y h7 h8 ((Near.congr hc (by omega)).2 h9)⟩, ?_⟩
    rw [hc _ le_rfl, abs_le] at h6
    by_contra h7
    simp only [Stuck, Stay, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at h7
    obtain ⟨⟨l, ⟨l1, l2⟩, l3⟩, l', ⟨l4, l5⟩, l6⟩ := h7
    rw [path_neg] at l6
    refine h5 ⟨⟨x+1+l, ⟨by omega, by omega, l2⟩, ?_⟩, x+1+l', ⟨by omega, by omega, l5⟩, ?_⟩
    · simp only; rw [path_glue]; linarith
    · simp only; rw [path_glue]; linarith
  have h3 : ∑ x ∈ Finset.Ico (i*w) ((i+1)*w), gaussLaw.real (A x) ≤ 1 := by
    rw [← measureReal_biUnion_finset ?_ fun x _ => hA x]
    · exact measureReal_le_one
    · intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro g h4 h5
      rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
      rcases lt_or_gt_of_ne hxy with h6 | h6
      · exact h5.2 x hx.1 h6 h4.1
      · exact h4.2 y hy.1 h6 h5.1
  calc _ ≤ gaussLaw.real (⋃ x ∈ Finset.Ico (i*w) ((i+1)*w), S x) :=
      measureReal_mono h1 (measure_ne_top _ _)
    _ ≤ ∑ x ∈ Finset.Ico (i*w) ((i+1)*w), gaussLaw.real (S x) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ Finset.Ico (i*w) ((i+1)*w), gaussLaw.real (A x) * B :=
      Finset.sum_le_sum fun x _ => h2 x
    _ ≤ 1*B := by rw [← Finset.sum_mul]; gcongr
    _ = B := one_mul B

/-- One large step. -/
theorem large_prob (hd : 0 < d) (hb : 0 < b) (y : ℕ) :
    gaussLaw.real {g | b < |path d g (y+1) - path d g y|} ≤ 16*d^2/b^4 := by
  have h1 : gaussLaw.real {g | b < |path d g (y+1) - path d g y|} ≤
      gaussLaw.real univ * gaussLaw.real {g | ∃ k ≤ 1, b < |path d g k|} := by
    refine glue_le y ?_ fun g g' h => ⟨trivial, 1, le_rfl, ?_⟩
    · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((path_measurable d (y+1)).sub (path_measurable d y)))
    · simpa only [mem_ofPred_eq, path_glue, path_glue_left le_rfl, add_sub_cancel_left] using h
  rw [probReal_univ, one_mul] at h1
  refine (h1.trans (path_max hd one_pos hb.le)).trans ?_
  have h2 : 0 < b^2/(2*d) := by positivity
  have h3 := Real.quadratic_le_exp_of_nonneg h2.le
  have h4 : Real.exp (-b^2/(2*((1:ℕ)*d))) ≤ ((b^2/(2*d))^2/2)⁻¹ := by
    rw [Nat.cast_one, one_mul, neg_div, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith)
  calc _ ≤ 2*((b^2/(2*d))^2/2)⁻¹ := by gcongr
    _ = _ := by field_simp; ring

/-- The bad event, for K intervals. -/
theorem bad_prob (hd : 0 < d) (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ a, gaussLaw.real (Stuck d (3*b) j w a) ≤ B) {K : ℕ} (hm : m = K*w) :
    gaussLaw.real {g | Bad b (fun x => z + path d g x) j w m} ≤ K*B + m*(16*d^2/b^4) := by
  let S (i : ℕ) : Set (ℕ → ℝ) := {g | ∃ x, Miss b (fun x => z + path d g x) j w m i x ∧
    |z + path d g (x+1)| ≤ 2*b}
  let T (y : ℕ) : Set (ℕ → ℝ) := {g | b < |path d g (y+1) - path d g y|}
  have h1 : {g | Bad b (fun x => z + path d g x) j w m} ⊆
      (⋃ i ∈ Finset.range K, S i) ∪ ⋃ y ∈ Finset.range m, T y := by
    rintro g ⟨-, h2⟩
    by_cases h3 : ∃ y, y < m ∧ g ∈ T y
    · obtain ⟨y, h3, h4⟩ := h3
      exact .inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 h3)) h4)
    push Not at h3
    left
    rcases h2 with ⟨i, x, h4⟩ | ⟨y, h4, h5⟩
    · have hx : x < m := by have := h4.1.2.2; omega
      have hi : i < K := by
        by_contra h6
        have := Nat.mul_le_mul_right w (not_lt.1 h6)
        have := h4.1.1
        omega
      refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨x, h4, ?_⟩
      have h6 := h3 x hx
      simp only [T, mem_ofPred_eq, not_lt] at h6
      obtain ⟨h7, h8⟩ := h4.2.1.1
      rw [abs_le] at h6 ⊢
      constructor
      · by_contra h9
        exact h8 ⟨by linarith, by linarith⟩
      · by_contra h9
        exact h7 ⟨by linarith, by linarith⟩
    · refine absurd ?_ (h3 y h4)
      simpa only [T, mem_ofPred_eq, add_sub_add_left_eq_sub] using h5
  calc _ ≤ _ := (measureReal_mono h1).trans (measureReal_union_le _ _)
    _ ≤ ∑ _i ∈ Finset.range K, B + ∑ _y ∈ Finset.range m, 16*d^2/b^4 :=
      add_le_add ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun i _ => miss_prob hB h i))
        ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun y _ => large_prob hd hb y))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The path comes near zero from the height z. -/
theorem near_prob (hd : 0 < d) (hm : 0 < m) (hb : b < √(m*d)) :
    gaussLaw.real {g | ∃ x, x < m ∧ Near b (fun x => z + path d g x) x} ≤
      225*Real.exp (-(2*(|z|/√(m*d)))) := by
  set T := √(m*d) with hT
  have hT0 : 0 < T := by positivity
  have hT2 : T^2 = m*d := Real.sq_sqrt (by positivity)
  set t := |z|/T with ht
  have ht0 : 0 ≤ t := by positivity
  have hz : |z| = t*T := by rw [ht]; field_simp
  have e4 : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc _ ≤ (2.7182818286:ℝ)^4 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 55 := by norm_num
  rcases lt_or_ge t 1 with h1 | h1
  · refine measureReal_le_one.trans ?_
    have h2 : Real.exp (-4) ≤ Real.exp (-(2*t)) := Real.exp_le_exp.2 (by linarith)
    have h3 : 1 = Real.exp 4 * Real.exp (-4) := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-4)
    nlinarith
  have h2 : {g | ∃ x, x < m ∧ Near b (fun x => z + path d g x) x} ⊆
      {g | ∃ k ≤ m, (t-1)*T < |path d g k|} := by
    rintro g ⟨x, hx, h3, h4⟩
    have hs : (t-1)*T = |z| - T := by rw [hz]; ring
    by_contra h5
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at h5
    have a1 := abs_le.1 (h5 x hx.le)
    have a2 := abs_le.1 (h5 (x+1) hx)
    rw [hs] at a1 a2
    rcases abs_cases z with ⟨h6, -⟩ | ⟨h6, -⟩
    · exact h3 ⟨by linarith, by linarith⟩
    · exact h4 ⟨by linarith, by linarith⟩
  refine (measureReal_mono h2).trans ((path_max hd hm (by nlinarith)).trans ?_)
  have h3 : -((t-1)*T)^2/(2*(m*d)) ≤ 4 + -(2*t) := by
    rw [mul_pow, hT2]
    have : -((t-1)^2*(m*d))/(2*(m*d)) = -(t-1)^2/2 := by field_simp
    rw [this]; nlinarith [sq_nonneg (t-3)]
  have h4 := Real.exp_le_exp.2 h3
  rw [Real.exp_add] at h4
  have h5 := Real.exp_pos (-(2*t))
  nlinarith

/-- **Lemma E.** -/
theorem lemE : LemE := by
  intro N R η ps hN hR hη hη1 hps
  obtain ⟨H, hH⟩ := exists_nat_ge (1/η)
  have hH0 : 0 < H := by
    have : (0:ℝ) < H := lt_of_lt_of_le (by positivity) hH
    exact_mod_cast this
  have hHη : 1 ≤ H*η := by rwa [div_le_iff₀ hη] at hH
  set K := 4*H*R*N with hK
  have hK0 : 0 < K := by positivity
  have hK1 : (0:ℝ) < K := by positivity
  obtain ⟨k, hk⟩ : ∃ k, low^k < ps/(8*K) :=
    exists_pow_lt_of_lt_one (by positivity) low_lt_one
  obtain ⟨q, hq⟩ := exists_nat_ge (2 + 256*K*k/ps)
  have hq2 : 2 ≤ q := by
    have h1 : (0:ℝ) ≤ 256*K*k/ps := by positivity
    exact_mod_cast (by linarith : (2:ℝ) ≤ q)
  have hq0 : (0:ℝ) < q := by positivity
  have hqk : 0 < q^k := by positivity
  set B := 2*(low^k + k*(32/(q:ℝ))) with hB
  have hB0 : 0 ≤ B := by have := low_nonneg; positivity
  have hKB : K*B ≤ ps/2 := by
    have h1 : K*low^k ≤ ps/8 := by
      rw [lt_div_iff₀ (by positivity)] at hk; linarith
    have h2 : K*(k*(32/(q:ℝ))) ≤ ps/8 := by
      have h3 : 256*K*k/ps ≤ q := by linarith
      rw [div_le_iff₀ hps] at h3
      have : K*(k*(32/(q:ℝ))) = 32*K*k/q := by ring
      rw [this, div_le_iff₀ hq0]; linarith
    rw [hB]; linarith
  have hc : 1 ≤ K*q^k := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hc1 : (1:ℝ) ≤ K*q^k := by exact_mod_cast hc
  refine ⟨1/(288*(K*q^k)), by positivity, ?_, fun δ hδ hδ0 => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [le_div_iff₀ (by positivity)] at hδ0
  have hδ1 : δ ≤ 1/288 := by nlinarith
  obtain ⟨L, hL⟩ := exists_nat_ge (2/(δ^4*ps))
  have hL0 : 0 < L := by
    have : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast this
  refine ⟨8*H*q^k*L, by positivity, ?_⟩
  rintro p j σ d hp ⟨c, rfl⟩ hj hσ hσd
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  set P := L*c*j with hP
  have hP0 : 0 < P := by positivity
  set w := 2*(q^k*P) with hw
  have hw0 : 0 < w := by positivity
  have hjw : j ≤ w := by
    have h1 : j ≤ P := Nat.le_mul_of_pos_left j (by positivity)
    have h2 : P ≤ q^k*P := Nat.le_mul_of_pos_left P hqk
    omega
  set n := N*(8*H*q^k*L*c)*j with hn
  have hm : R*n = K*w := by rw [hn, hK, hw, hP]; ring
  set m := R*n with hmdef
  have hm0 : 0 < m := by rw [hm]; positivity
  have hd : 0 < d := by
    by_contra h
    have h1 : (0:ℝ) ≤ ((8*H*q^k*L*c:ℕ):ℝ)*j := by positivity
    nlinarith [mul_nonneg h1 (neg_nonneg.2 (not_lt.1 h))]
  have hτ : R*N*σ = m*d := by rw [← hσd, hmdef, hn]; push_cast; ring
  have hσw : 4*w*d = σ/H := by
    rw [eq_div_iff (by positivity), ← hσd, hw, hP]; push_cast; ring
  rw [hτ]
  set b := 2*δ*√(m*d) with hb
  have hT : 0 < √(m*d) := by positivity
  have hb0 : 0 < b := by positivity
  have hbT : b < √(m*d) := by rw [hb]; nlinarith
  -- the height 3b is small compared to the first step
  have hsmall : 2*(3*b) < √(P*d) := by
    have h1 : 2*(3*b) = √((12*δ)^2*(m*d)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hb]; ring
    rw [h1]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h2 : (m:ℝ) = 2*(K*q^k)*P := by rw [hm, hw]; push_cast; ring
    rw [h2]
    have h3 : (12*δ)^2*(2*(K*q^k)) < 1 := by nlinarith
    have h4 : (0:ℝ) < P*d := by positivity
    nlinarith
  have hprob (z : ℝ) : gaussLaw.real {g | Bad b (fun x => z + path d g x) j w m} ≤ ps := by
    refine (bad_prob hd hb0 hB0 (fun a => escape hd hj hq2 hP0 (Dvd.intro_left _ rfl) hsmall
      le_rfl a) hm).trans ?_
    have h1 : (m:ℝ)*(16*d^2/b^4) = 1/(δ^4*m) := by
      have h2 : b^4 = 16*δ^4*(m*d)^2 := by
        rw [hb, mul_pow, mul_pow, show √(m*d)^4 = (√(m*d)^2)^2 by ring,
          Real.sq_sqrt (by positivity)]; ring
      rw [h2]; field_simp
    have h2 : (L:ℝ) ≤ m := by
      have h3 : L ≤ m := by
        have h4 : L ≤ P := by rw [hP, mul_assoc]; exact Nat.le_mul_of_pos_right L (by positivity)
        have h5 : P ≤ q^k*P := Nat.le_mul_of_pos_left P hqk
        have h6 : w ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left w hK0
        omega
      exact_mod_cast h3
    have h3 : 1/(δ^4*m) ≤ ps/2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have h4 := hL.trans h2
      rw [div_le_iff₀ (by positivity)] at h4
      linarith
    rw [h1]; linarith
  refine ⟨{w' | Bad b (fun x => w'.2 + path d w'.1 x) j w m}, ?_, fun z g g' h => ?_, fun z => ?_,
    fun g z h => h.1, fun g u z h hu i hi => ?_⟩
  · exact bad_meas (f := fun (w' : (ℕ → ℝ) × ℝ) x => w'.2 + path d w'.1 x)
      (fun x => measurable_snd.add ((path_measurable d x).comp measurable_fst)) b j w m
  · have h1 : ∀ x ≤ m, z + path d g x = z + path d g' x := fun x hx => by
      rw [path, path, Finset.sum_congr rfl fun l hl => h l ((Finset.mem_range.1 hl).trans_le hx)]
    exact propext ⟨Bad.congr h1, Bad.congr fun x hx => (h1 x hx).symm⟩
  · -- the geometric mean of the two bounds
    have h1 := hprob z
    have h2 : gaussLaw.real {g | Bad b (fun x => z + path d g x) j w m} ≤
        225*Real.exp (-(2*(|z|/√(m*d)))) := by
      have h3 : {g | Bad b (fun x => z + path d g x) j w m} ⊆
          {g | ∃ x, x < m ∧ Near b (fun x => z + path d g x) x} := fun g hg => hg.1
      exact (measureReal_mono h3).trans (near_prob hd hm0 hbT)
    set X := gaussLaw.real {g | Bad b (fun x => z + path d g x) j w m}
    have h3 : 0 ≤ X := measureReal_nonneg
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hps.le, ← Real.exp_natCast_mul]
    have h4 : ((2:ℕ):ℝ) * -(|z|/√(m*d)) = -(2*(|z|/√(m*d))) := by push_cast; ring
    rw [h4, sq]
    calc X*X ≤ ps*(225*Real.exp (-(2*(|z|/√(m*d))))) := by gcongr
      _ = _ := by ring
  · refine close_of_not_bad (m := m) hd hj hw0 hjw hb0.le h hu ?_ ?_ ?_
    · exact Nat.mul_le_mul_right n hi
    · exact Dvd.dvd.mul_left (Dvd.intro_left _ rfl) _
    · have h1 := mul_le_mul_of_nonneg_left hHη hσ.le
      rw [hσw, div_le_iff₀ (Nat.cast_pos.2 hH0)]
      linarith

end OracleCount.PriceLimit
