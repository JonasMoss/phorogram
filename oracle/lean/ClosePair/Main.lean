import ClosePair.Pair
import Mathlib.Tactic

/-! # The perfect correction fails when the least width is of order n^(-2)

Least squares, the density 1/2 + x, and every number of bins that fits. For a least width
w ≤ 1/(1000 n²) the number of bins chosen with the perfect correction has mean loss at least 5/3,
while the smallest loss in the list has mean at most 1/12. -/
open MeasureTheory Set Filter Finset
noncomputable section
namespace OracleCount.ClosePair
open GeneralPilot FactorFour
variable {n k : ℕ} {w e : ℝ} {T : ∀ k, (Fin n → ℝ) → Fin (k+1) → ℝ}

/-- The numbers of bins k ≥ 1 with k w ≤ 1. -/
def counts (w : ℝ) : Finset ℕ := Finset.Icc 1 ⌊1/w⌋₊

theorem mem_counts (hw : 0 < w) : k ∈ counts w ↔ 1 ≤ k ∧ k*w ≤ 1 := by
  rw [counts, Finset.mem_Icc, Nat.le_floor_iff (by positivity), le_div_iff₀ hw]

/-- The rule K takes the number of bins with the smallest sum of training score and expected
gap between test and training score. The fit with k bins has the cuts T k. -/
structure PerfectChoice (f : ℝ → ℝ) (w : ℝ) (T : ∀ k, (Fin n → ℝ) → Fin (k+1) → ℝ)
    (K : (Fin n → ℝ) → ℕ) : Prop where
  meas : Measurable K
  mem : ∀ X, K X ∈ counts w
  best : ∀ X, ∀ k ∈ counts w, score X (fitted X (T (K X) X)) + meanGap f (T (K X)) ≤
    score X (fitted X (T k X)) + meanGap f (T k)

/-- The smallest true loss among all numbers of bins. -/
def hindsight (f : ℝ → ℝ) (w : ℝ) (T : ∀ k, (Fin n → ℝ) → Fin (k+1) → ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ k : counts w, loss f (fitted X (T k X))

def height2 (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) : ℝ := ∑ i, freq X t i^2/width t i

theorem overlap (hw : 0 < w) {t : Fin (k+1) → ℝ} (ht : t ∈ FactorFour.Cuts k w) (X : Fin n → ℝ) :
    ∃ r, 0 ≤ r ∧ r ≤ 3/2 ∧ loss line (fitted X t) = height2 X t - 2*r + 13/12 := by
  have hf := line_density
  refine ⟨∑ i, freq X t i * (mass line t i / width t i), ?_, ?_, ?_⟩
  · refine sum_nonneg fun i _ => mul_nonneg ?_ (div_nonneg ?_ (width_pos hw ht i).le)
    · unfold freq; rw [mass_inside]; positivity
    · exact intervalIntegral.integral_nonneg (mono hw.le ht (Fin.castSucc_le_succ i)) fun u hu =>
        (hf.pos u ⟨(mem01 hw.le ht _).1.trans hu.1, hu.2.trans (mem01 hw.le ht _).2⟩).le
  · have h1 (i) : mass line t i / width t i ≤ 3/2 := by
      have := width_pos hw ht i
      rw [div_le_iff₀ this, mass, line_eq, tilt_int]
      have a := mem01 hw.le ht i.succ
      have b := mem01 hw.le ht i.castSucc
      unfold width at *
      nlinarith [a.2, b.2]
    have h2 : ∑ i, freq X t i ≤ 1 := by
      simp only [freq_cdf hw.le ht]
      rw [sum_steps (fun j => leftCDF X (t j))]
      linarith [(left_mem X (t (Fin.last k))).2, (left_mem X (t 0)).1]
    calc _ ≤ ∑ i, freq X t i * (3/2) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) ?_
          unfold freq; rw [mass_inside]; positivity
      _ = (∑ i, freq X t i) * (3/2) := (sum_mul _ _ _).symm
      _ ≤ _ := by linarith
  · rw [loss_fitted hf hw ht, line_sq, mul_sum, height2, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · norm_num

theorem gap_eq' (hw : 0 < w) {t : Fin (k+1) → ℝ} (ht : t ∈ FactorFour.Cuts k w) (X : Fin n → ℝ) :
    test line (fitted X t) - score X (fitted X t) = loss line (fitted X t) - 13/12 + height2 X t := by
  have h1 : loss line (fitted X t) = test line (fitted X t) + 13/12 := by
    rw [fitted, loss_step line_density, line_sq]; norm_num
  rw [score_fitted hw ht, h1, height2]; ring

theorem h2_int (hw : 0 < w) (hT : Fits w e (T k)) :
    Integrable (fun X => height2 X (T k X)) (sampleLaw line n) := by
  have := (score_int line_density hw hT.meas hT.mem).neg
  refine this.congr (ae_of_all _ fun X => ?_)
  rw [Pi.neg_apply, score_fitted hw (hT.mem X), neg_neg]; rfl

theorem gap_lower (hw : 0 < w) (hT : Fits w e (T k)) : -3 ≤ meanGap line (T k) := by
  have := line_density.prob
  have h1 := loss_int line_density hw hT.meas hT.mem
  unfold meanGap
  simp only [fun X => gap_eq' hw (hT.mem X) X]
  have := integral_mono (μ := sampleLaw line n) (integrable_const (-3:ℝ))
    ((h1.sub (integrable_const (13/12))).add (h2_int hw hT)) fun X => by
    obtain ⟨r, _, h2, h3⟩ := overlap hw (hT.mem X) X
    have : 0 ≤ height2 X (T k X) :=
      sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (width_pos hw (hT.mem X) i).le
    change -3 ≤ loss line (fitted X (T k X)) - 13/12 + height2 X (T k X)
    linarith
  simpa using this

theorem gap_upper (hn : 200 ≤ n) (hw : 0 < w) (hT : Fits w e (T 3)) :
    meanGap line (T 3) ≤ 2*(1/(n^2*w) + 101 + 6/7*√(1/(n^2*w))) := by
  have := line_density.prob
  have : NeZero n := ⟨by omega⟩
  have h1 := loss_int line_density hw hT.meas hT.mem
  obtain ⟨b1, b2⟩ := bound_mean line_density line_le hn hw
  unfold meanGap
  simp only [fun X => gap_eq' hw (hT.mem X) X]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b2 zero_le_two)
  rw [← integral_const_mul]
  refine integral_mono_ae ((h1.sub (integrable_const (13/12))).add (h2_int hw hT))
    (b1.const_mul 2) ?_
  have hr := line_density.h1.dens.reg n
  rw [line_density.h1.law_ext] at hr
  filter_upwards [hr] with X hX
  obtain ⟨r, h0, _, h3⟩ := overlap hw (hT.mem X) X
  have hj : Function.Injective fun i => prim (ext line) (X i) := hX.inj
  have := three_bins (n := n) line_density line_le hw
    (fun i j hij => hj (congrArg (prim (ext line)) hij)) (fun i => (hX.mem i).1.ne')
    (fun i => (hX.mem i).2.ne) (hT.mem X)
  change loss line (fitted X (T 3 X)) - 13/12 + height2 X (T 3 X) ≤ 2 * bound line w X
  change height2 X (T 3 X) ≤ _ at this
  linarith

/-- With two close observations, three bins reach a very low score. -/
theorem pair_score (hn : 0 < n) (hw : 0 < w) (hT : Fits w e (T 3)) {X : Fin n → ℝ}
    (hX : X ∈ closePair n w) : 4*(1/(n^2*w)) - e ≤ height2 X (T 3 X) := by
  obtain ⟨i, j, hij, hi, hd⟩ := hX
  have hd := abs_lt.mp hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let l := min (X i) (X j)
  have l1 : 2*w < l := lt_min (by linarith [hi.1]) (by linarith [hi.1])
  have l2 : l ≤ 1-3*w := (min_le_left _ _).trans hi.2
  have l3 : X i < l + w := by rw [← sub_lt_iff_lt_add]; exact lt_min (by linarith) (by linarith)
  have l4 : X j < l + w := by rw [← sub_lt_iff_lt_add]; exact lt_min (by linarith) (by linarith)
  let t : Fin 4 → ℝ := ![0, l, l+w, 1]
  have ht : t ∈ FactorFour.Cuts 3 w := by
    refine ⟨rfl, rfl, fun m => ?_⟩
    fin_cases m
    · change w ≤ l - 0; linarith
    · change w ≤ l + w - l; linarith
    · change w ≤ 1 - (l+w); linarith
  have h1 := hT.near X t ht
  rw [score_fitted hw ht, score_fitted hw (hT.mem X)] at h1
  have h2 : freq X t 1^2/width t 1 ≤ ∑ m, freq X t m^2/width t m :=
    single_le_sum (f := fun m => freq X t m^2/width t m)
      (fun m _ => div_nonneg (sq_nonneg _) (width_pos hw ht m).le) (Finset.mem_univ 1)
  have h3 : 2/(n:ℝ) ≤ freq X t 1 := by
    change _ ≤ sampleMass X l (l+w)
    rw [mass_inside]
    gcongr
    have : ({i, j} : Finset (Fin n)) ⊆ inside X l (l+w) := by
      intro m hm
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [inside, mem_filter]
      rcases hm with rfl | rfl
      exacts [⟨Finset.mem_univ _, min_le_left _ _, l3⟩, ⟨Finset.mem_univ _, min_le_right _ _, l4⟩]
    have := Finset.card_le_card this
    rw [card_pair hij] at this
    exact_mod_cast this
  have h4 : width t 1 = w := by change l + w - l = w; ring
  rw [h4] at h2
  have h5 : (2/(n:ℝ))^2/w ≤ freq X t 1^2/w := by gcongr
  have h6 : (2/(n:ℝ))^2/w = 4*(1/(n^2*w)) := by field_simp; norm_num
  unfold height2
  linarith

theorem pick_eq {K : (Fin n → ℝ) → ℕ} (hK : ∀ X, K X ∈ counts w) (X : Fin n → ℝ) :
    loss line (fitted X (T (K X) X)) =
      ∑ k ∈ counts w, {X | K X = k}.indicator (fun X => loss line (fitted X (T k X))) X := by
  rw [sum_eq_single (K X)]
  · rw [indicator_of_mem rfl]
  · intro k _ hk; exact indicator_of_notMem (show X ∉ {X | K X = k} from fun h => hk h.symm) _
  · intro h; exact absurd (hK X) h

theorem loss_nonneg (f g : ℝ → ℝ) : 0 ≤ loss f g :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

/-- **The perfect correction fails.** The density is 1/2 + x, the least width is at most
1/(1000 n²), and the training score with k bins is within e ≤ 1/n of the best for every k. The
rule with the perfect correction has mean loss at least 5/3. Hindsight has mean loss at most 1/12. -/
theorem perfect_fails (hn : 200 ≤ n) (hw : 0 < w) (hw' : w ≤ 1/(1000*n^2)) (he : e ≤ 1/n)
    (hT : ∀ k ∈ counts w, Fits w e (T k)) {K : (Fin n → ℝ) → ℕ} (hK : PerfectChoice line w T K) :
    5/3 ≤ ∫ X, loss line (fitted X (T (K X) X)) ∂sampleLaw line n ∧
      ∫ X, hindsight line w T X ∂sampleLaw line n ≤ 1/12 := by
  have := line_density.prob
  have hn' : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hw6 : w ≤ 1/1000000 := hw'.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have h1 : 1 ∈ counts w := (mem_counts hw).mpr ⟨le_rfl, by push_cast; linarith⟩
  have h3 : 3 ∈ counts w := (mem_counts hw).mpr ⟨by norm_num, by push_cast; linarith⟩
  constructor
  · let A : ℝ := 1/(n^2*w)
    have hA : 1000 ≤ A := by
      unfold A
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hw'
      linarith
    have hs : √A ≤ A/31 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hE : ∀ X ∈ closePair n w, 1736/1000*A ≤ loss line (fitted X (T (K X) X)) := by
      intro X hX
      have a := pair_score (by omega) hw (hT 3 h3) hX
      have b := hK.best X 3 h3
      have c := gap_lower hw (hT _ (hK.mem X))
      have d := gap_upper hn hw (hT 3 h3)
      obtain ⟨r, _, r2, r3⟩ := overlap hw ((hT _ (hK.mem X)).mem X) X
      rw [score_fitted hw ((hT _ (hK.mem X)).mem X), score_fitted hw ((hT 3 h3).mem X)] at b
      change -height2 X (T (K X) X) + _ ≤ -height2 X (T 3 X) + _ at b
      have he' : e ≤ 1/200 := he.trans (by gcongr)
      change 4*A - e ≤ _ at a
      change _ ≤ 2*(A + 101 + 6/7*√A) at d
      linarith
    have hi : Integrable (fun X => loss line (fitted X (T (K X) X))) (sampleLaw line n) := by
      simp only [pick_eq hK.mem]
      exact integrable_finsetSum _ fun k hk =>
        (loss_int line_density hw (hT k hk).meas (hT k hk).mem).indicator
          (hK.meas (measurableSet_singleton k))
    have hm := integral_mono (μ := sampleLaw line n) (f := (closePair n w).indicator fun _ => 1736/1000*A)
      ((integrable_const _).indicator closePair_meas) hi fun X => by
        by_cases hX : X ∈ closePair n w
        · rw [indicator_of_mem hX]; exact hE X hX
        · rw [indicator_of_notMem hX]; exact loss_nonneg _ _
    rw [integral_indicator closePair_meas, setIntegral_const, smul_eq_mul] at hm
    have hq := mul_le_mul_of_nonneg_right (pair_prob hn hw hw') (show 0 ≤ 1736/1000*A by positivity)
    have e1 : 107/100*((n:ℝ)^2*w)*(1736/1000*A) = 107/100*(1736/1000) := by unfold A; field_simp
    linarith
  · have hr := line_density.h1.dens.reg n
    rw [line_density.h1.law_ext] at hr
    have h0 : ∀ X, 0 ≤ hindsight line w T X := fun X => Real.iInf_nonneg fun _ => loss_nonneg _ _
    refine (integral_mono_of_nonneg (g := fun _ => 1/12) (ae_of_all _ h0) (integrable_const _) ?_).trans
      (by simp)
    filter_upwards [hr] with X hX
    refine (ciInf_le ⟨0, forall_mem_range.mpr fun _ => loss_nonneg _ _⟩ ⟨1, h1⟩).trans_eq ?_
    have ht := (hT 1 h1).mem X
    have t0 : T 1 X 0 = 0 := ht.1
    have t1 : T 1 X 1 = 1 := ht.2.1
    have m1 : freq X (T 1 X) 0 = 1 := by
      change sampleMass X (T 1 X 0) (T 1 X 1) = 1
      have : inside X 0 1 = Finset.univ :=
        filter_true_of_mem fun i _ => ⟨(hX.mem i).1.le, (hX.mem i).2⟩
      rw [t0, t1, mass_inside, this, card_univ, Fintype.card_fin, div_self hp.ne']
    have m2 : mass line (T 1 X) 0 = 1 := by
      change ∫ x in T 1 X 0..T 1 X 1, line x = 1
      rw [t0, t1]; exact line_density.mass
    have m3 : width (T 1 X) 0 = 1 := by change T 1 X 1 - T 1 X 0 = 1; rw [t0, t1]; norm_num
    change loss line (fitted X (T 1 X)) = 1/12
    rw [loss_fitted line_density hw ht, Fin.sum_univ_one, m1, m2, m3, line_sq]
    norm_num

/-- The mean loss of the rule is at least 20 times that of hindsight. -/
theorem factor_twenty (hn : 200 ≤ n) (hw : 0 < w) (hw' : w ≤ 1/(1000*n^2)) (he : e ≤ 1/n)
    (hT : ∀ k ∈ counts w, Fits w e (T k)) {K : (Fin n → ℝ) → ℕ} (hK : PerfectChoice line w T K) :
    20 * ∫ X, hindsight line w T X ∂sampleLaw line n ≤
      ∫ X, loss line (fitted X (T (K X) X)) ∂sampleLaw line n := by
  have := perfect_fails hn hw hw' he hT hK
  linarith

/-- Fits and a rule as in `perfect_fails` exist, for every density, width and positive tolerance. -/
theorem exists_perfect (f : ℝ → ℝ) (n : ℕ) (hw : 0 < w) (hw1 : w ≤ 1) (he : 0 < e) :
    ∃ (T : ∀ k, (Fin n → ℝ) → Fin (k+1) → ℝ) (K : (Fin n → ℝ) → ℕ),
      (∀ k ∈ counts w, Fits w e (T k)) ∧ PerfectChoice f w T K := by
  classical
  have h (k : ℕ) : ∃ S : (Fin n → ℝ) → Fin (k+1) → ℝ, k ∈ counts w → Fits w e S := by
    by_cases hk : k ∈ counts w
    · obtain ⟨h1, h2⟩ := (mem_counts hw).mp hk
      have hk' : (0:ℝ) < k := by exact_mod_cast h1
      obtain ⟨S, hS⟩ := exists_fits hw (s := even k) ⟨by simp [even], by simp [even, hk'.ne'],
        fun i => by rw [even_step h1, le_div_iff₀ hk']; linarith⟩ n he
      exact ⟨S, fun _ => hS⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hk⟩
  choose T hT using h
  let c := fun (X : Fin n → ℝ) k => score X (fitted X (T k X)) + meanGap f (T k)
  have hc (k) (hk : k ∈ counts w) : Measurable fun X => c X k := by
    have := hT k hk
    unfold c
    simp only [score_fitted hw (this.mem _)]
    have hm (j) : Measurable fun X => T k X j := (measurable_pi_apply j).comp this.meas
    refine Measurable.add_const (Measurable.fun_neg (Finset.measurable_fun_sum _ fun i _ => ?_)) _
    exact ((freq_meas hw.le this.meas this.mem i).pow_const 2).div ((hm _).sub (hm _))
  let P := fun X k => k ∈ counts w ∧ ∀ l ∈ counts w, c X k ≤ c X l
  have hP (X) : ∃ k, P X k := by
    obtain ⟨k, h1, h2⟩ := exists_min_image (counts w) (c X)
      ⟨1, (mem_counts hw).mpr ⟨le_rfl, by simpa using hw1⟩⟩
    exact ⟨k, h1, h2⟩
  refine ⟨T, fun X => Nat.find (hP X), hT, measurable_find hP fun k => ?_,
    fun X => (Nat.find_spec (hP X)).1, fun X => (Nat.find_spec (hP X)).2⟩
  by_cases hk : k ∈ counts w
  · have : {X | P X k} = ⋂ l ∈ counts w, {X | c X k ≤ c X l} := by ext X; simp [P, hk]
    rw [this]
    exact Finset.measurableSet_biInter _ fun l hl => measurableSet_le (hc k hk) (hc l hl)
  · have : {X | P X k} = ∅ := by ext X; simp [P, hk]
    rw [this]; exact MeasurableSet.empty

end OracleCount.ClosePair
