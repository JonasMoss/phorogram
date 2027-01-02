module
public import HistogramAIC.LikelihoodAttainment
import Mathlib.Tactic

/-! Reduced RMG attainment from a count versus loss dichotomy.
See oracle/notes/likelihood-count.md, "Trading cuts for a long gap". -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search
open GeneralPilot

theorem log_surcharge {k : ℕ} (hk : 1 ≤ k) :
    Real.log k ^ (5/2 : ℝ) ≤ 27 * k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  let x := (k:ℝ)^(1/3:ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow h (by norm_num)
  have he : x^3 = (k:ℝ) := by
    unfold x
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hl : Real.log k ≤ 3*x := by
    rw [← he, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]
  calc
    _ ≤ (3*x)^(5/2:ℝ) := Real.rpow_le_rpow (by positivity) hl (by norm_num)
    _ ≤ (3*x)^((3:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = _ := by rw [Real.rpow_natCast, mul_pow, he]; norm_num

theorem reduced_bounds {n k : ℕ} (hl : 1 ≤ Real.log n) (hk : 1 ≤ k) (hu : k ≤ n) :
    n * reduced n k ≤ 29 * k ∧ Real.log n * (n * reduced n k) ≤ 29 * n := by
  have hn : 0 < n := hk.trans hu
  have hp : 0 < Real.log n := by linarith
  have hc : 0 < ((n-1).choose (k-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hu 1)
  have hd : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hs := log_surcharge hk
  unfold reduced
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  constructor
  · have h := Real.log_le_log hc (show ((n-1).choose (k-1) : ℝ) ≤ (n:ℝ)^(k-1) by
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _))
    rw [Real.log_pow] at h
    apply (div_le_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_right hd hp.le, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) k)]
  · rw [mul_div_cancel₀ _ hp.ne']
    have h := Real.log_le_log hc (show ((n-1).choose (k-1) : ℝ) ≤ (2:ℝ)^(n-1) by
      exact_mod_cast Nat.choose_le_two_pow _ _)
    rw [Real.log_pow] at h
    have hb : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (n-1)),
      (show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1), (show (k:ℝ) ≤ n by exact_mod_cast hu)]

variable {n : ℕ} [NeZero n]

theorem hindsight_eq (p q : ℕ → ℝ) (n : ℕ) [NeZero n] : hindsight p n = hindsight q n := by
  suffices ∀ a b : ℕ → ℝ, hindsight a n ≤ hindsight b n from le_antisymm (this p q) (this q p)
  intro a b
  have he : ∀ (i : ℕ) (X : Sample n), loss (entry a i) X = loss (entry b i) X := by
    intro i X
    unfold loss
    by_cases hv : Valid (mle n i X) X
    · have h (p : ℕ → ℝ) : entry p i X = ⟨i+1, bins hv, p (i+1)⟩ := dite_eq_left hv
      rw [h a, h b]
    · have h (p : ℕ → ℝ) : entry p i X = ⟨1, oneBin n, p 1⟩ := dite_eq_right hv
      rw [h a, h b]
  unfold hindsight
  have eq : ∀ X : Sample n, loss (atIndex a (best a n)) X = loss (atIndex b (best b n)) X := by
    intro X
    apply le_antisymm
    · exact (best_le a X (best b n X)).trans_eq (he _ _)
    · exact (best_le b X (best a n X)).trans_eq (he _ _).symm
  exact le_of_eq (integral_congr_ae (ae_of_all _ eq))

abbrev benchmark (n : ℕ) [NeZero n] := atIndex (reduced n) (best (reduced n) n)

def charge (n : ℕ) [NeZero n] := ∫ X, (benchmark n X).price ∂iid n

/-- On typical samples a low-loss count winner must pay large total
loss per bin, apart from the first eight bins. -/
def CountGap : Prop :=
  ∀ M : ℝ, 0 < M → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ᶠ m : ℕ in atTop, let n := m+1
    ∃ B : Set (Sample n), MeasurableSet B ∧ (iid n).real B ≤ C/n ∧
      ∀ᵐ X ∂iid n, X ∉ B →
        M * ((benchmark n X).k - (8:ℝ)) ≤ n * loss (benchmark n) X ∨
        δ ≤ loss (benchmark n) X

theorem charge_bound (hg : CountGap) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop,
      charge (m+1) ≤ a * hindsight (reduced (m+1)) (m+1) + K/(m+1:ℕ) := by
  obtain ⟨δ,C,hδ,hC,hg'⟩ := hg (29/a) (by positivity)
  refine ⟨232+29*C, by positivity, ?_⟩
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [hg',ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (29/(a*δ))]
    with m h hl ht'
  let n := m+1
  let p := reduced n
  obtain ⟨B,hB,hP,hgB⟩ := h
  change 1 ≤ Real.log n at hl
  change 29/(a*δ) ≤ Real.log n at ht'
  rw [div_le_iff₀ (by positivity)] at ht'
  have hm : Measurable (logRatio (benchmark n)) :=
    pick (a := fun z : Sample n × ℝ => best p n z.1)
      (f := fun z i => logRatio (entry p i.val) z)
      ((meas_best p).comp measurable_fst) (fun i => meas_log p i.val)
  have hi := (loss_int _ hm).const_mul a
  have hj := ((integrable_const (μ := iid n) (1:ℝ)).indicator hB).const_mul 29
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hu : ∀ᵐ X ∂iid n, (benchmark n X).price ≤
      a * loss (benchmark n) X + 232/n + 29 * B.indicator 1 X := by
    filter_upwards [hgB] with X hx
    let j := benchmark n X
    have hk : 1 ≤ j.k ∧ j.k ≤ n := by
      have hlt := (best p n X).isLt
      unfold j benchmark atIndex entry
      split
      · exact ⟨Nat.succ_pos _, hlt⟩
      · exact ⟨le_rfl, NeZero.pos n⟩
    obtain ⟨h1,h2⟩ := reduced_bounds hl hk.1 hk.2
    have he : reduced n j.k = j.price := (entry_price _ _ _).symm
    rw [he] at h1 h2
    have hd : 0 ≤ loss (benchmark n) X := j.bins.kl_pos _
    have hp : 0 ≤ j.price := he ▸ reduced_nonneg n j.k
    change j.price ≤ _
    by_cases hb : X ∈ B
    · rw [Set.indicator_of_mem hb, Pi.one_apply]
      have hh : (j.k:ℝ) ≤ n := by exact_mod_cast hk.2
      have : j.price ≤ 29 := le_of_mul_le_mul_left (by linarith) hn
      linarith [mul_nonneg ha.le hd, (show (0:ℝ) ≤ 232/n by positivity)]
    rw [Set.indicator_of_notMem hb, mul_zero, add_zero]
    rcases hx hb with hs|hs
    · rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hs
      apply le_of_mul_le_mul_left _ hn
      rw [mul_add, mul_div_cancel₀ _ hn.ne']
      change 29 * ((j.k:ℝ) - 8) ≤ _ at hs
      linarith
    · have hb' : j.price ≤ a*δ := by
        apply le_of_mul_le_mul_left _ (mul_pos (show 0 < Real.log n by linarith) hn)
        linarith [mul_le_mul_of_nonneg_right ht' hn.le]
      linarith [mul_le_mul_of_nonneg_left hs ha.le, (show (0:ℝ) ≤ 232/n by positivity)]
  have hi' := hi.add (integrable_const (232/(n:ℝ)))
  have hh := integral_mono_ae (indexed_price_int p (meas_best p)) (hi'.add hj) hu
  rw [integral_add' hi' hj, integral_add' hi (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_const_mul, ← Pi.one_def, integral_indicator_one hB] at hh
  refine hh.trans ?_
  change _ ≤ a * (∫ X, loss (benchmark n) X ∂iid n) + (232+29*C)/n
  rw [add_div, mul_div_assoc 29]
  linarith

theorem reduced_attains (hg : CountGap) :
    Tendsto (fun m : ℕ => risk (reduced (m+1)) (m+1) /
      hindsight (fun _ => 0) (m+1)) atTop (𝓝 1) := by
  let H := fun m : ℕ => hindsight (fun _ => 0) (m+1)
  obtain ⟨b,hb,h⟩ := hindsight_floor (fun _ => 0)
  obtain ⟨hp,ht⟩ := rate_limit (H := H) hb h
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [hp] with m hm
    exact hx.trans_le ((one_le_div hm).mpr
      ((hindsight_eq _ (reduced (m+1)) _).le.trans (hindsight_le _ _)))
  intro x hx
  let e := (x-1)/(x+4)
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have hex : e*(x+4) = x-1 := div_mul_cancel₀ _ (by linarith)
  have he1 : 0 < 1-e := by nlinarith
  obtain ⟨K,hK,hc⟩ := charge_bound hg he
  have ht' := ht.eventually (gt_mem_nhds (show 0 < e/(K+44/e) by positivity))
  filter_upwards [hp,hc,ht'] with m hm hc' ht''
  let n := m+1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  change (2+Real.log n)/n/H m < e/(K+44/e) at ht''
  rw [div_lt_iff₀ hm, div_lt_iff₀ hn, div_mul_eq_mul_div, div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity)] at ht''
  have hr : K/n + 44*(2+Real.log n)/(e*n) < e*H m := by
    rw [← div_div, ← add_div, div_lt_iff₀ hn, div_eq_mul_inv, mul_right_comm 44]
    rw [div_eq_mul_inv 44] at ht''
    linarith [mul_nonneg hK (Real.log_natCast_nonneg n)]
  have ho : (1-e)*risk (reduced n) n ≤ (1+e)*hindsight (reduced n) n +
      charge n + 44*(2+Real.log n)/(e*n) := reduced_oracle n he
  rw [hindsight_eq _ (fun _ => 0)] at ho hc'
  change charge n ≤ e*H m + K/n at hc'
  change (1-e)*risk (reduced n) n ≤ (1+e)*H m + charge n + _ at ho
  apply (div_lt_iff₀ hm).mpr
  apply lt_of_mul_lt_mul_left _ he1.le
  change (1-e)*risk (reduced n) n < (1-e)*(x*H m)
  linarith [congrArg (· * H m) hex, mul_pos he hm]

/-- Score gain from giving a one-observation gap its empirical height.
Here t is the old fitted count on that gap. -/
theorem gap_gain {t : ℝ} (ht : 0 < t) :
    t/2 - 1 ≤ t - 1 - Real.log t := by
  have h := Real.log_le_sub_one_of_pos (show 0 < t/2 by positivity)
  rw [Real.log_div ht.ne' (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- For a line, the squared residual at either endpoint is at most
four times its mean square. The signed change across the bin is s. -/
theorem endpoint_residual (r s : ℝ) :
    r^2 ≤ 4 * (r^2 - r*s + s^2/3) := by
  nlinarith [sq_nonneg (3*r - 2*s)]

/-- Cost per unit exposure of replacing an empirical height by the
true height at the common endpoint of a pair. -/
theorem pooling_cost {g u : ℝ} (hg : 0 < g) (hu : 1/2 ≤ u) :
    g * Real.log (g/u) - g + u ≤ 2 * (g-u)^2 := by
  have hp : 0 < u := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hg hp)
  apply le_of_mul_le_mul_left _ hp
  have h' := mul_le_mul_of_nonneg_left h (mul_pos hg hp).le
  rw [mul_sub, mul_assoc g u (g/u), mul_div_cancel₀ _ hp.ne'] at h'
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (g-u))]

end OracleCount.HistogramAIC.LikelihoodPilot.Search
