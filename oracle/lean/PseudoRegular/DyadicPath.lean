module

public import PseudoRegular.PreLaw
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

namespace DyadicPath

def grid (n k : ℕ) : ℝ≥0 := ⟨k / (2:ℝ)^n, by positivity⟩
def idx (n : ℕ) (t : ℝ≥0) := ⌊(t:ℝ) * 2^n⌋₊
def step (X : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) := X (grid n (idx n t))
def path (X : ℝ≥0 → ℝ) (t : ℝ≥0) := limUnder atTop (fun n => step X n t)

theorem grid_dist (n k : ℕ) :
    dist (grid n k).val (grid n (k+1)).val ≤ (1/2:ℝ)^n := by
  simp only [grid,Real.dist_eq,Nat.cast_add,Nat.cast_one,← sub_div,div_pow,one_pow,
    show (k:ℝ)-(k+1) = -1 by ring, abs_div,abs_neg,abs_one,abs_of_pos (by positivity : (0:ℝ)<2^n)]
  exact le_rfl

theorem idx_error (n : ℕ) (t : ℝ≥0) :
    dist (grid n (idx n t)).val (t:ℝ) ≤ (1/2:ℝ)^n := by
  rw [Real.dist_eq,abs_sub_comm,div_pow,one_pow]
  have ht := Nat.floor_le (by positivity : 0 ≤ (t:ℝ) * 2^n)
  change |(t:ℝ) - ((idx n t : ℕ) : ℝ) / 2^n| ≤ _
  unfold idx
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).2 ht))]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^n)
  rw [sub_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  exact (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le

theorem idx_lt {M : ℕ} {t : ℝ≥0} (ht : (t:ℝ) < M) (n : ℕ) : idx n t < M*2^n := by
  apply (Nat.floor_lt (by positivity : 0 ≤ (t:ℝ)*2^n)).2
  push_cast
  gcongr

theorem idx_succ (n : ℕ) (t : ℝ≥0) :
    idx (n+1) t = 2*idx n t ∨ idx (n+1) t = 2*idx n t+1 := by
  have hl : 2*idx n t ≤ idx (n+1) t := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ]
    unfold idx
    linarith [Nat.floor_le (by positivity : 0 ≤ (t:ℝ)*2^n)]
  have hr : idx (n+1) t < 2*idx n t + 2 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (t:ℝ)*2^(n+1))).2
    push_cast
    rw [pow_succ]
    unfold idx
    linarith [Nat.lt_floor_add_one ((t:ℝ)*2^n)]
  omega

def Good (X : ℝ≥0 → ℝ) (M n : ℕ) : Prop :=
  ∀ k < M * 2^n, |X (grid n k) - X (grid n (k+1))| < (9/10:ℝ)^n

variable {X : ℝ≥0 → ℝ} {M n : ℕ}

theorem Good.next (hg : Good X M (n+1)) {t : ℝ≥0} (ht : (t:ℝ) < M) :
    dist (step X n t) (step X (n+1) t) ≤ (9/10:ℝ)^n := by
  have he : grid (n+1) (2*idx n t) = grid n (idx n t) := by
    apply NNReal.eq
    simp only [grid,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    field_simp
  rw [step,step,← he]
  rcases idx_succ n t with h | h
  · rw [h,dist_self]; positivity
  have hlt := idx_lt ht (n+1)
  rw [h,Real.dist_eq]
  refine (hg _ (by omega)).le.trans ?_
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem path_error (hg : ∀ k ≥ n, Good X M k) {t : ℝ≥0} (ht : (t:ℝ) < M) :
    dist (step X n t) (path X t) ≤ (9/10:ℝ)^n / (1-9/10) := by
  let f := fun j => step X (j+n) t
  have hh (j : ℕ) : dist (f j) (f (j+1)) ≤ (9/10:ℝ)^n * (9/10:ℝ)^j := by
    unfold f
    rw [show j+1+n = j+n+1 by omega, mul_comm, ← pow_add]
    exact (hg _ (by omega)).next ht
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) hh)
  have hlim : Tendsto (fun j => step X j t) atTop (nhds a) :=
    (tendsto_add_atTop_iff_nat n).mp ha
  rw [path,hlim.limUnder_eq]
  simpa [f] using dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) hh ha

theorem Good.near (hg : Good X M n) {s t : ℝ≥0} (hs : (s:ℝ) < M)
    (hst : (s:ℝ) ≤ (t:ℝ)) (hd : (t:ℝ) - s < (1/2:ℝ)^n) :
    dist (step X n s) (step X n t) ≤ (9/10:ℝ)^n := by
  have hl : idx n s ≤ idx n t := Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))
  have hr : idx n t < idx n s + 2 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (t:ℝ)*2^n)).2
    push_cast
    rw [div_pow,one_pow,lt_div_iff₀ (by positivity)] at hd
    unfold idx
    linarith [Nat.lt_floor_add_one ((s:ℝ)*2^n)]
  unfold step
  rcases show idx n t = idx n s ∨ idx n t = idx n s + 1 by omega with he | he
  · rw [he,dist_self]; positivity
  rw [he,Real.dist_eq]
  exact (hg _ (idx_lt hs n)).le

theorem path_continuous (hg : ∀ M, ∀ᶠ n in atTop, Good X M n) : Continuous (path X) := by
  refine continuous_iff_continuousAt.2 fun t => Metric.continuousAt_iff.2 fun ε he => ?_
  obtain ⟨M,hm⟩ := exists_nat_gt ((t:ℝ)+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg M)
  obtain ⟨n,hn,he'⟩ := ((eventually_ge_atTop N).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
      (by norm_num)).eventually_lt_const (show 0 < ε/22 by positivity))).exists
  refine ⟨min 1 ((1/2:ℝ)^n),by positivity,?_⟩
  intro s hst
  rw [NNReal.dist_eq] at hst
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hst
  have hs : (s:ℝ) < M := by linarith [(abs_lt.mp h1).2]
  have ht : (t:ℝ) < M := by linarith
  have ha := path_error (fun k hk => hN k (hn.trans hk)) hs
  have hb := path_error (fun k hk => hN k (hn.trans hk)) ht
  have hc : dist (step X n s) (step X n t) ≤ (9/10:ℝ)^n := by
    rcases le_total (s:ℝ) t with hl | hl
    · exact (hN n hn).near hs hl (by linarith [(abs_lt.mp h2).1])
    rw [dist_comm]
    exact (hN n hn).near ht hl (abs_lt.mp h2).2
  rw [dist_comm] at ha
  norm_num at ha hb hc he'
  linarith [dist_triangle (path X s) (step X n s) (path X t),
    dist_triangle (step X n s) (step X n t) (path X t)]

theorem modify {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (h : IsPreBrownianReal W P) :
    IsBrownianReal (fun t ω => path (fun s => W s ω) t) P := by
  constructor
  · apply h.congr
    intro t
    filter_upwards [pre_increments h 1 (fun n _ => grid n (idx n t))
      (fun _ _ => t) (fun n _ => idx_error n t)] with ω hw
    symm
    unfold path
    apply Tendsto.limUnder_eq
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)))
    filter_upwards [hw] with n hn
    rw [Real.dist_eq]
    exact (hn 0 (by positivity)).le
  · have hg : ∀ᵐ ω ∂P, ∀ M, ∀ᶠ n in atTop, Good (fun s => W s ω) M n :=
      ae_all_iff.mpr fun M => pre_increments h M grid (fun n k => grid n (k+1)) grid_dist
    filter_upwards [hg] with ω hw using path_continuous hw

end DyadicPath

/-- A concrete realization, with no existence hypothesis on Brownian motion. -/
theorem canonical_brownian :
    IsBrownianReal (fun t x => DyadicPath.path x t) preLaw :=
  DyadicPath.modify coordinate_pre

end OracleCount.PseudoRegular
