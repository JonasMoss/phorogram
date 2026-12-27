module

public import FixedBin.Comparison
public import FixedBin.Expansion
public import FixedBin.Center
import Mathlib.Tactic

/-! From the path comparison to sharp joint error bounds.
See oracle/note/fixed-bin/README.md, “First theorem to aim for”. -/
open Real Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

variable {n : ℕ} {a L A K z : ℝ} {X : Fin n → ℝ} {W : ℝ≥0 → ℝ}

def cutError (t : ℝ) := |t-near t|
def heightError (X : Fin n → ℝ) (t : ℝ) :=
  ‖fittedHeights X t - heights (F (near t)) (near t)‖

/-- A single pair of constants works for both statistics and both centers. -/
def InBand (lo hi : ℝ) (X : Fin n → ℝ) (t : ℝ) : Prop :=
  (lo * radius n (near t) ≤ cutError t ∧ cutError t ≤ hi * radius n (near t)) ∧
  (lo * radius n (near t) ≤ heightError X t ∧ heightError X t ≤ hi * radius n (near t))

def small (a L : ℝ) := inner a L / 16
def large (a L : ℝ) := 200 * (2 * outer a L + 1)

theorem small_pos (ha : 0 < a) (hL : 0 < L) : 0 < small a L := by
  unfold small inner capSlope
  positivity

theorem large_pos (ha : 0 < a) (hL : 0 < L) : 0 < large a L := by
  unfold large outer capSlope
  positivity

private theorem transfer {t : ℝ} (hn : 1 ≤ n) (ht : t ∈ cuts)
    (hm : |leftCDF X t - F t| ≤ radius n (near t))
    (hl : inner a L ≤ distance (radius n (near t)) (near t) t)
    (hu : distance (radius n (near t)) (near t) t ≤ outer a L) :
    InBand (small a L) (large a L) X t := by
  have hs := center_mem (near_cases t)
  have h := F_sub_bounds (cuts_unit hs) (cuts_unit ht)
  have hx := heights_bounds X hs ht
  have hr : 0 < radius n (near t) := scale_pos hn _
  have l := (le_div_iff₀ hr).mp hl
  have u := (div_le_iff₀ hr).mp hu
  unfold InBand small large cutError heightError
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [abs_nonneg (t-near t)]

private theorem eventually_radius (ha : 0 < a) (L : ℝ) (hz : 0 < z) (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, radius n s ≤ 1/10 ∧ √(n:ℝ) * (1 / (n:ℝ)) ≤ a * √(radius n s) ∧
      √(radius n s) * gainCap a L < z := by
  have hr : Tendsto (fun n => radius n s) atTop (𝓝 0) := scale_zero (order_ge s)
  have h : Tendsto (fun n => √(radius n s) * gainCap a L) atTop (𝓝 0) := by
    simpa using hr.sqrt.mul_const (gainCap a L)
  filter_upwards [eventually_ge_atTop 1, small_log (order_ge s) 0 1 ha,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/10), h.eventually_lt_const hz]
    with n hn hb hl hu
  refine ⟨hl.le,?_,hu⟩
  have hp : 0 < √(n:ℝ) := by positivity
  have hpos : 0 < radius n s := scale_pos hn _
  have hle : radius n s ≤ √(radius n s) := le_sqrt_of_sq_le (by nlinarith)
  have hb' : 1 ≤ a * radius n s * √(n:ℝ) := by simpa [radius] using hb
  apply le_of_mul_le_mul_right _ hp
  have hx : √(n:ℝ) * (1 / (n:ℝ)) * √(n:ℝ) = 1 := by
    rw [mul_right_comm, mul_self_sqrt (by positivity)]
    field_simp
  rw [hx]
  exact hb'.trans (by gcongr)

/-- On the common good event, all near fits follow the Gaussian selector
away from ties, and both errors have the sharp scale of their own center. -/
theorem fit_on_good (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hL : 0 < L) (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, ∀ T : (Fin n → ℝ) → ℝ, Fits T →
      ∀ (X : Fin n → ℝ) (W : ℝ≥0 → ℝ), Good A K a L X W →
        InBand (small a L) (large a L) X (T X) ∧
        (z < centerDiff W → near (T X) = first) ∧
        (centerDiff W < -z → near (T X) = second) := by
  filter_upwards [eventually_ge_atTop 1, expansion hA hK ha,
    eventually_radius ha L hz first, eventually_radius ha L hz second] with n hn he hf hs
  intro T hT X W h
  obtain ⟨ht, best⟩ := hT.2 X
  have cond (s : ℝ) (hc : s = first ∨ s = second) :
      radius n s ≤ 1/10 ∧ √(n:ℝ) * (1 / (n:ℝ)) ≤ a * √(radius n s) ∧
        √(radius n s) * gainCap a L < z := by
    rcases hc with rfl|rfl
    · exact hf
    · exact hs
  have approx (s : ℝ) (hc : s = first ∨ s = second) : Approx n a s (noise W s) W (J X) :=
    fun t ht => (he X W h.bounded h.kmt s hc t ht).2
  have low (s : ℝ) (hc : s = first ∨ s = second) :
      noise W s + 19*a*√(radius n s) ≤ J X (T X) := by
    obtain ⟨u,hu,hprof⟩ := profitable hn hc ha (cond s hc).1 (h.window s hc) (approx s hc)
    have hb := mul_le_mul_of_nonneg_left (best u hu) (sqrt_nonneg (n:ℝ))
    have htol := (cond s hc).2.1
    unfold J at *
    linarith only [hb,hprof,htol]
  have hc := near_cases (T X)
  obtain ⟨lo,hi,hu⟩ := localized hn ht rfl ha hL (h.window _ hc) (approx _ hc) (low _ hc)
  refine ⟨transfer hn ht (he X W h.bounded h.kmt _ hc _ ht).1 lo hi, ?_⟩
  have hwin (s : ℝ) (hcs : s = first ∨ s = second) :
      noise W s < noise W (near (T X)) + z := by
    have hp : 0 ≤ 19*a*√(radius n s) := by positivity
    linarith only [hp,low s hcs,hu,(cond _ hc).2.2]
  change (z < noise W first - noise W second → _) ∧
    (noise W first - noise W second < -z → _)
  rcases hc with eq|eq
  · have hr := hwin second (Or.inr rfl)
    rw [eq] at hr ⊢
    exact ⟨fun _ => rfl,fun hl => by linarith⟩
  · have hr := hwin first (Or.inl rfl)
    rw [eq] at hr ⊢
    exact ⟨fun hl => by linarith,fun _ => rfl⟩

end OracleCount.FixedBin
