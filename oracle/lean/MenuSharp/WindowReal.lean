module

public import MenuSharp.WindowSum
public import MenuSharp.PathGain
public import PhiFinite.SumsLowerPath
public import PhiFinite.MissingWindow
import Mathlib.Tactic

/-! # One window on one path

`winLoss` is the least depth of the allowed points near the highest point of the window
(`winMiss_fine`). `window_split`: the set of the u that the window passes, times `winLoss`, is at most
kink times `winLoss` if the reference has a good knot there, up to terms with a small mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {k J a N M : ℕ} {T : ℝ} {B : ℤ → Prop} {σ : ℤ} {f : ℕ → ℝ}

theorem depR_steps (a j : ℕ) (g : ℕ → ℝ) (i : ℕ) : depR j (stepsFrom a g) i = depR (a+j) g i := by
  rw [depR, depR, steps_psum, steps_psum, add_assoc]; ring

theorem depL_steps {a j i : ℕ} (g : ℕ → ℝ) (h : i ≤ j) :
    depL j (stepsFrom a g) i = depL (a+j) g i := by
  rw [depL, depL, steps_psum, steps_psum, Nat.add_sub_assoc h]; ring

theorem fineX_eq (k : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    fineX k f x = lin k (MeshExcess.psum (groupSum k f)) x + noise k f x := fine_eq k f x

/-- **The loss at an allowed place.** -/
theorem winMiss_fine (hk : 0 < k) {j q : ℕ} (hj : J+1 ≤ j) (h : B (σ+q))
    (h1 : q ≤ k*(a+j) + k*J) (h2 : k*(a+j) ≤ q + k*J) :
    winMiss k J T B (σ + (k*(a+j) : ℕ)) a j (groupSum k f) (noise k f) ≤
      ENNReal.ofReal (fineX k f (k*(a+j)) - fineX k f q) := by
  rw [winMiss, miss_congr (p' := depL (a+j) (groupSum k f)) (q' := depR (a+j) (groupSum k f))
    (fun i hi => depL_steps _ (by omega)) (fun i _ => depR_steps a j _ i), fineX_coarse]
  rcases le_total q (k*(a+j)) with h3 | h3
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h3
    have e1 : k*(a+j) - y = q := by omega
    refine (miss_left (y := y) (by omega) ?_).trans (le_of_eq ?_)
    · have : σ + ((k*(a+j) : ℕ):ℤ) - y = σ + q := by rw [hy]; push_cast; ring
      rwa [this]
    · rw [lin_left hk _ (by omega), e1, fineX_eq]; ring_nf
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h3
    refine (miss_right (y := y) (by omega) ?_).trans (le_of_eq ?_)
    · have : σ + ((k*(a+j) : ℕ):ℤ) + y = σ + q := by rw [hy]; push_cast; ring
      rwa [this]
    · rw [lin_right hk, ← hy, fineX_eq]; ring_nf

/-- The highest point of the window is unique. -/
def OnePeak (a N : ℕ) (g : ℕ → ℝ) : Prop :=
  ∑ j ∈ Finset.range (N-1+1), {s : ℕ → ℝ | Peak (N-1) j s}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
    (stepsFrom a g) = 1

theorem one_ae (a N : ℕ) : ∀ᵐ g ∂gaussLaw, OnePeak a N g := by
  have h1 := peak_one (N-1)
  rw [← steps_law a] at h1
  exact ae_of_ae_map (steps_measurable a).aemeasurable h1

theorem winLoss_le (hO : OnePeak a N (groupSum k f)) (ν : ℕ → ℝ) :
    winLoss k J T B σ a N (groupSum k f) ν ≤ ENNReal.ofReal T := by
  rw [winLoss]
  calc _ ≤ ∑ j ∈ inner J (N-1), {s : ℕ → ℝ | Peak (N-1) j s}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
        (stepsFrom a (groupSum k f)) * ENNReal.ofReal T :=
        Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl (miss_le _ _)
    _ ≤ 1 * ENNReal.ofReal T := by
        rw [← Finset.sum_mul]
        refine mul_le_mul' ?_ le_rfl
        rw [← hO]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := one_mul _

/-- The value of `winLoss` at the highest point. -/
theorem winLoss_at (hO : OnePeak a N (groupSum k f)) {ν : ℕ → ℝ} {j : ℕ}
    (hj : Peak (N-1) j (stepsFrom a (groupSum k f)))
    (h0 : winLoss k J T B σ a N (groupSum k f) ν ≠ 0) :
    j ∈ inner J (N-1) ∧ winLoss k J T B σ a N (groupSum k f) ν =
      winMiss k J T B (σ + (k*(a+j) : ℕ)) a j (groupSum k f) ν := by
  classical
  set s := stepsFrom a (groupSum k f) with hs
  have hjr : j ∈ Finset.range (N-1+1) := Finset.mem_range.2 (by have := hj.1; omega)
  have uniq : ∀ i ∈ Finset.range (N-1+1), i ≠ j → ¬ Peak (N-1) i s := by
    intro i hi hij hp
    have h1 : ∑ l ∈ ({i, j} : Finset ℕ), {s : ℕ → ℝ | Peak (N-1) l s}.indicator
        (1 : (ℕ → ℝ) → ℝ≥0∞) s ≤ 1 := by
      rw [← hO]
      exact Finset.sum_le_sum_of_subset (by
        intro l hl; rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hi
        · rwa [Finset.mem_singleton.1 hl])
    rw [Finset.sum_pair hij, indicator_of_mem (show s ∈ {s | Peak (N-1) i s} from hp),
      indicator_of_mem (show s ∈ {s | Peak (N-1) j s} from hj), Pi.one_apply] at h1
    norm_num at h1
  have hin : j ∈ inner J (N-1) := by
    by_contra h
    refine h0 (Finset.sum_eq_zero fun i hi => ?_)
    rw [indicator_of_notMem, zero_mul]
    exact uniq i (Finset.mem_filter.1 hi).1 fun h' => h (h' ▸ hi)
  refine ⟨hin, ?_⟩
  rw [winLoss, Finset.sum_eq_single j]
  · rw [indicator_of_mem (show s ∈ {s | Peak (N-1) j s} from hj), Pi.one_apply, one_mul]
  · intro i hi hij
    rw [indicator_of_notMem (uniq i (Finset.mem_filter.1 hi).1 hij), zero_mul]
  · exact fun h => absurd hin h

/-- The size of the set of the u at which the window is firm without a mild knot. -/
def missVol (δ e ρ s U Y h : ℝ) (N M c : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  volume (missSet δ e ρ s U Y h ∅ (c*N) N M g)

/-- **The set of the u, by the kink.** -/
theorem pass_kink {δ e ρ s U Y h x : ℝ} {c : ℕ} {g : ℕ → ℝ} (hx1 : x < 1) (hs : 0 ≤ s)
    (hK : LevelKnot δ e ρ s U Y h x ∅ (c*N) N M g) (hh : 0 ≤ h) :
    passVol δ e ρ s U Y ∅ N M c g ≤
        nearVol δ e ρ s U Y h ∅ N M c g + missVol δ e ρ s U Y h N M c g ∨
      ∃ i p j, Mild δ ρ Y (chain δ e ∅ M g) (c*N) N g i p j ∧ (1-x)*s ≤ kink δ g i p j ∧
        (∃ u ∈ Ioo s U, Firm δ e ρ Y h ∅ (c*N) N M u g) ∧
        passVol δ e ρ s U Y ∅ N M c g ≤ nearVol δ e ρ s U Y h ∅ N M c g +
          ENNReal.ofReal (1/(1-x)) * ENNReal.ofReal (kink δ g i p j) := by
  have hx0 : 0 < 1-x := by linarith
  set F := {u | u ∈ Ioo s U ∧ Firm δ e ρ Y h ∅ (c*N) N M u g} with hF
  have h1 : passVol δ e ρ s U Y ∅ N M c g ≤ nearVol δ e ρ s U Y h ∅ N M c g + volume F := by
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    rintro u ⟨h1, h2⟩
    by_cases h3 : Firm δ e ρ Y h ∅ (c*N) N M u g
    · exact Or.inr ⟨h1, h3⟩
    · exact Or.inl ⟨h1, by linarith, not_lt.1 h3⟩
  by_cases hm : ∃ i p j, Mild δ ρ Y (chain δ e ∅ M g) (c*N) N g i p j
  swap
  · left
    refine h1.trans (add_le_add le_rfl (measure_mono ?_))
    exact fun u hu => ⟨hu.1, hu.2, hm⟩
  rcases F.eq_empty_or_nonempty with h2 | ⟨u₀, hu₀⟩
  · left; rw [h2, measure_empty, add_zero] at h1
    exact h1.trans le_self_add
  · right
    obtain ⟨i, p, j, hm⟩ := hm
    have h3 (u : ℝ) (hu : u ∈ F) := (hK i p j hm u hu.1).2 hu.2
    have hk0 := hm.2.2.2.2.2.2.2.2.2
    refine ⟨i, p, j, hm, ?_, ⟨u₀, hu₀⟩, h1.trans (add_le_add le_rfl ?_)⟩
    · have := h3 u₀ hu₀
      have := mul_le_mul_of_nonneg_left hu₀.1.1.le hx0.le
      linarith
    · rw [← ENNReal.ofReal_mul (by positivity)]
      calc volume F ≤ volume (Ioc 0 (1/(1-x)*kink δ g i p j)) := measure_mono fun u hu => by
            refine ⟨hs.trans_lt hu.1.1, ?_⟩
            have := h3 u hu
            rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hx0]; linarith
        _ = _ := by rw [Real.volume_Ioc, sub_zero]

/-- The reference has a mild knot in the window and the menu partition K is not close to it. -/
def BadCalm (d e ρ Y η η₁ Λ : ℝ) (k N M H R : ℕ) (K : Finset ℕ) (c : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ i p j, Mild (k*d) ρ Y (chain (k*d) e ∅ M (groupSum k f)) (c*N) N (groupSum k f) i p j ∧
    ¬ Calm d f k M (chain (k*d) e ∅ M (groupSum k f)) K p H R η η₁ Λ

/-- The far event holds at some place τ of the window with 2L ≤ τ. -/
def BadFar (d T A Kw : ℝ) (k N J₁ L n c : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ τ, c*N ≤ τ ∧ τ < c*N + N ∧ 2*L ≤ τ ∧ FarEv (3*Kw) (T+4*A) (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d)) (2*k) L J₁ n
    (τ/2) (k*τ) (groupSum (2*k) f) (noise (2*k) f)

open scoped Classical in
/-- **One window on one path.** Either the window has a good place, or what it should gain is part of
the small terms. -/
theorem window_split {d e ρ s s' U Y h x η η₁ Λ w A Kw : ℝ} {H R J₁ L n c : ℕ} {K : Finset ℕ}
    (hk : 0 < k) (hx1 : x < 1) (hs : 0 ≤ s) (hh : 0 ≤ h) (hs' : s' ≤ (1-x)*s) (hN : 0 < N)
    (hd : 0 < d) (hL : k*d*(2*L+2) ≤ w) (hc : c*N + N ≤ M) (hKB : ∀ q ∈ K, q = 0 ∨ k*M ≤ q ∨ B (σ+q)) (hO : OnePeak (c*N) N (groupSum k f))
    (hK : Quiet (k*d) Y (c*N) (groupSum k f) →
      LevelKnot (k*d) e ρ s U Y h x ∅ (c*N) N M (groupSum k f))
    (hUn : Quiet (k*d) Y (c*N) (groupSum k f) →
      LevelUnder (k*d) e ρ s U Y h Kw w ∅ (c*N) N M (groupSum k f)) :
    let m := winLoss k (2*J₁+6) T B σ (c*N) N (groupSum k f) (noise k f)
    let g := groupSum k f
    passVol (k*d) e ρ s U Y ∅ N M c g * m ≤ ENNReal.ofReal T *
        (nearVol (k*d) e ρ s U Y h ∅ N M c g + missVol (k*d) e ρ s U Y h N M c g) +
      ENNReal.ofReal T * ENNReal.ofReal U * ((if Quiet (k*d) Y (c*N) g then 0 else 1) +
        (if BadCalm d e ρ Y η η₁ Λ k N M H R K c f then 1 else 0) +
        (if BadFar d T A Kw k N J₁ L n c f then 1 else 0)) ∨
    ∃ i p j τ, GoodAt d e ρ Y η η₁ Λ w T A s' Kw k N M H R J₁ L n f K c i p j τ ∧ m ≠ 0 ∧
      (∀ q ∈ K, q ≤ k*τ + k*(2*J₁+6) → k*τ ≤ q + k*(2*J₁+6) →
        m ≤ ENNReal.ofReal (fineX k f (k*τ) - fineX k f q)) ∧
      passVol (k*d) e ρ s U Y ∅ N M c g * m ≤ ENNReal.ofReal T * nearVol (k*d) e ρ s U Y h ∅ N M c g +
        ENNReal.ofReal (1/(1-x)) * ENNReal.ofReal (kink (k*d) g i p j) * m := by
  intro m g
  have hmT : m ≤ ENNReal.ofReal T := winLoss_le hO _
  have hvU : passVol (k*d) e ρ s U Y ∅ N M c g ≤ ENNReal.ofReal U := by
    have h1 : {u | u ∈ Ioo s U ∧ lev (k*d) e ρ Y ∅ (c*N) N M u g < high (c*N) N g} ⊆ Ioo s U :=
      fun u hu => hu.1
    refine (measure_mono h1).trans ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have all : passVol (k*d) e ρ s U Y ∅ N M c g * m ≤ ENNReal.ofReal T * ENNReal.ofReal U := by
    rw [mul_comm]; exact mul_le_mul' hmT hvU
  have triv {z : ℝ≥0∞} (hz : 1 ≤ z) {y : ℝ≥0∞} : passVol (k*d) e ρ s U Y ∅ N M c g * m ≤
      y + ENNReal.ofReal T * ENNReal.ofReal U * z :=
    all.trans ((le_mul_of_one_le_right' hz).trans le_add_self)
  by_cases hQ : Quiet (k*d) Y (c*N) g
  swap
  · left; refine triv ?_
    rw [ite_eq_right hQ, add_assoc]; exact le_self_add
  by_cases hb1 : BadCalm d e ρ Y η η₁ Λ k N M H R K c f
  · left; refine triv ?_
    rw [ite_eq_left hb1, add_right_comm]; exact le_add_self
  by_cases hb2 : BadFar d T A Kw k N J₁ L n c f
  · left; refine triv ?_
    rw [ite_eq_left hb2]; exact le_add_self
  by_cases h0 : m = 0
  · left; rw [h0, mul_zero]; exact bot_le
  rcases pass_kink hx1 hs (hK hQ) hh with h1 | ⟨i, p, j, hm, h2, ⟨u, hu, hfirm⟩, h3⟩
  · left
    refine le_trans ?_ le_self_add
    rw [mul_comm]; exact mul_le_mul' hmT h1
  right
  obtain ⟨j', hj'⟩ := exists_peak (N-1) (stepsFrom (c*N) g)
  obtain ⟨hin, hat⟩ := winLoss_at hO hj' h0
  obtain ⟨-, q1, q2⟩ := Finset.mem_filter.1 hin
  have hlt : c*N + j' < c*N + N := by have := hj'.1; omega
  have hunder : Under (k*d) Kw w (c*N) N g := hUn hQ u hu (by
    have h4 : highEven (c*N) N g ≤ high (c*N) N g := topPar_le_top _ _ _ _
    have h5 : lev (k*d) e ρ Y ∅ (c*N) N M u g + h < highEven (c*N) N g := hfirm
    linarith)
  refine ⟨i, p, j, c*N+j', ⟨hm, ?_, hs'.trans h2, hunder, by omega, hlt, ?_, ?_⟩, h0, ?_, ?_⟩
  · by_contra h; exact hb1 ⟨i, p, j, hm, h⟩
  · rw [high, peak_top hj', steps_psum]
  · intro h
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    have h3 := le_of_mul_le_mul_left (hL.trans hunder.1) (mul_pos hk0 hd)
    have : ((2*L+2:ℕ):ℝ) ≤ (c*N:ℕ) := by push_cast; push_cast at h3; linarith
    have h4 : 2*L+2 ≤ c*N := by exact_mod_cast this
    exact hb2 ⟨_, by omega, hlt, by omega, h⟩
  · intro q hq h4 h5
    change winLoss _ _ _ _ _ _ _ _ _ ≤ _
    rw [hat]
    refine winMiss_fine hk (by omega) ?_ h4 h5
    rcases hKB q hq with h6 | h6 | h6
    · exfalso
      rw [h6, zero_add] at h5
      have := Nat.le_of_mul_le_mul_left h5 hk; omega
    · exfalso
      have h7 : k*M ≤ k*((c*N+j')+(2*J₁+6)) := by rw [mul_add]; omega
      have := Nat.le_of_mul_le_mul_left h7 hk; omega
    · exact h6
  · refine (mul_le_mul' h3 le_rfl).trans ?_
    rw [add_mul, mul_comm (nearVol _ _ _ _ _ _ _ _ _ _ _ _)]
    gcongr

end OracleCount.MenuSharp
