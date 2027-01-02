module
public import RegularSecond.AIC.LogNorm
public import RegularSecond.Noise.Center
public import RegularSecond.Noise.Size
/-! # Centering tilted likelihood on a growing window
See oracle/notes/regular-ranking.md sections 13.3 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {a : ℕ → ℝ} {R : ℕ → ℕ} {W : ℕ → Finset ℕ} {s t : ℝ}

structure LocalWindow (a : ℕ → ℝ) (W : ℕ → Finset ℕ) : Prop where
  large : Tendsto (fun n => ((W n).card:ℝ)) atTop atTop
  close : ∀ T : ℕ, ∀ᶠ n in atTop, ∀ m ∈ W n, (n,m) ∈ nearSet a T

def residual (t : ℝ) := (1+t)^2 / 3 + 1

theorem residual_pos (t : ℝ) : 0 < residual t := by unfold residual; positivity

def factor (a : ℕ → ℝ) (s t : ℝ) (n : ℕ) :=
  s / √(a n / (2*(n:ℝ)^2) * residual t)

def rawA (f : ℝ → ℝ) (a : ℕ → ℝ) (s t : ℝ) (n M m : ℕ) :=
  factor a s t n • tiltMat f n M m t

def rawB (f : ℝ → ℝ) (a : ℕ → ℝ) (s t : ℝ) (n M m : ℕ) :=
  factor a s t n • vec f n M m

theorem raw_cov (hs : s ^ 2 = 1) (ha : 0 < a n) (hn : 0 < n) :
    gCov (rawA f a s t n M m) (rawB f a s t n M m)
      (rawA f a s t n M k) (rawB f a s t n M k) =
      tiltCov f a t n M m k / residual t := by
  have hd := residual_pos t
  rw [rawA, rawB, rawA, rawB, Maxima.gCov_smul, ← sq, factor, div_pow,
    hs, sq_sqrt (by positivity), tiltCov]
  ring

def winA (f : ℝ → ℝ) (a : ℕ → ℝ) (W : ℕ → Finset ℕ) (s t : ℝ) (n M : ℕ) :=
  cenA (W n) (rawA f a s t n M)

def winB (f : ℝ → ℝ) (a : ℕ → ℝ) (W : ℕ → Finset ℕ) (s t : ℝ) (n M : ℕ) :=
  cenB (W n) (rawB f a s t n M)

theorem win_form (w : Fin M → ℝ) :
    gForm (winA f a W s t n M m) (winB f a W s t n M m) w =
      factor a s t n * (fluct f n M m t w -
        (∑ k ∈ W n, fluct f n M k t w) / (W n).card) := by
  simp only [winA, winB, gForm_cen, rawA, rawB, Maxima.gForm_smul, fluct,
    ← Finset.mul_sum, mul_sub, mul_div_assoc]

theorem win_cov (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    (hw : LocalWindow a W) (hs : s ^ 2 = 1) (t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ᶠ n in atTop, ∀ m ∈ W n, ∀ k ∈ W n,
      m = k ∨ (T:ℝ) ≤ |(m:ℝ) - k| →
      |gCov (winA f a W s t n (R n) m) (winB f a W s t n (R n) m)
        (winA f a W s t n (R n) k) (winB f a W s t n (R n) k) -
        (if m = k then 1 else 0)| ≤ δ := by
  set e := δ / 7
  have he : 0 < e := by positivity
  set o := (1+t)^2*(2/3) / residual t
  have u := (tilt_diag hf hc hb ha cube hr t).div_const (residual t)
  have v := (tilt_far hf hc hb ha cube hr t).div_const (residual t)
  have eq : ((1+t)^2+1) / residual t = o+1 := by
    unfold o
    have := residual_pos t
    field_simp
    unfold residual
    ring
  rw [eq] at u
  obtain ⟨L, -, hL⟩ := (nearF_basis _).eventually_iff.mp (Metric.tendsto_nhds.mp u e he)
  obtain ⟨T, -, hT⟩ := (farF_basis _).eventually_iff.mp (Metric.tendsto_nhds.mp v e he)
  set B := 2*|o|+1+e
  have hB : 0 < B := by positivity
  refine ⟨T, ?_⟩
  filter_upwards [hw.close L, hw.close T, hw.large.eventually_gt_atTop 0,
    hw.large.eventually_ge_atTop (B*(2*T)/e), ha.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 h6 m hm k hk sep
  let A := rawA f a s t n (R n)
  let b := rawB f a s t n (R n)
  let g (i j : ℕ) := gCov (A i) (b i) (A j) (b j)
  have diag (i) (hi : i ∈ W n) : |g i i - (o+1)| ≤ e := by
    have h := hL (x := (n,i)) (h1 i hi)
    rw [Real.dist_eq] at h
    unfold g A b
    rw [raw_cov hs h5 h6]
    exact h.le
  have far (i) (hi : i ∈ W n) (j) (hj : j ∈ W n)
      (hij : (T:ℝ) ≤ |(i:ℝ) - j|) : |g i j - o| ≤ e := by
    have h := hT (x := (n,i,j)) ⟨(h2 i hi).1,(h2 i hi).2,(h2 j hj).2,hij⟩
    rw [Real.dist_eq] at h
    unfold g A b
    rw [raw_cov hs h5 h6]
    exact h.le
  have bd (i) (hi : i ∈ W n) (j) (hj : j ∈ W n) : |g i j - o| ≤ B := by
    refine (abs_sub _ _).trans ?_
    have h : |g i j| ≤ (g i i + g j j)/2 := gCov_abs_le _ _ _ _
    unfold B
    linarith [(abs_le.mp (diag i hi)).2,(abs_le.mp (diag j hj)).2,le_abs_self o]
  have key := gCov_cen_close (I := W n) (A := A) (b := b) (g := g)
    (α := fun _ => 0) (c := 0) (o := o) (ε := e) (B := B) (T := T)
    (card_pos.mp (by exact_mod_cast h3)) (fun i _ j _ => by simp [g]) he.le hB.le
    bd far hm hk
  have small : B*(2*T)/(W n).card ≤ e := by
    rw [div_le_iff₀ h3, mul_comm e]
    exact (div_le_iff₀ he).mp h4
  refine (abs_sub_le _ (g m k - o) _).trans ?_
  have h : |g m k - o - (if m = k then 1 else 0)| ≤ e := by
    split
    · next h => subst k; rw [sub_sub]; exact diag m hm
    · next h => rw [sub_zero]; exact far m hm k hk (sep.resolve_left h)
  exact (add_le_add key h).trans (by unfold e at *; linarith)

end OracleCount.RegularSecond.AIC.LogScore
