module

public import GridH1.StripHit

/-! # Rewards along a bin

At a grid point where the bridge of the bin is at most a and the expected counts stay close to the
chord for Q cells, the next Q cells must avoid the strip of profitable splits. Every such avoidance
is rewarded by a factor above one, and the mean of the reward stays at most one. The sign σ says on
which side of the chord the strip lies. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

structure Walker where
  τ : ℕ → ℝ
  n : ℕ
  G : ℕ
  Q : ℕ
  a : ℝ
  h : ℝ
  σ : ℝ
  c : ℝ≥0∞

variable (d : Walker)

/-- Close to the chord, and the expected counts of the next Q cells are close to the chord. -/
def Walker.Near (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) : Prop :=
  |bridge dir v y U| ≤ d.a ∧ ∀ i ≤ d.Q, |v*i - dirRate d.τ d.n dir o y (y+i)| ≤ d.a

/-- No profitable split in the second half of the next Q cells. -/
def Walker.Avoids (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) (w : Batch) : Prop :=
  ∀ i ∈ Finset.Ioc (d.Q/2) d.Q,
    ¬ (0 < d.σ*bridge dir v (y+i) (U+countIn (dirCell d.τ dir o y (y+i)) w) ∧
      d.σ*bridge dir v (y+i) (U+countIn (dirCell d.τ dir o y (y+i)) w) < d.h)

def Walker.reward (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) (w : Batch) : ℝ≥0∞ :=
  if d.Near dir o v y U then (if d.Avoids dir o v y U w then d.c else 0) else 1

variable {d}

theorem avoids_eq (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) :
    {w | d.Avoids dir o v y U w} = ⋂ i ∈ Finset.Ioc (d.Q/2) d.Q,
      countIn (dirCell d.τ dir o y (y+i)) ⁻¹'
        {k : ℕ | ¬ (0 < d.σ*bridge dir v (y+i) (U+k) ∧ d.σ*bridge dir v (y+i) (U+k) < d.h)} := by
  ext w; simp [Walker.Avoids]

theorem reward_meas (hτ : Monotone d.τ) (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) :
    Measurable[regionField (dirCell d.τ dir o y (y+d.Q))] (d.reward dir o v y U) := by
  unfold Walker.reward
  split
  · refine Measurable.ite ?_ measurable_const measurable_const
    let _ : MeasurableSpace Batch := regionField (dirCell d.τ dir o y (y+d.Q))
    rw [avoids_eq]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have hi' := (Finset.mem_Ioc.mp hi).2
    exact region_count (dirCell_meas _ _ _ _ _) (dirCell_meas _ _ _ _ _)
      (dirCell_subset hτ le_rfl (by omega)) MeasurableSet.of_discrete
  · exact measurable_const

/-- The scale at which every reward has mean at most one. -/
structure Walker.Good (d : Walker) (c₁ c₂ : ℝ) : Prop where
  clock : Clock d.τ d.n d.G c₁ c₂
  qpos : 0 < d.Q
  one : 1 ≤ d.c
  mean : ∀ (dir : Bool) (o y z U : ℕ) (v : ℝ), y+d.Q ≤ z → Inside d.G dir o z →
    ∫⁻ w, d.reward dir o v y U w ∂poissonSample uniformTime d.n ≤ 1

private def shift (dir : Bool) (σ h : ℝ) : ℝ := if (if dir then σ = 1 else σ = -1) then h else 0

private theorem shift_bounds (dir : Bool) (σ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ shift dir σ h ∧ shift dir σ h ≤ h := by
  unfold shift
  by_cases hP : (if dir then σ = 1 else σ = -1) <;> simp [hP, hh]

/-- The left end of the strip, as a value of the count. -/
private def start (dir : Bool) (σ h v : ℝ) (U y : ℕ) : ℝ := v*y-U-shift dir σ h

private theorem strip_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (dir : Bool) (h v : ℝ) (U y N : ℕ) :
    (0 < σ*bridge dir v y (U+N) ∧ σ*bridge dir v y (U+N) < h) ↔
      (start dir σ h v U y < N ∧ (N:ℝ) < start dir σ h v U y + h) := by
  have h1 : ¬ ((1:ℝ) = -1) := by norm_num
  have h2 : ¬ ((-1:ℝ) = 1) := by norm_num
  unfold start shift bridge
  rcases hσ with rfl | rfl <;> cases dir <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, h1, h2, Nat.cast_add] <;>
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

/-- **The rewards have mean at most one**, for a factor c > 1 that depends only on the constants. -/
theorem reward_mean (c₁ c₂ K : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hK : 1 ≤ K) :
    ∃ c S₀ : ℝ, 1 < c ∧ 1 ≤ S₀ ∧ ∀ d : Walker, Clock d.τ d.n d.G c₁ c₂ → 0 < d.Q →
      (d.σ = 1 ∨ d.σ = -1) → 2 ≤ d.h → d.h ≤ K*(√((d.n:ℝ)/d.G)*√(d.Q:ℝ)) →
      √((d.n:ℝ)/d.G) ≤ d.h*√(d.Q:ℝ) → S₀ ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) →
      d.a ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) → d.c = ENNReal.ofReal c → d.Good c₁ c₂ := by
  obtain ⟨p, S₀, hp, hp1, hS₀, havoid⟩ := avoid_strip c₁ c₂ (K+2) hc₁ hc₂ (by linarith)
  have hc1 : 1 < 1/(1-p) := (one_lt_div (by linarith)).mpr (by linarith)
  refine ⟨1/(1-p), S₀, hc1, hS₀, ?_⟩
  intro d hτ hQ hσ hh2 hhs hU hbig ha hc
  refine ⟨hτ, hQ, hc ▸ ENNReal.one_le_ofReal.mpr hc1.le, fun dir o y z U v hyz hf => ?_⟩
  have hc0 : 0 ≤ 1/(1-p) := by linarith
  unfold Walker.reward
  split
  swap
  · simp
  next hch =>
  obtain ⟨hb, hdr⟩ := hch
  set S := √((d.n:ℝ)/d.G)*√(d.Q:ℝ)
  let x (i : ℕ) : ℝ := start dir d.σ d.h v U (y+i)
  have hx (i) (hi : i ∈ Finset.Ioc (d.Q/2) d.Q) :
      |x i - dirRate d.τ d.n dir o y (y+i)| ≤ (K+2)*S := by
    have hd2 := abs_le.mp (hdr i (Finset.mem_Ioc.mp hi).2)
    have hb' : |v*y-U| ≤ d.a := by
      refine le_of_eq_of_le ?_ hb
      cases dir
      · simp only [bridge, Bool.false_eq_true, ite_false]; exact abs_sub_comm _ _
      · simp [bridge]
    have hb'' := abs_le.mp hb'
    have hh0 := shift_bounds dir d.σ (show 0 ≤ d.h by linarith)
    unfold x start
    push_cast
    rw [abs_le]
    constructor <;> linarith [hh0.1, hh0.2, hb''.1, hb''.2, hd2.1, hd2.2]
  have h1 := havoid d.τ d.n d.G d.Q dir o y z d.h x hτ hQ hyz hf hh2
    (by nlinarith) hU hbig hx
  have hset : {w | d.Avoids dir o v y U w} = {w | ∀ i ∈ Finset.Ioc (d.Q/2) d.Q,
        ¬ (x i < (countIn (dirCell d.τ dir o y (y+i)) w:ℝ) ∧
          (countIn (dirCell d.τ dir o y (y+i)) w:ℝ) < x i+d.h)} := by
    ext w
    exact forall₂_congr fun i _ => not_congr (strip_iff hσ _ _ _ _ _ _)
  have hm : MeasurableSet {w | d.Avoids dir o v y U w} := by
    rw [avoids_eq]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurable_countIn (dirCell_meas _ _ _ _ _) MeasurableSet.of_discrete
  have e2 : ∫⁻ w, (if d.Avoids dir o v y U w then d.c else 0)
      ∂poissonSample uniformTime d.n = d.c *
        (poissonSample uniformTime d.n) {w | d.Avoids dir o v y U w} :=
    lintegral_indicator_const hm _
  rw [e2, hc, ← ofReal_measureReal, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_one, hset]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ 1/(1-p)*(1-p) := mul_le_mul_of_nonneg_left h1 hc0
    _ = 1 := by field_simp [show 1-p ≠ 0 by linarith]

end OracleCount.GridH1
