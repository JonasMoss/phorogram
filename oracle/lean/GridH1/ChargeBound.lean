module

public import GridH1.Charges

/-! # The number of rewarded points

In a minimizer no split is profitable, so all rewards in the bins with condition N are collected.
Summed over the phases and over all chains this bounds the number of rewarded points by a constant
times Q times (number of bins + sum of the levels), up to one variable of mean Q (1 + log n). -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam hi : ℝ}

/-- The rewarded points in the bins with N, counted from the left or from the right ends. -/
def rewarded (d : Walker) (N : ℕ → ℕ → Prop) (X : Fin d.n → ℝ) (w : Batch) (m : ℕ) (k : ℕ → ℕ)
    (dir : Bool) : ℕ :=
  ∑ i ∈ Finset.range m, if N (k i) (k (i+1)) then nearIn d dir (if dir then k i else k (i+1))
    (k (i+1)-k i) (binRate X d.G (k i) (k (i+1))) w else 0

/-- The rewarded points of one phase. -/
def rewardedAt (d : Walker) (N : ℕ → ℕ → Prop) (X : Fin d.n → ℝ) (w : Batch) (m : ℕ) (k : ℕ → ℕ)
    (dir : Bool) (φ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if N (k i) (k (i+1)) then phaseIn d φ dir (if dir then k i else k (i+1))
    (k (i+1)-k i) (binRate X d.G (k i) (k (i+1))) w else 0

theorem rewarded_le {d : Walker} (hQ : 0 < d.Q) (N : ℕ → ℕ → Prop) (X : Fin d.n → ℝ) (w : Batch)
    (m : ℕ) (k : ℕ → ℕ) (dir : Bool) :
    rewarded d N X w m k dir ≤ ∑ φ ∈ Finset.range d.Q, rewardedAt d N X w m k dir φ := by
  unfold rewarded rewardedAt
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : N (k i) (k (i+1))
  · simp only [h, ite_true]; exact nearIn_le hQ _ _ _ _ _
  · simp [h]

/-- The sum over the chains of one phase: a variable of logarithmic mean. -/
theorem phase_envelope : ∃ κ A : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam hi : ℝ},
    PosDens f g lam → ∀ d : Walker, d.Good lam hi → d.τ = gridTime f d.G → d.G ≤ d.n →
    ∀ (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool),
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤
        chainTotal (levelStep f g lam 1 κ d.n d.G (lowerBin d N φ dir)) d.G d.n (times f X) →
        t ≤ Z X := by
  obtain ⟨C, hC, hbin⟩ := lowerBin_mean
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have hC0 : 0 < C := by linarith
  refine ⟨1/(8*C), 4+log (4*D), by positivity, (div_le_one (by positivity)).mpr (by linarith),
    by have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g lam hi hf d hd hτ hGn N φ dir
  have hn := hd.clock.npos
  have hG := hd.clock.gpos
  have ht := gridTime_mono hf.toDens d.G
  have hbd := levelStep_bounded (c := 1) (κ := 1/(8*C)) (bin := lowerBin d N φ dir) hf hn hG hC0.le
    one_pos (by positivity) (by rw [sqrt_one]; exact le_of_eq (by field_simp))
    (fun Q R => by rw [← hτ]; exact lowerBin_meas hd.clock.mono N φ dir Q R)
    (fun Q R h1 h2 => hbin hd N φ dir Q R h1 h2)
  obtain ⟨Z, h1, h2, h3, h4⟩ := henv d.n hn _ ((d.G+1)*(d.n+1) : ℕ) (chainTotal_meas ht hbd)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    ((chainTotal_mean_le ht hbd fun _ _ _ => min_le_left _ _).trans
      (by rw [ENNReal.ofReal_natCast])) hf.toDens
  exact ⟨Z, h1, h2, h3.trans (chain_log hD hn hGn), h4⟩

/-- The rewarded points of one phase for one minimizer. -/
theorem phase_bound (hf : PosDens f g lam) {d : Walker} (hd : d.Good lam hi)
    (hτ : d.τ = gridTime f d.G) {c κ z : ℝ} (hc : 1 < c) (hdc : d.c = ENNReal.ofReal c)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {N : ℕ → ℕ → Prop} {φ : ℕ} {dir : Bool} {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hz : ∀ t : ℝ, ENNReal.ofReal (exp t) ≤ chainTotal
      (levelStep f g lam 1 κ d.n d.G (lowerBin d N φ dir)) d.G d.n (times f X) → t ≤ z)
    {B : Bins} (hB : GridFit f X d.G B) {m : ℕ} {k : ℕ → ℕ} (s : GridSeq B d.G m k)
    (hs : ∀ i < m, N (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) :
    (rewardedAt d N X (times f X) m k dir φ:ℝ)*log c ≤ z + (3-log κ)*
      (m + (∑ j ∈ Finset.range (m-1), lev g lam 1 d.n d.G (k j) (k (j+2)) : ℕ)) := by
  have h := fit_chain (c := 1) s hB hf hd.clock.npos hd.clock.gpos hX hκ.le (lowerBin d N φ dir)
    (times f X)
  set S := ∑ j ∈ Finset.range (m-1), lev g lam 1 d.n d.G (k j) (k (j+2))
  set A := rewardedAt d N X (times f X) m k dir φ with hA
  have h1 : ∏ j ∈ Finset.range m, lowerBin d N φ dir (k j, gridCum X d.G (k j))
      (k (j+1), gridCum X d.G (k (j+1))) (times f X) = ENNReal.ofReal (c^A) := by
    rw [ENNReal.ofReal_pow (by linarith), ← hdc, hA, rewardedAt, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact lowerBin_value hf hd hτ X N φ dir (s.lt j hj') (hs j hj')
  rw [h1, ← ENNReal.ofReal_mul (by positivity)] at h
  have hpos : 0 < κ^(m-1)*(1/16:ℝ)^S*c^A := by positivity
  rw [← exp_log hpos] at h
  have h3 := hz _ h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_pow, log_pow, one_div, log_inv] at h3
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  have h5 : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  have h6 : (0:ℝ) ≤ S := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left log_sixteen h6
  have h8 := mul_le_mul_of_nonneg_right h5 hlκ
  have h10 : 0 ≤ (-log κ)*S := mul_nonneg hlκ h6
  have h11 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

/-- **The number of rewarded points**, for all minimizers at once. -/
theorem rewarded_bound (c : ℝ) (hc : 1 < c) : ∃ A : ℝ, 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam hi : ℝ},
    PosDens f g lam → ∀ d : Walker, d.Good lam hi → d.τ = gridTime f d.G → d.G ≤ d.n →
    d.c = ENNReal.ofReal c → ∀ N : ℕ → ℕ → Prop,
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*d.Q*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ B, GridFit f X d.G B → ∀ m k, GridSeq B d.G m k →
        (∀ i < m, N (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) → ∀ dir,
        (rewarded d N X (times f X) m k dir:ℝ) ≤ Z X + A*d.Q*
          (m + (∑ j ∈ Finset.range (m-1), lev g lam 1 d.n d.G (k j) (k (j+2)) : ℕ)) := by
  obtain ⟨κ, A₀, hκ, hκ1, hA₀, henv⟩ := phase_envelope
  have hlc : 0 < log c := log_pos hc
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  let E := 2*A₀+(3-log κ)
  have hE : 0 < E := by unfold E; linarith
  refine ⟨E/log c, by positivity, ?_⟩
  intro f g lam hi hf d hd hτ hGn hdc N
  have hn1 : (1:ℝ) ≤ d.n := by exact_mod_cast hd.clock.npos
  have h10 := log_nonneg hn1
  choose Z hZi hZ0 hZm hZa using henv hf d hd hτ hGn N
  refine ⟨fun X => (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c,
    (integrable_finsetSum _ fun φ _ => (hZi φ true).add (hZi φ false)).div_const _,
    fun X => div_nonneg (Finset.sum_nonneg fun φ _ =>
      add_nonneg (hZ0 φ true X) (hZ0 φ false X)) hlc.le, ?_, ?_⟩
  · rw [integral_div, integral_finsetSum (f := fun φ X => Z φ true X + Z φ false X) _
      fun φ _ => (hZi φ true).add (hZi φ false), div_le_iff₀ hlc]
    have h1 (φ) : ∫ X, (Z φ true X + Z φ false X) ∂iidLaw (densLaw f) d.n ≤ 2*A₀*(1+log d.n) := by
      rw [integral_add (hZi φ true) (hZi φ false)]
      linarith [hZm φ true, hZm φ false]
    calc _ ≤ ∑ _ ∈ Finset.range d.Q, 2*A₀*(1+log d.n) := Finset.sum_le_sum fun φ _ => h1 φ
      _ = d.Q*(2*A₀*(1+log d.n)) := by simp
      _ ≤ d.Q*(E*(1+log d.n)) := by
        have : 2*A₀ ≤ E := by unfold E; linarith
        gcongr
      _ = _ := by field_simp
  · have hall := ae_all_iff.mpr fun φ => ae_all_iff.mpr fun dir => hZa φ dir
    filter_upwards [hf.reg d.n, hall] with X hR hXZ B hB m k s hs dir
    set S := ∑ j ∈ Finset.range (m-1), lev g lam 1 d.n d.G (k j) (k (j+2))
    have hphase (φ : ℕ) : (rewardedAt d N X (times f X) m k dir φ:ℝ)*log c ≤
        Z φ true X + Z φ false X + (3-log κ)*(m+S) := by
      have h1 := phase_bound hf hd hτ hc hdc hκ hκ1 hR.mem (hXZ φ dir) hB s hs
      have h9 : Z φ dir X ≤ Z φ true X + Z φ false X := by
        have := hZ0 φ true X; have := hZ0 φ false X
        cases dir <;> linarith
      linarith
    have hle' : (rewarded d N X (times f X) m k dir:ℝ) ≤
        ∑ φ ∈ Finset.range d.Q, (rewardedAt d N X (times f X) m k dir φ:ℝ) := by
      exact_mod_cast rewarded_le hd.qpos N X _ m k dir
    have hsum : (∑ φ ∈ Finset.range d.Q, (rewardedAt d N X (times f X) m k dir φ:ℝ))*log c ≤
        ∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X) + d.Q*((3-log κ)*(m+S)) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun φ _ => hphase φ).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]; simp
    have h12 : (d.Q:ℝ)*((3-log κ)*(m+S)) ≤ E*d.Q*(m+S) := by
      have : 3-log κ ≤ E := by unfold E; linarith
      calc _ = (3-log κ)*(d.Q*((m:ℝ)+S)) := by ring
        _ ≤ E*(d.Q*((m:ℝ)+S)) := by gcongr
        _ = _ := by ring
    refine hle'.trans ?_
    have e : (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c + E/log c*d.Q*(m+S) =
        (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X) + E*d.Q*(m+S))/log c := by
      field_simp
    change _ ≤ (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c + E/log c*d.Q*(m+S)
    rw [e, le_div_iff₀ hlc]
    linarith

end OracleCount.GridH1
