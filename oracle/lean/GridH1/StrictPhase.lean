module
public import GridH1.StrictUpper
public import GridH1.ArithmeticPath

/-! Charge only nonresonant rates. Eligibility depends on the endpoint
states of a chain, so the local reward remains measurable in that bin. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridGeneral
variable {f g : ℝ → ℝ} {lam hi : ℝ}

structure PhaseReady (d : Walker) (lam hi : ℝ) : Prop where
  zero : d.GoodAt lam hi 0
  good : ∀ v, ¬ BadHeight d.h d.Q v → d.GoodAt lam hi v

def phaseEligible (d : Walker) (N : ℕ → ℕ → Prop) (X : Fin d.n → ℝ) (l r : ℕ) : Prop :=
  N l r ∧ ¬ BadHeight d.h d.Q (binRate X d.G l r)

def strictBin (d : Walker) (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool)
    (P R : ℕ × ℕ) : Batch → ℝ≥0∞ :=
  lowerBin d (fun l r => N l r ∧ ¬ BadHeight d.h d.Q
    (((R.2-P.2:ℕ):ℝ)/((r-l:ℕ):ℝ))) φ dir P R

private theorem strictBin_mean : ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Walker} {lam hi : ℝ}, PhaseReady d lam hi →
    ∀ (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool) (P R : ℕ × ℕ), P.1 < R.1 → R.1 ≤ d.G →
    ∫⁻ w, strictBin d N φ dir P R w ∂poissonSample uniformTime d.n ≤
      min 1 (ENNReal.ofReal (C/(√(d.n*lam)*√(gridLen d.G P.1 R.1)))) := by
  obtain ⟨C,hC,h⟩ := halfBin_mean_at
  obtain ⟨D,hD,atom⟩ := dirCell_atom
  refine ⟨max C D,le_max_of_le_left hC,fun {d lam hi} ready N φ dir P R h1 h2 => ?_⟩
  have hd := ready.zero
  unfold strictBin lowerBin
  split
  swap
  · simp
  have hf : Inside d.G dir (if dir then P.1 else R.1) (R.1-P.1) := by
    cases dir
    · exact ⟨Nat.sub_le _ _, h2⟩
    · change P.1+(R.1-P.1) ≤ d.G; omega
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hd.clock.gpos
  have hlam := hd.clock.pos
  have hq : (0:ℝ) ≤ (R.1:ℝ)-P.1 := sub_nonneg.mpr (by exact_mod_cast h1.le)
  have e : √lam*(√((d.n:ℝ)/d.G)*√((R.1-P.1:ℕ):ℝ)) = √(d.n*lam)*√(gridLen d.G P.1 R.1) := by
    rw [Nat.cast_sub h1.le, gridLen, ← sqrt_mul (by positivity), ← sqrt_mul hlam.le,
      ← sqrt_mul (by positivity)]
    congr 1; ring
  rw [← e]
  unfold phaseOf
  split
  · next ok =>
    refine (h φ dir _ _ _ (ready.good _ ok.2) (by omega) hf).trans ?_
    gcongr
    exact le_max_left _ _
  let o := if dir then P.1 else R.1
  let q := R.1-P.1
  let k := R.2-P.2
  have hm : MeasurableSet {w | countIn (dirCell d.τ dir o 0 q) w = k} :=
    measurable_countIn (dirCell_meas _ _ _ _ _) (measurableSet_singleton _)
  have eq : halfBin d R.1 dir o q k =
      {w | countIn (dirCell d.τ dir o 0 q) w = k}.indicator (fun _ => 1) := by
    ext w
    simp [halfBin,show ¬ 2*(R.1+d.Q) ≤ q by unfold q; omega,indicator]
  rw [eq,lintegral_indicator_const hm,one_mul]
  refine le_min prob_le_one ?_
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (atom hd.clock dir o 0 q q (by unfold q; omega) le_rfl hf k).trans ?_
  rw [Nat.cast_zero,sub_zero]
  gcongr
  exact le_max_right _ _

/-- The sum over the chains of one phase: a variable of logarithmic mean. -/
theorem strict_phase_envelope : ∃ κ A : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam hi : ℝ},
    PosDens f g lam → ∀ d : Walker, PhaseReady d lam hi → d.τ = gridTime f d.G → d.G ≤ d.n^2 →
    ∀ (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool),
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤
        chainTotal (strictStep f g lam 1 κ d.n d.G (strictBin d N φ dir)) d.G d.n (times f X) →
        t ≤ Z X := by
  obtain ⟨C, hC, hbin⟩ := strictBin_mean
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have hC0 : 0 < C := by linarith
  refine ⟨1/(112*C), 4+log (4*D), by positivity, (div_le_one (by positivity)).mpr (by linarith),
    by have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g lam hi hf d hd hτ hGn N φ dir
  have hn := hd.zero.clock.npos
  have hG := hd.zero.clock.gpos
  have ht := gridTime_mono hf.toDens d.G
  have hbd := strictStep_bounded (c := 1) (κ := 1/(112*C)) (bin := strictBin d N φ dir) hf hn hG hC0.le
    one_pos (by positivity) (by rw [sqrt_one]; exact le_of_eq (by field_simp))
    (fun Q R => by rw [← hτ]; exact lowerBin_meas hd.zero.clock.mono _ φ dir Q R)
    (fun Q R h1 h2 => hbin hd N φ dir Q R h1 h2)
  obtain ⟨Z, h1, h2, h3, h4⟩ := henv d.n hn _ ((d.G+1)*(d.n+1) : ℕ) (chainTotal_meas ht hbd)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    ((chainTotal_mean_le ht hbd fun _ _ _ => min_le_left _ _).trans
      (by rw [ENNReal.ofReal_natCast])) hf.toDens
  exact ⟨Z, h1, h2, h3.trans (chain_log_sq hD hn hGn), h4⟩

/-- The rewarded points of one phase for one minimizer. -/
theorem strict_phase_bound (_hf : PosDens f g lam) {d : Walker} (hd : PhaseReady d lam hi)
    (hτ : d.τ = gridTime f d.G) {c κ z : ℝ} (hc : 1 < c) (hdc : d.c = ENNReal.ofReal c)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {N : ℕ → ℕ → Prop} {φ : ℕ} {dir : Bool} {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (cnt : Counted f d.G X)
    (hz : ∀ t : ℝ, ENNReal.ofReal (exp t) ≤ chainTotal
      (strictStep f g lam 1 κ d.n d.G (strictBin d N φ dir)) d.G d.n (times f X) → t ≤ z)
    {B : Bins} (hB : Unmergeable f X B) {m : ℕ} {k : ℕ → ℕ} (s : GridSeq B d.G m k)
    (hs : ∀ i < m, phaseEligible d N X (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) :
    (rewardedAt d (phaseEligible d N X) X (times f X) m k dir φ:ℝ)*log c ≤ z + (3-log κ)*
      (m + (∑ j ∈ Finset.range (m-1), strictLev g lam 1 d.n d.G (k j) (k (j+2)) : ℕ)) := by
  have h := strict_chain (c := 1) (g := g) (lam := lam) s hB hd.zero.clock.npos hd.zero.clock.gpos hX hκ.le (strictBin d N φ dir)
    (times f X)
  set S := ∑ j ∈ Finset.range (m-1), strictLev g lam 1 d.n d.G (k j) (k (j+2))
  set A := rewardedAt d (phaseEligible d N X) X (times f X) m k dir φ with hA
  have h1 : ∏ j ∈ Finset.range m, strictBin d N φ dir (k j, gridCum X d.G (k j))
      (k (j+1), gridCum X d.G (k (j+1))) (times f X) = ENNReal.ofReal (c^A) := by
    rw [ENNReal.ofReal_pow (by linarith), ← hdc, hA, rewardedAt, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have ag : Agrees f d.G d.τ 0 d.G := fun i _ _ => by rw [hτ]
    exact lowerBin_spot_at hd.zero cnt ag (fun l r => N l r ∧ ¬ BadHeight d.h d.Q
      (((gridCum X d.G (k (j+1))-gridCum X d.G (k j):ℕ):ℝ)/((r-l:ℕ):ℝ))) φ dir
      (s.lt j hj') (Nat.zero_le _) ((s.le_of_le hj' le_rfl).trans_eq s.last) (hs j hj')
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
theorem strict_rewarded_bound (c : ℝ) (hc : 1 < c) : ∃ A : ℝ, 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam hi : ℝ},
    PosDens f g lam → ∀ d : Walker, PhaseReady d lam hi → d.τ = gridTime f d.G → d.G ≤ d.n^2 →
    d.c = ENNReal.ofReal c → ∀ N : ℕ → ℕ → Prop,
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*d.Q*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ B, Unmergeable f X B → ∀ m k, GridSeq B d.G m k →
        (∀ i < m, phaseEligible d N X (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) → ∀ dir,
        (rewarded d (phaseEligible d N X) X (times f X) m k dir:ℝ) ≤ Z X + A*d.Q*
          (m + (∑ j ∈ Finset.range (m-1), strictLev g lam 1 d.n d.G (k j) (k (j+2)) : ℕ)) := by
  obtain ⟨κ, A₀, hκ, hκ1, hA₀, henv⟩ := strict_phase_envelope
  have hlc : 0 < log c := log_pos hc
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  let E := 2*A₀+(3-log κ)
  have hE : 0 < E := by unfold E; linarith
  refine ⟨E/log c, by positivity, ?_⟩
  intro f g lam hi hf d hd hτ hGn hdc N
  have hn1 : (1:ℝ) ≤ d.n := by exact_mod_cast hd.zero.clock.npos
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
    filter_upwards [hf.reg d.n, hall, offTimes_ae hf.toDens d.n d.G] with X hR hXZ off B hB m k s hs dir
    set S := ∑ j ∈ Finset.range (m-1), strictLev g lam 1 d.n d.G (k j) (k (j+2))
    have hphase (φ : ℕ) : (rewardedAt d (phaseEligible d N X) X (times f X) m k dir φ:ℝ)*log c ≤
        Z φ true X + Z φ false X + (3-log κ)*(m+S) := by
      have h1 := strict_phase_bound hf hd hτ hc hdc hκ hκ1 hR.mem (off.counted hf.toDens) (hXZ φ dir) hB s hs
      have h9 : Z φ dir X ≤ Z φ true X + Z φ false X := by
        have := hZ0 φ true X; have := hZ0 φ false X
        cases dir <;> linarith
      linarith
    have hle' : (rewarded d (phaseEligible d N X) X (times f X) m k dir:ℝ) ≤
        ∑ φ ∈ Finset.range d.Q, (rewardedAt d (phaseEligible d N X) X (times f X) m k dir φ:ℝ) := by
      exact_mod_cast rewarded_le hd.zero.qpos (phaseEligible d N X) X _ m k dir
    have hsum : (∑ φ ∈ Finset.range d.Q, (rewardedAt d (phaseEligible d N X) X (times f X) m k dir φ:ℝ))*log c ≤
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
