module

public import PilotLower.Gain
public import PilotFine.LevelPilot
public import GridH1.ChargeBound
public import GridH1.SafeSlope

/-! # The rewarded points of all fits to pilots

`rewarded_bound` of `GridH1` for a finite family of slope bounds ψ i and conditions N i. In a best fit
to a pilot whose slope is bounded by ψ i, the points with small drift in the bins with N i number at
most a constant times Q times (number of bins + sum of the levels of ψ i), up to one variable. The
size of the family enters through its logarithm. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridH1 PilotFine
variable {f g ψ p : ℝ → ℝ} {lam hi : ℝ} {ι : Type}

/-- The sum over the chains of one phase and all members of the family. -/
theorem family_envelope : ∃ κ A : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam hi : ℝ},
    PosDens f g lam → ∀ d : Walker, d.Good lam hi → d.τ = gridTime f d.G → d.G ≤ d.n →
    ∀ {ι : Type} (S : Finset ι) (ψ : ι → ℝ → ℝ) (N : ι → ℕ → ℕ → Prop), S.Nonempty →
    (∀ i ∈ S, SqInt (ψ i)) → ∀ (φ : ℕ) (dir : Bool),
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*(1+log d.n) + log S.card ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ i ∈ S, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤ chainTotal
        (looseStep (ψ i) lam 1 κ d.n d.G (lowerBin d (N i) φ dir)) d.G d.n (times f X) →
        t ≤ Z X := by
  obtain ⟨C, hC, hbin⟩ := lowerBin_mean
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have hC0 : 0 < C := by linarith
  refine ⟨1/(12*C), 4+log (4*D), by positivity, (div_le_one (by positivity)).mpr (by linarith),
    by have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g lam hi hf d hd hτ hGn ι S ψ N hSne hψ φ dir
  have hn := hd.clock.npos
  have hG := hd.clock.gpos
  have ht := gridTime_mono hf.toDens d.G
  have hbd (i) (hi' : i ∈ S) := looseStep_bounded (c := 1) (κ := 1/(12*C)) (f := f)
    (bin := lowerBin d (N i) φ dir) (hψ i hi') hf.pos hn hG hC0.le
    one_pos (by positivity) (by rw [sqrt_one]; exact le_of_eq (by field_simp))
    (fun Q R => by rw [← hτ]; exact lowerBin_meas hd.clock.mono (N i) φ dir Q R)
    (fun Q R h1 h2 => hbin hd (N i) φ dir Q R h1 h2)
  let F (w : Batch) : ℝ≥0∞ := ∑ i ∈ S, chainTotal
    (looseStep (ψ i) lam 1 (1/(12*C)) d.n d.G (lowerBin d (N i) φ dir)) d.G d.n w
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun i hi' => chainTotal_meas ht (hbd i hi')
  have hS1' : (1:ℝ) ≤ S.card := by exact_mod_cast hSne.card_pos
  have hpos : 1 ≤ (d.G+1)*(d.n+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨Z, h1, h2, h3, h4⟩ := henv d.n hn F ((S.card:ℝ)*((d.G+1)*(d.n+1) : ℕ)) hFm
    (one_le_mul_of_one_le_of_one_le hS1' (by exact_mod_cast hpos))
    (by
      unfold F
      rw [lintegral_finsetSum _ fun i hi' => chainTotal_meas ht (hbd i hi')]
      refine (Finset.sum_le_sum fun i hi' =>
        chainTotal_mean_le ht (hbd i hi') fun _ _ _ => min_le_left _ _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]) hf.toDens
  refine ⟨Z, h1, h2, ?_, ?_⟩
  · have h5 := chain_log hD hn hGn
    have hn' : (0:ℝ) < d.n := by exact_mod_cast hn
    have hp' : (0:ℝ) < ((d.G+1)*(d.n+1) : ℕ) := by exact_mod_cast hpos
    have h7 : log (D*√d.n*((S.card:ℝ)*((d.G+1)*(d.n+1) : ℕ))) =
        log S.card + log (D*√d.n*((d.G+1)*(d.n+1) : ℕ)) := by
      rw [← log_mul (by positivity) (by positivity)]; ring_nf
    rw [h7] at h3
    linarith
  · filter_upwards [h4] with X hX i hi' t ht'
    exact hX t (ht'.trans (Finset.single_le_sum
      (f := fun i => chainTotal
        (looseStep (ψ i) lam 1 (1/(12*C)) d.n d.G (lowerBin d (N i) φ dir)) d.G d.n (times f X))
      (fun _ _ => zero_le) hi'))

/-- The rewarded points of one phase for one fit. -/
theorem pilot_phase (hf : PosDens f g lam) {d : Walker} (hd : d.Good lam hi)
    (hτ : d.τ = gridTime f d.G) {c κ z : ℝ} (hc : 1 < c) (hdc : d.c = ENNReal.ofReal c)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {N : ℕ → ℕ → Prop} {φ : ℕ} {dir : Bool} {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hψ : SqInt ψ) (hp : Continuous p) (hψp : SlopeBound ψ p)
    (hz : ∀ t : ℝ, ENNReal.ofReal (exp t) ≤ chainTotal
      (looseStep ψ lam 1 κ d.n d.G (lowerBin d N φ dir)) d.G d.n (times f X) → t ≤ z)
    {B : Bins} (hB : GridFit p X d.G B) {m : ℕ} {k : ℕ → ℕ} (s : GridSeq B d.G m k)
    (hs : ∀ i < m, N (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) :
    (rewardedAt d N X (times f X) m k dir φ:ℝ)*log c ≤ z + (3-log κ)*
      (m + (∑ j ∈ Finset.range (m-1), lev ψ lam 1 d.n d.G (k j) (k (j+2)) : ℕ)) := by
  have h := pilot_chain (lam := lam) (c := 1) s hB hp hψp hψ hd.clock.npos hd.clock.gpos hX hκ.le
    (lowerBin d N φ dir) (times f X)
  set S := ∑ j ∈ Finset.range (m-1), lev ψ lam 1 d.n d.G (k j) (k (j+2))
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

/-- **The number of rewarded points**, for all best fits to all pilots at once. -/
theorem pilot_rewarded (c : ℝ) (hc : 1 < c) : ∃ A : ℝ, 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam hi : ℝ},
    PosDens f g lam → ∀ d : Walker, d.Good lam hi → d.τ = gridTime f d.G → d.G ≤ d.n →
    d.c = ENNReal.ofReal c → ∀ {ι : Type} (S : Finset ι) (ψ : ι → ℝ → ℝ) (N : ι → ℕ → ℕ → Prop),
    S.Nonempty → (∀ i ∈ S, SqInt (ψ i)) →
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*d.Q*(1+log d.n+log S.card) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ j ∈ S, ∀ p, Continuous p → SlopeBound (ψ j) p →
        ∀ B, GridFit p X d.G B → ∀ m k, GridSeq B d.G m k →
        (∀ i < m, N j (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) → ∀ dir,
        (rewarded d (N j) X (times f X) m k dir:ℝ) ≤ Z X + A*d.Q*
          (m + (∑ i ∈ Finset.range (m-1), lev (ψ j) lam 1 d.n d.G (k i) (k (i+2)) : ℕ)) := by
  obtain ⟨κ, A₀, hκ, hκ1, hA₀, henv⟩ := family_envelope
  have hlc : 0 < log c := log_pos hc
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  let E := 2*A₀+2+(3-log κ)
  have hE : 0 < E := by unfold E; linarith
  refine ⟨E/log c, by positivity, ?_⟩
  intro f g lam hi hf d hd hτ hGn hdc ι S ψ N hS hψ
  have hn1 : (1:ℝ) ≤ d.n := by exact_mod_cast hd.clock.npos
  have h10 := log_nonneg hn1
  have h11 : 0 ≤ log S.card := log_natCast_nonneg _
  choose Z hZi hZ0 hZm hZa using henv hf d hd hτ hGn S ψ N hS hψ
  refine ⟨fun X => (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c,
    (integrable_finsetSum _ fun φ _ => (hZi φ true).add (hZi φ false)).div_const _,
    fun X => div_nonneg (Finset.sum_nonneg fun φ _ =>
      add_nonneg (hZ0 φ true X) (hZ0 φ false X)) hlc.le, ?_, ?_⟩
  · rw [integral_div, integral_finsetSum (f := fun φ X => Z φ true X + Z φ false X) _
      fun φ _ => (hZi φ true).add (hZi φ false), div_le_iff₀ hlc]
    have h1 (φ) : ∫ X, (Z φ true X + Z φ false X) ∂iidLaw (densLaw f) d.n ≤
        E*(1+log d.n+log S.card) := by
      rw [integral_add (hZi φ true) (hZi φ false)]
      have e1 : 2*A₀ ≤ E := by unfold E; linarith
      have e2 : 2 ≤ E := by unfold E; linarith
      have e3 : 2*A₀*(1+log d.n) ≤ E*(1+log d.n) := by gcongr
      have e4 : 2*log S.card ≤ E*log S.card := by gcongr
      linarith [hZm φ true, hZm φ false]
    calc _ ≤ ∑ _ ∈ Finset.range d.Q, E*(1+log d.n+log S.card) := Finset.sum_le_sum fun φ _ => h1 φ
      _ = d.Q*(E*(1+log d.n+log S.card)) := by simp
      _ = _ := by field_simp
  · have hall := ae_all_iff.mpr fun φ => ae_all_iff.mpr fun dir => hZa φ dir
    filter_upwards [hf.reg d.n, hall] with X hR hXZ j hj p hp hψp B hB m k s hs dir
    set S' := ∑ i ∈ Finset.range (m-1), lev (ψ j) lam 1 d.n d.G (k i) (k (i+2))
    have hphase (φ : ℕ) : (rewardedAt d (N j) X (times f X) m k dir φ:ℝ)*log c ≤
        Z φ true X + Z φ false X + (3-log κ)*(m+S') := by
      have h1 := pilot_phase hf hd hτ hc hdc hκ hκ1 hR.mem (hψ j hj) hp hψp (hXZ φ dir j hj) hB s hs
      have h9 : Z φ dir X ≤ Z φ true X + Z φ false X := by
        have := hZ0 φ true X; have := hZ0 φ false X
        cases dir <;> linarith
      linarith
    have hle' : (rewarded d (N j) X (times f X) m k dir:ℝ) ≤
        ∑ φ ∈ Finset.range d.Q, (rewardedAt d (N j) X (times f X) m k dir φ:ℝ) := by
      exact_mod_cast rewarded_le hd.qpos (N j) X _ m k dir
    have hsum : (∑ φ ∈ Finset.range d.Q, (rewardedAt d (N j) X (times f X) m k dir φ:ℝ))*log c ≤
        ∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X) + d.Q*((3-log κ)*(m+S')) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun φ _ => hphase φ).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]; simp
    have h12 : (d.Q:ℝ)*((3-log κ)*(m+S')) ≤ E*d.Q*(m+S') := by
      have : 3-log κ ≤ E := by unfold E; linarith
      calc _ = (3-log κ)*(d.Q*((m:ℝ)+S')) := by ring
        _ ≤ E*(d.Q*((m:ℝ)+S')) := by gcongr
        _ = _ := by ring
    refine hle'.trans ?_
    have e : (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c + E/log c*d.Q*(m+S') =
        (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X) + E*d.Q*(m+S'))/log c := by
      field_simp
    change _ ≤ (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X))/log c + E/log c*d.Q*(m+S')
    rw [e, le_div_iff₀ hlc]
    linarith

/-- **Safe bins of a pilot**: slope of f close to a, and a small mean of ψ. -/
theorem Err.safe {t : ℝ → ℝ} {a : ℝ} {B : Bins} {d : Walker} (he₀ : Err f ψ t) (hD : Dens f g)
    {X : Fin d.n → ℝ} (hB : GridFit t X d.G B)
    (hn : 0 < d.n) (hG : 0 < d.G) (hQ : 0 < d.Q) (ha : a ≠ 0)
    (hσ : d.σ = if 0 < a then 1 else -1) (hh : d.h ≤ |a|/4*(d.n/d.G^2*(d.Q:ℝ)^2)) {l r : ℕ}
    (he : ((l:ℝ)/d.G, (r:ℝ)/d.G) ∈ B) (hs : NearSlope g a ((l:ℝ)/d.G) ((r:ℝ)/d.G))
    (hψ : ∫ x in ((l:ℝ)/d.G)..((r:ℝ)/d.G), ψ x ≤ |a|/32*((r:ℝ)/d.G-(l:ℝ)/d.G)) :
    SafeBin d X l r := by
  intro e hl hr ⟨h1, h2⟩
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hn
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  have hQ' : (0:ℝ) < d.Q := by exact_mod_cast hQ
  have hsign : (SignType.sign a : ℝ) = d.σ := by
    rw [hσ]
    rcases lt_or_gt_of_ne ha with h | h
    · rw [sign_neg h, ite_eq_right h.not_gt]; simp
    · rw [sign_pos h, ite_eq_left h]; simp
  have hσ2 : d.σ*d.σ = 1 := by rw [hσ]; split <;> norm_num
  have b1 : (d.Q:ℝ)/d.G ≤ (e:ℝ)/d.G - (l:ℝ)/d.G := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : (l:ℝ)+d.Q ≤ e := by exact_mod_cast hl
    linarith
  have b2 : (d.Q:ℝ)/d.G ≤ (r:ℝ)/d.G - (e:ℝ)/d.G := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : (e:ℝ)+d.Q ≤ r := by exact_mod_cast hr
    linarith
  have b0 : 0 < (d.Q:ℝ)/d.G := by positivity
  set z := fittedCDF X ((l:ℝ)/d.G) ((r:ℝ)/d.G) ((e:ℝ)/d.G) - leftCDF X ((e:ℝ)/d.G)
  have hv : 0 < d.σ*z := by
    have : 0 < d.n*(d.σ*z) := by linarith
    exact pos_of_mul_pos_right this hn'.le
  have hprod : ((d.Q:ℝ)/d.G)^2 ≤ ((e:ℝ)/d.G-(l:ℝ)/d.G)*((r:ℝ)/d.G-(e:ℝ)/d.G) := by
    rw [pow_two]; exact mul_le_mul b1 b2 b0.le (b0.le.trans b1)
  have hsmall : d.σ*z ≤ |a| * (((e:ℝ)/d.G-(l:ℝ)/d.G)*((r:ℝ)/d.G-(e:ℝ)/d.G))/4 := by
    refine le_of_mul_le_mul_left ?_ hn'
    calc d.n*(d.σ*z) = d.σ*(d.n*z) := by ring
      _ ≤ |a|/4*(d.n/d.G^2*(d.Q:ℝ)^2) := h2.le.trans hh
      _ = d.n*(|a| * ((d.Q:ℝ)/d.G)^2/4) := by ring
      _ ≤ _ := by gcongr
  have hlr := hB.1.proper _ he
  have h3 := he₀.gain_small hD hs hψ hlr.1 (sub_pos.mp (b0.trans_le b1))
    (sub_pos.mp (b0.trans_le b2)) hlr.2.2 hv
    hsmall (by change z = _; rw [hsign, ← mul_assoc, hσ2, one_mul])
  have hrG : e ≤ d.G := by
    have h5 : r ≤ d.G := by exact_mod_cast (div_le_one hG').mp hlr.2.2
    omega
  have h4 := fit_split hB he₀.cont he ⟨e, hrG, rfl⟩ (sub_pos.mp (b0.trans_le b1))
    (sub_pos.mp (b0.trans_le b2))
  linarith

end OracleCount.PilotLower
