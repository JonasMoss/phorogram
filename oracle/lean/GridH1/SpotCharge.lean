module

public import GridH1.SpotChain
public import GridH1.SpotCount

/-! # The number of rewarded points in one interval

As `ChargeBound`, for the knots in the grid cells from a₀ to b₀ and with the levels `locLev`. The
density is only used through a clock that agrees with it on these cells. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {c₁ c₂ : ℝ} {a₀ b₀ : ℕ}

theorem chain_log_sq {n G : ℕ} {D : ℝ} (hD : 1 ≤ D) (hn : 0 < n) (hGn : G ≤ n^2) :
    1 + log (D*√n*((G+1)*(n+1) : ℕ)) ≤ (4+log (4*D))*(1+log n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h5 : D*√(n:ℝ)*((G+1)*(n+1) : ℕ) ≤ 4*D*(n:ℝ)^4 := by
    have h6 : √(n:ℝ) ≤ n := by
      rw [sqrt_le_left (by positivity)]; nlinarith
    have h7 : (((G+1)*(n+1) : ℕ):ℝ) ≤ 4*(n:ℝ)^3 := by
      have : (G:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hGn
      push_cast
      calc _ ≤ (2*(n:ℝ)^2)*(2*n) := by gcongr <;> nlinarith
        _ = _ := by ring
    calc _ ≤ D*n*(4*(n:ℝ)^3) := by gcongr
      _ = _ := by ring
  have h8 := log_le_log (by positivity) h5
  have h9 : log (4*D*(n:ℝ)^4) = log (4*D)+4*log n := by
    rw [log_mul (by positivity) (by positivity), log_pow]; norm_num
  have h10 := log_nonneg hn'
  have h11 : 0 ≤ log (4*D) := log_nonneg (by linarith)
  rw [h9] at h8
  nlinarith [mul_nonneg h11 h10]

/-- The sum over the chains of one phase: a variable of logarithmic mean. -/
theorem spot_envelope (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ κ A : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ d : Walker, d.Good c₁ c₂ →
    ∀ a₀ b₀ : ℕ, b₀ < d.G → 0 < a₀ → Agrees f d.G d.τ a₀ b₀ → d.G ≤ d.n^2 → ∀ K : ℕ,
    32*((d.G:ℝ)*(d.n+1)) ≤ 16^K → ∀ (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool),
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤
        chainTotal (spotStep f g 1 κ d.n d.G K a₀ b₀ (lowerBin d N φ dir)) d.G d.n (times f X) →
        t ≤ Z X := by
  obtain ⟨C, hC, hbin⟩ := lowerBin_mean
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have hC0 : 0 < C := by linarith
  have hc₂' : 0 < c₂ := by linarith
  let C' := C*√(c₂/c₁)
  have hC' : 0 < C' := by positivity
  refine ⟨1/(16*C'+1), 4+log (4*D), by positivity, (div_le_one (by positivity)).mpr (by linarith),
    by have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g hf d hd a₀ b₀ hb₀ ha₀ hτ hGn K hK N φ dir
  have hn := hd.clock.npos
  have hG := hd.clock.gpos
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hn
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  have hKs : (1/16:ℝ)^K*(d.G*(d.n+1)) ≤ 1/32 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hbd := spotStep_bounded (c := 1) (κ := 1/(16*C'+1)) (C := C') (K := K) (a₀ := a₀)
    (τ := d.τ) (bin := lowerBin d N φ dir) hf hn hG hb₀ hC'.le one_pos (by positivity)
    (by
      rw [sqrt_one, mul_one, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith)
    (fun Q R => lowerBin_meas hd.clock.mono N φ dir Q R)
    (fun Q R h1 h2 h3 => by
      have h4 := hd.clock.high Q.1 R.1 h1.le (h3.trans hb₀.le)
      have h5 := hd.clock.low Q.1 R.1 h1.le (h3.trans hb₀.le)
      rw [hτ R.1 (by omega) h3, hτ Q.1 h2 (by omega)] at h4 h5
      have hlen : 0 < gridLen d.G Q.1 R.1 :=
        div_pos (sub_pos.mpr (by exact_mod_cast h1)) hG'
      have e : (d.n:ℝ)/d.G*((R.1:ℝ)-Q.1) = d.n*gridLen d.G Q.1 R.1 := by unfold gridLen; ring
      rw [e] at h4 h5
      have hm : 0 < (d.n:ℝ)*(gridTime f d.G R.1 - gridTime f d.G Q.1) :=
        lt_of_lt_of_le (by positivity) h5
      refine (hbin hd N φ dir Q R h1 (h3.trans hb₀.le)).trans ?_
      rw [massAtom, ENNReal.ofReal_min, ENNReal.ofReal_one]
      refine min_le_min le_rfl (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : √((d.n:ℝ)*(gridTime f d.G R.1 - gridTime f d.G Q.1)) ≤
          √(c₂/c₁)*(√(d.n*c₁)*√(gridLen d.G Q.1 R.1)) := by
        rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
        refine sqrt_le_sqrt (h4.trans (le_of_eq ?_))
        field_simp
      calc _ ≤ C*(√(c₂/c₁)*(√(d.n*c₁)*√(gridLen d.G Q.1 R.1))) := by gcongr
        _ = _ := by ring)
  obtain ⟨Z, h1, h2, h3, h4⟩ := henv d.n hn _ ((d.G+1)*(d.n+1) : ℕ)
    (chainTotal_meas hd.clock.mono hbd)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    ((chainTotal_mean_le hd.clock.mono hbd fun Q _ _ => by
      rw [ite_eq_right (by simp only; omega)]).trans (by rw [ENNReal.ofReal_natCast])) hf
  exact ⟨Z, h1, h2, h3.trans (chain_log_sq hD hn hGn), h4⟩

/-- Consecutive knots of a minimizer in the cells from a₀ to b₀. -/
structure Segment (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (G a₀ b₀ r : ℕ) (k : ℕ → ℕ) : Prop where
  lt : ∀ i < r, k i < k (i+1)
  first : a₀ ≤ k 0
  last : k r ≤ b₀
  merge : ∀ i, i+2 ≤ r → Mergeable f n G (k i, gridCum X G (k i))
    (k (i+1), gridCum X G (k (i+1))) (k (i+2), gridCum X G (k (i+2)))

theorem Segment.mono {n : ℕ} {X : Fin n → ℝ} {G r : ℕ} {k : ℕ → ℕ}
    (s : Segment f X G a₀ b₀ r k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : k i ≤ k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (s.lt j (by omega)).le

/-- The rewarded points of one phase for one minimizer. -/
theorem spot_phase {d : Walker} (hd : d.Good c₁ c₂) (hb₀ : b₀ < d.G) (ha₀ : 0 < a₀)
    (hτ : Agrees f d.G d.τ a₀ b₀) {c κ z : ℝ} (hc : 1 < c) (hdc : d.c = ENNReal.ofReal c)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {N : ℕ → ℕ → Prop} {φ K : ℕ} {dir : Bool} {X : Fin d.n → ℝ}
    (hX : Counted f d.G X)
    (hz : ∀ t : ℝ, ENNReal.ofReal (exp t) ≤ chainTotal
      (spotStep f g 1 κ d.n d.G K a₀ b₀ (lowerBin d N φ dir)) d.G d.n (times f X) → t ≤ z)
    {r : ℕ} {k : ℕ → ℕ} (s : Segment f X d.G a₀ b₀ r k)
    (hs : ∀ i < r, N (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) :
    (rewardedAt d N X (times f X) r k dir φ:ℝ)*log c ≤ z + log (2*((d.G+1)*(d.n+1))) +
      (3-log κ)*(r + (∑ j ∈ Finset.range (r-1), locLev f g 1 d.n d.G K (k j) (k (j+2)) : ℕ)) := by
  have h := spot_chain (c := 1) (g := g) (K := K) (bin := lowerBin d N φ dir) hb₀ ha₀ hκ.le hκ1
    (q := fun i => (k i, gridCum X d.G (k i))) (r := r) s.lt s.first s.last
    (fun i _ => gridCum_le X d.G _) s.merge (times f X)
  dsimp only at h
  set S := ∑ j ∈ Finset.range (r-1), locLev f g 1 d.n d.G K (k j) (k (j+2))
  set A := rewardedAt d N X (times f X) r k dir φ with hA
  have h1 : ∏ j ∈ Finset.range r, lowerBin d N φ dir (k j, gridCum X d.G (k j))
      (k (j+1), gridCum X d.G (k (j+1))) (times f X) = ENNReal.ofReal (c^A) := by
    rw [ENNReal.ofReal_pow (by linarith), ← hdc, hA, rewardedAt, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact lowerBin_spot hd hX hτ N φ dir (s.lt j hj') (s.first.trans (s.mono (by omega) hj'.le))
      ((s.mono (by omega) le_rfl).trans s.last) (hs j hj')
  set W : ℝ := (d.G+1)*(d.n+1) with hW
  have hW0 : 0 < W := by positivity
  rw [h1, ← ENNReal.ofReal_mul (by positivity)] at h
  have hpos : 0 < 1/W*(1/2)*κ^r*(1/16:ℝ)^S*c^A := by positivity
  rw [← exp_log hpos] at h
  have h3 := hz _ h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_pow, log_pow, one_div, one_div, one_div, log_inv, log_inv, log_inv] at h3
  rw [log_mul (by norm_num) hW0.ne']
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  have h6 : (0:ℝ) ≤ S := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left log_sixteen h6
  have h10 : 0 ≤ (-log κ)*S := mul_nonneg hlκ h6
  have h11 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith

/-- **The number of rewarded points in the interval**, for all minimizers at once. -/
theorem spot_rewarded_sq (c c₁ c₂ : ℝ) (hc : 1 < c) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ d : Walker, d.Good c₁ c₂ →
    ∀ a₀ b₀ : ℕ, b₀ < d.G → 0 < a₀ → Agrees f d.G d.τ a₀ b₀ → d.G ≤ d.n^2 → ∀ K : ℕ,
    32*((d.G:ℝ)*(d.n+1)) ≤ 16^K → d.c = ENNReal.ofReal c → ∀ N : ℕ → ℕ → Prop,
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*d.Q*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ r k, Segment f X d.G a₀ b₀ r k →
        (∀ i < r, N (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) → ∀ dir,
        (rewarded d N X (times f X) r k dir:ℝ) ≤ Z X + A*d.Q*
          (r + (∑ j ∈ Finset.range (r-1), locLev f g 1 d.n d.G K (k j) (k (j+2)) : ℕ)) := by
  obtain ⟨κ, A₀, hκ, hκ1, hA₀, henv⟩ := spot_envelope c₁ c₂ hc₁ hc₂
  have hlc : 0 < log c := log_pos hc
  have hlκ : 0 ≤ -log κ := by linarith [log_nonpos hκ.le hκ1]
  let E := 2*A₀+(4+log (4*2))+(3-log κ)
  have hl8 : 0 ≤ log (4*2:ℝ) := log_nonneg (by norm_num)
  have hE : 0 < E := by unfold E; linarith
  refine ⟨E/log c, by positivity, ?_⟩
  intro f g hf d hd a₀ b₀ hb₀ ha₀ hτ hGn K hK hdc N
  have := hf.prob
  have hn1 : (1:ℝ) ≤ d.n := by exact_mod_cast hd.clock.npos
  have h10 := log_nonneg hn1
  set w := log (2*(((d.G:ℝ)+1)*(d.n+1))) with hw
  have hw0 : 0 ≤ w := log_nonneg (by
    have h1 : (1:ℝ) ≤ (d.G:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) d.G]
    nlinarith)
  have hw1 : w ≤ (4+log (4*2))*(1+log d.n) := by
    refine le_trans ?_ (chain_log_sq (D := 2) (by norm_num) hd.clock.npos hGn)
    have h2 : 1 ≤ √(d.n:ℝ) := one_le_sqrt.mpr hn1
    have h3 : w ≤ log (2*√(d.n:ℝ)*((d.G+1)*(d.n+1) : ℕ)) := by
      refine log_le_log (by positivity) ?_
      push_cast
      have h4 : (0:ℝ) ≤ ((d.G:ℝ)+1)*(d.n+1) := by positivity
      nlinarith
    linarith
  choose Z hZi hZ0 hZm hZa using henv hf d hd a₀ b₀ hb₀ ha₀ hτ hGn K hK N
  have hi (φ) : Integrable (fun X => Z φ true X + Z φ false X + w) (iidLaw (densLaw f) d.n) :=
    ((hZi φ true).add (hZi φ false)).add (integrable_const _)
  refine ⟨fun X => (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X + w))/log c,
    (integrable_finsetSum _ fun φ _ => hi φ).div_const _,
    fun X => div_nonneg (Finset.sum_nonneg fun φ _ =>
      add_nonneg (add_nonneg (hZ0 φ true X) (hZ0 φ false X)) hw0) hlc.le, ?_, ?_⟩
  · rw [integral_div, integral_finsetSum _ fun φ _ => hi φ, div_le_iff₀ hlc]
    have h1 (φ) : ∫ X, (Z φ true X + Z φ false X + w) ∂iidLaw (densLaw f) d.n ≤
        E*(1+log d.n) := by
      rw [integral_add (f := fun X => Z φ true X + Z φ false X)
        ((hZi φ true).add (hZi φ false)) (integrable_const _),
        integral_add (hZi φ true) (hZi φ false), integral_const, probReal_univ, one_smul]
      have : 0 ≤ (3-log κ)*(1+log d.n) := mul_nonneg (by linarith) (by linarith)
      unfold E
      linarith [hZm φ true, hZm φ false]
    calc _ ≤ ∑ _ ∈ Finset.range d.Q, E*(1+log d.n) := Finset.sum_le_sum fun φ _ => h1 φ
      _ = d.Q*(E*(1+log d.n)) := by simp
      _ = _ := by field_simp
  · have hall := ae_all_iff.mpr fun φ => ae_all_iff.mpr fun dir => hZa φ dir
    filter_upwards [offTimes_ae hf d.n d.G, hall] with X hR hXZ r k s hs dir
    set S := ∑ j ∈ Finset.range (r-1), locLev f g 1 d.n d.G K (k j) (k (j+2))
    have hphase (φ : ℕ) : (rewardedAt d N X (times f X) r k dir φ:ℝ)*log c ≤
        (Z φ true X + Z φ false X + w) + (3-log κ)*(r+S) := by
      have h1 := spot_phase hd hb₀ ha₀ hτ hc hdc hκ hκ1 (hR.counted hf) (hXZ φ dir) s hs
      have h9 : Z φ dir X ≤ Z φ true X + Z φ false X := by
        have := hZ0 φ true X; have := hZ0 φ false X
        cases dir <;> linarith
      linarith
    have hle' : (rewarded d N X (times f X) r k dir:ℝ) ≤
        ∑ φ ∈ Finset.range d.Q, (rewardedAt d N X (times f X) r k dir φ:ℝ) := by
      exact_mod_cast rewarded_le hd.qpos N X _ r k dir
    have hsum : (∑ φ ∈ Finset.range d.Q, (rewardedAt d N X (times f X) r k dir φ:ℝ))*log c ≤
        ∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X + w) + d.Q*((3-log κ)*(r+S)) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun φ _ => hphase φ).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]; simp
    have h12 : (d.Q:ℝ)*((3-log κ)*(r+S)) ≤ E*d.Q*(r+S) := by
      have : 3-log κ ≤ E := by unfold E; linarith
      calc _ = (3-log κ)*(d.Q*((r:ℝ)+S)) := by ring
        _ ≤ E*(d.Q*((r:ℝ)+S)) := by gcongr
        _ = _ := by ring
    refine hle'.trans ?_
    have e : (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X + w))/log c +
        E/log c*d.Q*(r+S) =
        (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X + w) + E*d.Q*(r+S))/log c := by
      field_simp
    change _ ≤ (∑ φ ∈ Finset.range d.Q, (Z φ true X + Z φ false X + w))/log c +
      E/log c*d.Q*(r+S)
    rw [e, le_div_iff₀ hlc]
    linarith

theorem spot_rewarded (c c₁ c₂ : ℝ) (hc : 1 < c) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ d : Walker, d.Good c₁ c₂ →
    ∀ a₀ b₀ : ℕ, b₀ < d.G → 0 < a₀ → Agrees f d.G d.τ a₀ b₀ → d.G ≤ d.n → ∀ K : ℕ,
    32*((d.G:ℝ)*(d.n+1)) ≤ 16^K → d.c = ENNReal.ofReal c → ∀ N : ℕ → ℕ → Prop,
    ∃ Z : (Fin d.n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) d.n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) d.n ≤ A*d.Q*(1+log d.n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) d.n, ∀ r k, Segment f X d.G a₀ b₀ r k →
        (∀ i < r, N (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) → ∀ dir,
        (rewarded d N X (times f X) r k dir:ℝ) ≤ Z X + A*d.Q*
          (r + (∑ j ∈ Finset.range (r-1), locLev f g 1 d.n d.G K (k j) (k (j+2)) : ℕ)) := by
  obtain ⟨A,hA,h⟩ := spot_rewarded_sq c c₁ c₂ hc hc₁ hc₂
  exact ⟨A,hA,fun hf d hd u v hv hu hτ hn =>
    h hf d hd u v hv hu hτ (hn.trans (Nat.le_self_pow (by decide) _))⟩

end OracleCount.GridH1
