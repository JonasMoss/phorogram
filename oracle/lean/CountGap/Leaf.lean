module

public import CountGap.Cyclic
import PhiFinite.TwinRare
import Mathlib.Tactic

/-! # The factor of one bin

`leaf_small` bounds the exponential moment of `add`, the saving of the best new knot in a bin of
length h, by Kε/h³ plus an error that vanishes with the mesh. Where the bridge changes sign, a new
knot saves about h²/8 times the distance to the nearer end. By the cyclic lemma a sign change is
close to the middle unless an event of small probability happens. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh PhiFinite

/-! ### OneSign path -/

private theorem le_add {δ : ℝ} {W : ℕ → ℝ} {p k q : ℕ} (h1 : p < k) (h2 : k < q) :
    -rem δ W p k q ≤ add δ W p q := by
  refine le_trans (by rw [ite_eq_left h1]) (Finset.le_sup' (fun k => if p < k then -rem δ W p k q
    else 0) (Finset.mem_insert_of_mem (Finset.mem_Ioo.2 ⟨h1, h2⟩)))

private theorem zero_le_add (δ : ℝ) (W : ℕ → ℝ) (p q : ℕ) : 0 ≤ add δ W p q :=
  le_trans (by simp) (Finset.le_sup' (fun k => if p < k then -rem δ W p k q else 0)
    (Finset.mem_insert_self p _))

/-- Without one strict sign, the bridge is small somewhere. -/
private theorem small_knot {n d : ℕ} (hd : 1 ≤ d) {x : ℕ → ℝ} {t : ℝ}
    (hx : ∀ l < n, |x l| ≤ t) (h : ¬ OneSign n d x) :
    ∃ k, d ≤ k ∧ k + d ≤ n ∧ brd n x k ^ 2 ≤ 4*t^2 := by
  by_contra! hc
  have hd2 : d + d ≤ n := by
    by_contra h1
    exact h (.inl fun k _ _ => by omega)
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have havg : |avg n x| ≤ t := by
    rw [avg, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l hl =>
      hx l (Finset.mem_range.1 hl)).trans ?_)
    simp [mul_comm]
  have key : ∀ k, d ≤ k → k + d ≤ n → 0 < brd n x k * brd n x d := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro h1; nlinarith [hc d le_rfl h1, sq_nonneg t]
    | succ k hk ih =>
      intro h1
      have h2 := ih (by omega)
      have h3 := hc k hk (by omega)
      have h4 := hc (k+1) (by omega) h1
      have h5 : (brd n x (k+1) - brd n x k)^2 ≤ 4*t^2 := by
        have h6 := abs_le.1 (hx k (by omega))
        have h7 := abs_le.1 havg
        rw [brd_succ, show 4*t^2 = (2*t)^2 by ring]
        exact sq_le_sq' (by linarith) (by linarith)
      have h6 : 0 < brd n x (k+1) * brd n x k := by nlinarith [sq_nonneg t]
      have h7 : 0 < (brd n x (k+1) * brd n x d) * brd n x k^2 := by
        have := mul_pos h6 h2
        nlinarith
      exact pos_of_mul_pos_left h7 (sq_nonneg _)
  rcases lt_trichotomy (brd n x d) 0 with h0 | h0 | h0
  · refine h (.inr fun k h1 h2 => ?_)
    rw [brd_neg]
    linarith [neg_of_mul_pos_left (key k h1 h2) h0.le]
  · exact absurd (key d le_rfl hd2) (by simp [h0])
  · exact h (.inl fun k h1 h2 => pos_of_mul_pos_left (key k h1 h2) h0.le)

/-- A new knot where the bridge is small. -/
private theorem add_ge {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {p n d k : ℕ} (hd : 1 ≤ d) (h1 : d ≤ k)
    (h2 : k + d ≤ n) {M : ℝ} (hM : brd n (fun l => g (p+l)) k ^ 2 ≤ M) :
    (n*δ)^2*δ*d/8 - 2*M/d ≤ add δ (path δ g) p (p+n) := by
  refine le_trans ?_ (le_add (k := p+k) (by omega) (by omega))
  have hs := stepOf_split (W := path δ g) hδ (show p < p+k by omega) (show p+k < p+n by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1' : (d:ℝ) ≤ k := by exact_mod_cast h1
  have h2' : (k:ℝ) + d ≤ n := by exact_mod_cast h2
  have hn : (0:ℝ) < n := by linarith
  have hk : (0:ℝ) < k := by linarith
  have hnk : (0:ℝ) < n - k := by linarith
  have w1 : wid δ p (p+k) = k*δ := by simp [wid]
  have w2 : wid δ p (p+n) = n*δ := by simp [wid]
  have w3 : wid δ (p+k) (p+n) = (n-k)*δ := by simp [wid]
  have hB : path δ g (p+k) - itp δ (path δ g) p (p+n) (p+k) =
      √δ * brd n (fun l => g (p+l)) k := by
    have e1 := path_right δ g (show p ≤ p+k by omega)
    have e2 := path_right δ g (show p ≤ p+n by omega)
    rw [Nat.add_sub_cancel_left] at e1 e2
    rw [itp, slp, e2, w1, w2, ← sub_sub, e1, brd, avg]
    field_simp
  set B := brd n (fun l => g (p+l)) k
  rw [hB, w1, w2, w3, mul_pow, Real.sq_sqrt hδ.le] at hs
  let r : ℝ := k*(n-k)/n
  have hr : d/2 ≤ r := by
    rw [le_div_iff₀ hn]; nlinarith [mul_nonneg (sub_nonneg.2 h1') (by linarith : (0:ℝ) ≤ n-k-d)]
  have hr0 : 0 < r := by linarith
  have e : -rem δ (path δ g) p (p+k) (p+n) = (n*δ)^2*δ*r/4 - B^2/r := by
    calc _ = _ := by unfold rem bin; ring
      _ = _ := hs
      _ = _ := by simp only [r]; field_simp
  have h3 : B^2/r ≤ 2*M/d := by
    calc B^2/r ≤ M/(d/2) := by gcongr; exact (sq_nonneg _).trans hM
      _ = _ := by field_simp
  have h4 : (n*δ)^2*δ*d/8 ≤ (n*δ)^2*δ*r/4 := by
    have : (n*δ)^2*δ*(d/2) ≤ (n*δ)^2*δ*r := by gcongr
    linarith
  rw [e]; linarith

/-! ### Sums over the distance -/

/-- Summation by parts for a power with exponent z. -/
private theorem pow_split {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (z : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ e, 0 ≤ f e) (hf : ∀ e, z < e → f e = 1) (n : ℕ) :
    r^(min z n) ≤ r^n + ∑ e ∈ Finset.range n, (r^e - r^(e+1)) * f (e+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt z n with h | h
    · rw [min_eq_left h] at ih
      rw [min_eq_left (h.trans n.le_succ), hf (n+1) (by omega)]
      linarith
    · rw [min_eq_right (by omega)]
      have h2 : r^(n+1) ≤ r^n := pow_le_pow_of_le_one h0 h1 n.le_succ
      have h3 : 0 ≤ ∑ e ∈ Finset.range n, (r^e - r^(e+1)) * f (e+1) :=
        Finset.sum_nonneg fun e _ => mul_nonneg
          (sub_nonneg.2 (pow_le_pow_of_le_one h0 h1 e.le_succ)) (hf0 _)
      have := mul_nonneg (sub_nonneg.2 h2) (hf0 (n+1))
      linarith

private theorem pow_sum (r : ℝ) (n : ℕ) :
    n*r^n + ∑ e ∈ Finset.range n, (r^e - r^(e+1)) * (e+1) = ∑ e ∈ Finset.range n, r^e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; push_cast; ring

private theorem geom_le {θ : ℝ} (h : 0 < θ) (n : ℕ) :
    ∑ e ∈ Finset.range n, Real.exp (-θ)^e ≤ 1 + 1/θ := by
  have h1 : Real.exp (-θ) ≤ 1/(1+θ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp θ])
  have h2 : 1/(1+θ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h3 := (Finset.sum_le_sum fun e _ => pow_le_pow_left₀ (Real.exp_pos _).le h1 e).trans
    ((summable_geometric_of_lt_one (by positivity) h2).sum_le_tsum (Finset.range n)
      fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by positivity) h2] at h3
  refine h3.trans_eq ?_
  have : 1 + θ - 1 ≠ 0 := by simpa using h.ne'
  field_simp
  ring

/-! ### The bound for one path and its mean -/

/-- Some increment is large. -/
private def Big (n : ℕ) (t : ℝ) : Set (ℕ → ℝ) := ⋃ l ∈ Finset.range n, {x | t < |x l|}

private theorem big_meas (n : ℕ) (t : ℝ) : MeasurableSet (Big n t) :=
  Finset.measurableSet_biUnion _ fun l _ => measurableSet_lt measurable_const (by fun_prop)

/-- Bound for the exponential: J is the distance below which nothing is claimed. -/
private def bnd (n J : ℕ) (t r : ℝ) (x : ℕ → ℝ) : ℝ :=
  (Big n t).indicator 1 x + {x | OneSign n J x}.indicator 1 x +
    2*(r^n + ∑ e ∈ Finset.range n, (r^e - r^(e+1)) * {x | OneSign n (e+1) x}.indicator 1 x)

private theorem le_bnd {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (g : ℕ → ℝ) (p : ℕ) {n J : ℕ}
    (hn : 0 < n) (hJ : 1 ≤ J) (ht : 8*t^2 ≤ ε*J) :
    Real.exp (-(add δ (path δ g) p (p+n))/(2*ε)) ≤
      bnd n J t (Real.exp (-((n*δ)^2*δ/(16*ε)))) fun l => g (p+l) := by
  classical
  set θ := (n*δ)^2*δ/(16*ε)
  have hθ : 0 < θ := by positivity
  set r := Real.exp (-θ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set x : ℕ → ℝ := fun l => g (p+l)
  have h0 (A : Set (ℕ → ℝ)) : 0 ≤ A.indicator (1 : (ℕ → ℝ) → ℝ) x :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hS : 0 ≤ r^n + ∑ e ∈ Finset.range n,
      (r^e - r^(e+1)) * {x | OneSign n (e+1) x}.indicator (1 : (ℕ → ℝ) → ℝ) x :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun e _ => mul_nonneg
      (sub_nonneg.2 (pow_le_pow_of_le_one hr0 hr1 e.le_succ)) (h0 _))
  have hle1 : Real.exp (-(add δ (path δ g) p (p+n))/(2*ε)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (zero_le_add δ _ _ _)) (by positivity))
  unfold bnd
  by_cases hb : x ∈ Big n t
  · rw [indicator_of_mem hb, Pi.one_apply]; linarith [h0 {x | OneSign n J x}]
  by_cases hc : OneSign n J x
  · rw [indicator_of_mem (s := {x | OneSign n J x}) hc, Pi.one_apply]; linarith [h0 (Big n t)]
  rw [indicator_of_notMem hb, indicator_of_notMem (s := {x | OneSign n J x}) hc]
  -- the largest distance without one strict sign
  have hvac (e : ℕ) (he : n < e) : OneSign n e x := .inl fun k _ _ => by omega
  have hJn : J ≤ n := by by_contra h; exact hc (hvac J (by omega))
  set z := Nat.findGreatest (fun d => ¬ OneSign n d x) n
  have hz1 : ¬ OneSign n z x := Nat.findGreatest_spec (P := fun d => ¬ OneSign n d x) hJn hc
  have hz2 : J ≤ z := Nat.le_findGreatest hJn hc
  have hz3 : z ≤ n := Nat.findGreatest_le n
  have hz4 (e : ℕ) (he : z < e) : OneSign n e x := by
    rcases le_or_gt e n with h | h
    · exact not_not.1 (Nat.findGreatest_is_greatest he h)
    · exact hvac e h
  have hx : ∀ l < n, |x l| ≤ t := by
    simpa [Big] using hb
  obtain ⟨k, h1, h2, h3⟩ := small_knot (hJ.trans hz2) hx hz1
  have h4 := add_ge hδ g (hJ.trans hz2) h1 h2 h3
  have h5 := pow_split hr0 hr1 z (fun e => {x | OneSign n e x}.indicator (1 : (ℕ → ℝ) → ℝ) x)
    (fun e => h0 _) (fun e he => by
      rw [indicator_of_mem (s := {x | OneSign n e x}) (hz4 e he), Pi.one_apply]) n
  rw [min_eq_left hz3] at h5
  have hz : (J:ℝ) ≤ z := by exact_mod_cast hz2
  have hz0 : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have h6 : Real.exp (-(add δ (path δ g) p (p+n))/(2*ε)) ≤ 2 * r^z := by
    have h7 : 2*(4*t^2)/z ≤ ε := by
      rw [div_le_iff₀ hz0]; nlinarith
    have h8 : -(add δ (path δ g) p (p+n))/(2*ε) ≤ 1/2 + z*(-θ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (1/2 + z*(-θ))*(2*ε) = ε - (n*δ)^2*δ*z/8 := by simp only [θ]; field_simp; ring
      rw [this]; linarith
    have h9 : Real.exp (1/2) ≤ 2 := by
      have e1 : Real.exp (1/2)^2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1/2)]
    calc _ ≤ Real.exp (1/2 + z*(-θ)) := Real.exp_le_exp.2 h8
      _ = Real.exp (1/2) * r^z := by rw [Real.exp_add, Real.exp_natCast_mul]
      _ ≤ _ := by gcongr
  linarith

private theorem ind_mean {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    Integrable (A.indicator (1 : (ℕ → ℝ) → ℝ)) gaussLaw ∧
      ∫ x, A.indicator (1 : (ℕ → ℝ) → ℝ) x ∂gaussLaw = gaussLaw.real A :=
  ⟨(integrable_const (1:ℝ)).indicator hA, integral_indicator_one hA⟩

private theorem bnd_mean {n J : ℕ} {t θ : ℝ} (hn : 0 < n) (hJ : 1 ≤ J) (ht : 0 < t) (hθ : 0 < θ) :
    Integrable (bnd n J t (Real.exp (-θ))) gaussLaw ∧ Measurable (bnd n J t (Real.exp (-θ))) ∧
      ∫ x, bnd n J t (Real.exp (-θ)) x ∂gaussLaw ≤
        n*(fourth/t^4) + 4*J/n + 8/n*(1 + 1/θ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set r := Real.exp (-θ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have a1 := ind_mean (big_meas n t)
  have a2 (d : ℕ) := ind_mean (oneSign_measurable n d)
  have a3 : Integrable (fun x => ∑ e ∈ Finset.range n,
      (r^e - r^(e+1)) * {x | OneSign n (e+1) x}.indicator (1 : (ℕ → ℝ) → ℝ) x) gaussLaw :=
    integrable_finsetSum _ fun e _ => (a2 (e+1)).1.const_mul _
  have a4 : Integrable (fun x => 2*(r^n + ∑ e ∈ Finset.range n,
      (r^e - r^(e+1)) * {x | OneSign n (e+1) x}.indicator (1 : (ℕ → ℝ) → ℝ) x)) gaussLaw :=
    ((integrable_const _).add a3).const_mul 2
  have a5 : Integrable (fun x => (Big n t).indicator (1 : (ℕ → ℝ) → ℝ) x +
      {x | OneSign n J x}.indicator 1 x) gaussLaw := a1.1.add (a2 J).1
  refine ⟨a5.add a4, ?_, ?_⟩
  · unfold bnd
    refine ((measurable_one.indicator (big_meas n t)).add
      (measurable_one.indicator (oneSign_measurable n J))).add (measurable_const.mul
        (measurable_const.add (Finset.measurable_sum _ fun e _ =>
          measurable_const.mul (measurable_one.indicator (oneSign_measurable n (e+1))))))
  have e : ∫ x, bnd n J t r x ∂gaussLaw = gaussLaw.real (Big n t) +
      gaussLaw.real {x | OneSign n J x} + 2*(r^n + ∑ e ∈ Finset.range n,
        (r^e - r^(e+1)) * gaussLaw.real {x | OneSign n (e+1) x}) := by
    unfold bnd
    rw [integral_add a5 a4, integral_add a1.1 (a2 J).1, a1.2, (a2 J).2,
      integral_const_mul, integral_add (integrable_const _) a3,
      integral_finsetSum _ fun e _ => (a2 (e+1)).1.const_mul _]
    simp only [integral_const_mul, (a2 _).2, integral_const, probReal_univ, one_smul]
  have b1 : gaussLaw.real (Big n t) ≤ n*(fourth/t^4) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun l _ =>
      step_tail ht l).trans ?_)
    simp
  have b2 : r^n + ∑ e ∈ Finset.range n, (r^e - r^(e+1)) * gaussLaw.real {x | OneSign n (e+1) x} ≤
      4/n*(1 + 1/θ) := by
    calc _ ≤ 4/n*(n*r^n) + ∑ e ∈ Finset.range n, (r^e - r^(e+1)) * (4*(e+1:ℕ)/n) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            (oneSign_prob hn (by omega)) (sub_nonneg.2 (pow_le_pow_of_le_one hr0 hr1 e.le_succ)))
          have : 4/n*(n*r^n) = 4*r^n := by field_simp
          linarith [pow_nonneg hr0 n]
      _ = 4/n * ∑ e ∈ Finset.range n, r^e := by
          rw [← pow_sum, mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun e _ => by push_cast; ring
      _ ≤ _ := by gcongr; exact geom_le hθ n
  rw [e]
  have b3 := oneSign_prob hn hJ
  have b4 : 8/n*(1 + 1/θ) = 2*(4/n*(1 + 1/θ)) := by ring
  linarith

/-! ### The main bound -/

/-- **The factor of one bin.** The exponential moment of the best new knot in a bin of length h is
at most Kε/h³, up to an error that vanishes with the mesh, uniformly for h ≤ L. -/
theorem leaf_small : ∃ K : ℝ, 0 < K ∧ ∀ ε L ρ : ℝ, 0 < ε → 0 < L → 0 < ρ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ p q : ℕ, p < q → wid δ p q ≤ L →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(add δ (path δ x) p q)/(2*ε))) ∂gaussLaw ≤
        ENNReal.ofReal (K*ε/(wid δ p q)^3 + ρ) := by
  refine ⟨128, by norm_num, fun ε L ρ hε hL hρ => ?_⟩
  have hf := fourth_nonneg
  let c := ρ/16
  have hc : 0 < c := by positivity
  let C := 64*fourth/(ε*c)^2 + 12
  have hC : 0 < C := by positivity
  refine ⟨128*ε*ρ/(2*C*L^2), by positivity, fun δ hδ hδ₀ p q hpq hw => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hpq
  rw [add_assoc] at hpq hw ⊢
  set m := n+1
  have hm : 0 < m := n.succ_pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hwid : wid δ p (p+m) = m*δ := by simp [wid]
  rw [hwid] at hw ⊢
  have hh : 0 < m*δ := by positivity
  rcases le_or_gt ((m*δ)^3) (128*ε) with h3 | h3
  · -- short bins
    calc _ ≤ ∫⁻ _x : ℕ → ℝ, 1 ∂gaussLaw := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (zero_le_add δ _ _ _)) (by positivity)
      _ = 1 := by simp
      _ ≤ _ := by
          rw [ENNReal.one_le_ofReal]
          have : 1 ≤ 128*ε/(m*δ)^3 := (one_le_div (by positivity)).2 h3
          linarith
  have hlarge : C/m ≤ ρ/2 := by
    have h4 : 128*ε ≤ m*δ*L^2 := h3.le.trans (by
      calc (m*δ)^3 = m*δ*(m*δ)^2 := by ring
        _ ≤ _ := by gcongr)
    have h5 : δ*(2*C*L^2) ≤ 128*ε*ρ := (le_div_iff₀ (by positivity)).1 hδ₀
    rw [div_le_iff₀ hm']
    have h6 : (C*2)*(δ*L^2) ≤ (ρ*m)*(δ*L^2) := by nlinarith
    linarith [le_of_mul_le_mul_right h6 (by positivity)]
  let J := ⌈c*m⌉₊
  have hJ1 : c*m ≤ J := Nat.le_ceil _
  have hJ2 : (J:ℝ) ≤ c*m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJ : 1 ≤ J := Nat.ceil_pos.2 (by positivity)
  let t := √(ε*c*m/8)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t^2 = ε*c*m/8 := Real.sq_sqrt (by positivity)
  have ht4 : t^4 = (ε*c*m/8)^2 := by rw [← ht2]; ring
  set θ := (m*δ)^2*δ/(16*ε)
  have hθ : 0 < θ := by positivity
  obtain ⟨i1, i2, i3⟩ := bnd_mean hm hJ ht hθ
  have hpt (x : ℕ → ℝ) := le_bnd (t := t) hε hδ x p hm hJ (by rw [ht2]; nlinarith)
  have hcomp := comp_moment (add_right_injective p) i2 i1
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (bnd m J t (Real.exp (-θ)) fun l => x (p+l)) ∂gaussLaw :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x, bnd m J t (Real.exp (-θ)) x ∂gaussLaw) := by
        rw [← hcomp.2]
        exact (ofReal_integral_eq_lintegral_ofReal hcomp.1
          (ae_of_all _ fun x => (Real.exp_pos _).le.trans (hpt x))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (i3.trans ?_)
  have e1 : m*(fourth/t^4) = 64*fourth/(ε*c)^2/m := by rw [ht4]; field_simp; norm_num
  have e2 : 8/m*(1 + 1/θ) = 8/m + 128*ε/(m*δ)^3 := by simp only [θ]; field_simp; ring
  have e3 : 4*J/m ≤ ρ/4 + 4/m := by
    calc 4*J/m ≤ 4*(c*m+1)/m := by gcongr
      _ = _ := by simp only [c]; field_simp; ring
  have e4 : C/m = 64*fourth/(ε*c)^2/m + 12/m := by simp only [C]; rw [add_div]
  have e5 : (12:ℝ)/m = 8/m + 4/m := by ring
  rw [e1, e2]
  linarith

end OracleCount.CountGap
