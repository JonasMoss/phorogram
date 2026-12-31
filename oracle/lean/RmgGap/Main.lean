import RmgGap.Rates
import HistogramAIC.LikelihoodSnap
import HistogramAIC.LikelihoodPrice

/-! # The RMG penalty is much larger than the perfect correction

Take n points with density 1/2 + x, cuts at observations, bins of width at least 1/n and exact
likelihood fits. Up to the count with the least leading loss, the perfect correction is o(p) with
p the RMG penalty. -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot HistogramAIC.LikelihoodPilot.Search
  HistogramAIC.LikelihoodPilot.Search.Mean HistogramAIC.LikelihoodPilot.Search.Mean.Grid
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad.Growth
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

/-- The penalty of Rozenholc, Mildenberger and Gather for k bins, for the total likelihood. -/
def rmg (n k : ℕ) : ℝ :=
  log ((n-1).choose (k-1)) + ((k-1 : ℕ) : ℝ) + log k^(5/2:ℝ)

/-- The best fit with k bins gains at least as much in the mean as the best grid of k bins. -/
theorem train_mean {c : ℝ} (hc : 0 < c) (M : ℝ) : ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ j : ℕ, c*scale n ≤ (j+1:ℕ) → ((j+1:ℕ):ℝ) ≤ M*scale n →
      -(n*biasConst/((j+1:ℕ):ℝ)^2*(1+9/((j+1:ℕ):ℝ)^2)) - root n ≤ ∫ X, train j X ∂iid n := by
  filter_upwards [snap, (tendsto_add_atTop_nat 1).eventually (window (M := M) hc)] with m h hw
  intro n j hl hu
  obtain ⟨hn, hf, hw⟩ := hw
  obtain ⟨hj, hd⟩ := hw j hl hu
  obtain ⟨L, R, ho⟩ := exists_optimal j
  have he := h j L R ho.toOk fun i => hd.trans (ho.bounds i).1
  have hi : Integrable (moves L R) (iid n) := integrable_finsetSum _ fun i _ =>
    benefit_int _ _ _ _ _
  rw [integral_add (ho.base_mean n).1 hi, (ho.base_mean n).2] at he
  have h1 : 0 ≤ ∫ X, moves L R X ∂iid n := integral_nonneg fun X =>
    Finset.sum_nonneg fun i _ => (le_max_right _ _).trans (le_max_left _ _)
  have h2 := mul_le_mul_of_nonneg_left (optimal_upper ho hj) (Nat.cast_nonneg (α := ℝ) n)
  have e : (n:ℝ)*(biasConst/((j+1:ℕ):ℝ)^2*(1+9/((j+1:ℕ):ℝ)^2)) =
    n*biasConst/((j+1:ℕ):ℝ)^2*(1+9/((j+1:ℕ):ℝ)^2) := by ring
  rw [e] at h2
  have h3 : 0 ≤ root n := by unfold root; positivity
  linarith

variable {n : ℕ} [NeZero n]

theorem gap_ceiling (j : ℕ) {X : Sample n} (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    train j X ≤ n*H n ∧ gap j X ≤ 2*(n*H n) := by
  have h1 := (abs_le.mp (train_bound j fun i => Ioo_subset_Ioc_self (hx i))).2
  have h2 := mul_le_mul_of_nonneg_left (loss_ceiling j X) (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨h1, ?_⟩
  unfold gap; linarith

/-- The mean of the gap for one sample size. -/
theorem gap_row {j : ℕ} {W e u p₁ p₂ : ℝ} (hs : Sizes n) (hu : 0 ≤ u) (he : 0 ≤ e)
    {E F : Set (Sample n)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (pE : (iid n).real (E ∪ missing n j) ≤ p₁) (pF : (iid n).real F ≤ p₂)
    (hr : 0 ≤ rest n j W) (hc : 0 ≤ crude n W)
    (good : ∀ X ∉ E, X ∉ F → Valid (mle n j X) X →
      gap j X + u*(train j X + n*biasConst/((j+1:ℕ):ℝ)^2) ≤ (j+1:ℕ)*e + (1+u)*rest n j W)
    (bad : ∀ X ∉ E, Valid (mle n j X) X →
      train j X ≤ (j+1:ℕ)*crude n W ∧ gap j X ≤ (j+1:ℕ)*crude n W) :
    perfect n j + u*(∫ X, train j X ∂iid n + n*biasConst/((j+1:ℕ):ℝ)^2) ≤
      (j+1:ℕ)*e + (1+u)*rest n j W +
      (1+u)*((j+1:ℕ)*crude n W + n*biasConst/((j+1:ℕ):ℝ)^2)*p₂ +
      (1+u)*(2*(n*H n) + n*biasConst/((j+1:ℕ):ℝ)^2)*p₁ := by
  set N := n*biasConst/((j+1:ℕ):ℝ)^2
  have hB := biasConst_bounds.1
  have hN : 0 ≤ N := by positivity
  have hH : 0 ≤ (n:ℝ)*H n := by
    have := hs.logLarge
    unfold H; have := hs.pos; positivity
  set A := (j+1:ℕ)*e + (1+u)*rest n j W
  have hA : 0 ≤ A := by positivity
  set B₂ := (1+u)*((j+1:ℕ)*crude n W + N)
  set B₁ := (1+u)*(2*(n*H n) + N)
  have hB₂ : 0 ≤ B₂ := by positivity
  have hB₁ : 0 ≤ B₁ := by positivity
  have mM : MeasurableSet (missing n j) := (meas_available n j).compl
  have mU := hE.union mM
  have i1 : Integrable (F.indicator fun _ => B₂) (iid n) := (integrable_const _).indicator hF
  have i2 : Integrable ((E ∪ missing n j).indicator fun _ => B₁) (iid n) :=
    (integrable_const _).indicator mU
  have i3 : Integrable (fun X => gap j X + u*(train j X + N)) (iid n) :=
    (gap_int j).add (((train_int j).add (integrable_const N)).const_mul u)
  have key : ∀ᵐ X ∂iid n, gap j X + u*(train j X + N) ≤
      A + F.indicator (fun _ => B₂) X + (E ∪ missing n j).indicator (fun _ => B₁) X := by
    filter_upwards [regular_ae n] with X hX
    have n1 : 0 ≤ F.indicator (fun _ => B₂) X := indicator_nonneg (fun _ _ => hB₂) _
    have n2 : 0 ≤ (E ∪ missing n j).indicator (fun _ => B₁) X :=
      indicator_nonneg (fun _ _ => hB₁) _
    by_cases h1 : X ∈ E ∪ missing n j
    · rw [indicator_of_mem h1]
      obtain ⟨g1, g2⟩ := gap_ceiling j hX.inside
      have g3 := mul_le_mul_of_nonneg_left (show train j X + N ≤ 2*(n*H n) + N by linarith) hu
      have : gap j X + u*(train j X + N) ≤ B₁ := by simp only [B₁]; linarith
      linarith
    rw [mem_union, not_or] at h1
    have hv : Valid (mle n j X) X := by
      by_contra h; exact h1.2 h
    by_cases h2 : X ∈ F
    · rw [indicator_of_mem h2]
      obtain ⟨g1, g2⟩ := bad X h1.1 hv
      have g3 := mul_le_mul_of_nonneg_left (show train j X + N ≤ (j+1:ℕ)*crude n W + N by
        linarith) hu
      have : gap j X + u*(train j X + N) ≤ B₂ := by simp only [B₂]; linarith
      linarith
    · have := good X h1.1 h2 hv
      linarith
  have h := integral_mono_ae i3 (((integrable_const A).add i1).add i2) key
  have e1 : ∫ X, gap j X + u*(train j X + N) ∂iid n =
      perfect n j + u*(∫ X, train j X ∂iid n + N) := by
    have i4 : Integrable (fun X => u*(train j X + N)) (iid n) :=
      ((train_int j).add (integrable_const N)).const_mul u
    rw [integral_add (gap_int j) i4, integral_const_mul]
    have : ∫ X, train j X + N ∂iid n = ∫ X, train j X ∂iid n + N := by
      rw [integral_add (train_int j) (integrable_const N)]; simp
    rw [this]; rfl
  have e2 : ∫ X, A + F.indicator (fun _ => B₂) X + (E ∪ missing n j).indicator (fun _ => B₁) X
      ∂iid n = A + (iid n).real F*B₂ + (iid n).real (E ∪ missing n j)*B₁ := by
    have i0 : Integrable (fun X => A + F.indicator (fun _ => B₂) X) (iid n) :=
      (integrable_const A).add i1
    rw [integral_add i0 i2, integral_add (integrable_const A) i1,
      integral_indicator_const _ hF, integral_indicator_const _ mU]
    simp
  change ∫ X, gap j X + u*(train j X + N) ∂iid n ≤ ∫ X, A + F.indicator (fun _ => B₂) X +
    (E ∪ missing n j).indicator (fun _ => B₁) X ∂iid n at h
  rw [e1, e2] at h
  have p1 := mul_le_mul_of_nonneg_right pF hB₂
  have p2 := mul_le_mul_of_nonneg_right pE hB₁
  linarith

omit [NeZero n] in
/-- The RMG penalty for k bins is at least a quarter of k x. -/
theorem rmg_lower {M : ℝ} (hM : 0 < M) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
    (k:ℝ) ≤ M*scale n → (k:ℝ)*Pair.center n ≤ 4*rmg n k := by
  have v : Bound (fun n => (2*M*scale n)*(exp (Pair.center n/2)*(n:ℝ)⁻¹)) (-(1/3)) 0 := by
    have r : Bound (fun n => exp (Pair.center n/2)*(n:ℝ)⁻¹) (-(2/3)) 0 := by
      refine (monoBound (-(2/3)) 0).rewrite ?_
      filter_upwards [Growth.pos] with n hn
      simp only [mon, rpow_zero, mul_one]
      rw [show (-(2/3):ℝ) = 1/3 + (-1) by norm_num, rpow_add hn.1, rpow_neg_one,
        rpow_def_of_pos hn.1]
      congr 2; unfold Pair.center; ring
    exact ((scale_bound.scale (2*M)).mul r).fit (by norm_num)
  filter_upwards [sizes, sublinear hM (show (0:ℝ) < 1/2 by norm_num),
    (v.vanish (by norm_num)).eventually (ge_mem_nhds zero_lt_one)] with n hs h1 h2 k hk hkM
  have hn := hs.pos
  have hx : 0 < Pair.center n := by have := hs.logLarge; unfold Pair.center; linarith
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkn : 2*k ≤ n := by
    have : 2*(k:ℝ) ≤ n := by linarith
    exact_mod_cast this
  set r := k-1 with hr
  have hr1 : 1 ≤ r := by omega
  have hrk : (r:ℝ) = k-1 := by rw [hr, Nat.cast_sub (by omega)]; simp
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
  have ch := Nat.pow_le_choose (α := ℝ) r (n-1)
  have low : (exp (Pair.center n/2))^r ≤ ((n-1).choose r:ℝ) := by
    refine le_trans ?_ ch
    rw [le_div_iff₀ (by positivity)]
    have f1 : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
    refine (mul_le_mul_of_nonneg_left f1 (by positivity)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ r
    have f2 : ((n-1+1-r:ℕ):ℝ) = n - r := by
      rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega)]
    rw [f2]
    have f3 : exp (Pair.center n/2)*(2*M*scale n) ≤ n := by
      field_simp at h2; linarith
    have f4 : (r:ℝ) ≤ M*scale n := by linarith
    have f5 := mul_le_mul_of_nonneg_left f4 (exp_pos (Pair.center n/2)).le
    have f6 : (2:ℝ)*k ≤ n := by exact_mod_cast hkn
    linarith
  have hlog := log_le_log (by positivity) low
  rw [log_pow, log_exp] at hlog
  have : 0 ≤ log (k:ℝ)^(5/2:ℝ) := rpow_nonneg (log_natCast_nonneg _) _
  unfold rmg
  rw [← hr]
  nlinarith

omit [NeZero n] in
/-- The sum of all error terms, in real variables. -/
theorem collect {k x d c L n u w U h t C N s S I p Q δ : ℝ} (hk0 : 0 < k) (hx : 0 < x) (hd : 0 < d)
    (hc : 0 < c) (hL : 0 < L) (hn : 0 < n) (hu : 0 ≤ u) (hw : 0 ≤ w) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hN : 0 ≤ N) (hs : 0 ≤ s) (hsS : s ≤ S) (dk : c*d ≤ k)
    (hNk : N/k^3 ≤ x*(c^3)⁻¹)
    (row : p + u*(I + N/k^2) ≤ k*(δ*x) + (1+u)*(k*Q + w*U + s*(k*x + N/k^2)) +
      (1+u)*(k*U + N/k^2)*(4/L^4) + (1+u)*(2*(n*h) + N/k^2)*(C/n))
    (mean : -(N/k^2*(1+9/k^2)) - t ≤ I) :
    p ≤ k*x*δ + k*x*((1+u)*(Q*x⁻¹ + w*U*((c⁻¹*d⁻¹)*x⁻¹) + S*(1+(c^3)⁻¹)) +
      (1+u)*((4*U*x⁻¹ + 4*(c^3)⁻¹)*(L^4)⁻¹) +
      (1+u)*(C*(2*h*((c⁻¹*d⁻¹)*x⁻¹) + (c^3)⁻¹*n⁻¹)) +
      (1+u)*(9*(c^3)⁻¹*(c⁻¹*d⁻¹)^2 + t*((c⁻¹*d⁻¹)*x⁻¹))) := by
  have hNk4 : N/k^2 ≤ k*(x*(c^3)⁻¹) := by
    have : N/k^2 = k*(N/k^3) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hNk hk0.le
  have hNk0 : 0 ≤ N/k^2 := by positivity
  have hS := hs.trans hsS
  generalize N/k^2 = P at *
  have ha : 0 < c⁻¹*d⁻¹ := by positivity
  have hak : 1 ≤ k*(c⁻¹*d⁻¹) := by
    have : c*d*(c⁻¹*d⁻¹) = 1 := by field_simp
    calc 1 = c*d*(c⁻¹*d⁻¹) := this.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right dk ha.le
  generalize c⁻¹*d⁻¹ = a at *
  have hq : 0 < (c^3)⁻¹ := by positivity
  generalize (c^3)⁻¹ = q at *
  have up : ∀ z : ℝ, 0 ≤ z → z ≤ k*x*(z*(a*x⁻¹)) := fun z hz => by
    have : k*x*(z*(a*x⁻¹)) = z*(k*a) := by field_simp
    rw [this]; exact le_mul_of_one_le_right hz hak
  have k1 : 0 ≤ 1+u := by linarith
  have e1 : k*Q + w*U + s*(k*x + P) ≤ k*x*(Q*x⁻¹ + w*U*(a*x⁻¹) + S*(1+q)) := by
    have h1 := up (w*U) (by positivity)
    have h2 : s*(k*x + P) ≤ S*(k*x*(1+q)) := by
      refine mul_le_mul hsS ?_ (by positivity) hS
      linarith
    have h3 : k*Q = k*x*(Q*x⁻¹) := by field_simp
    linarith
  have e2 : (k*U + P)*(4/L^4) ≤ k*x*((4*U*x⁻¹ + 4*q)*(L^4)⁻¹) := by
    calc _ ≤ (k*U + k*(x*q))*(4/L^4) := by gcongr
      _ = _ := by field_simp
  have e3 : (2*(n*h) + P)*(C/n) ≤ k*x*(C*(2*h*(a*x⁻¹) + q*n⁻¹)) := by
    have h1 := mul_le_mul_of_nonneg_left (up (2*h) (by positivity)) hC
    calc _ ≤ (2*(n*h) + k*(x*q))*(C/n) := by gcongr
      _ = C*(2*h) + C*(k*x*(q*n⁻¹)) := by field_simp
      _ ≤ C*(k*x*(2*h*(a*x⁻¹))) + C*(k*x*(q*n⁻¹)) := by linarith
      _ = _ := by ring
  have h9 : 0 ≤ P*(9/k^2) := by positivity
  have e4 : P*(9/k^2) + t ≤ k*x*(9*q*a^2 + t*(a*x⁻¹)) := by
    have h1 := up t ht
    have h2 : 9/k^2 ≤ 9*a^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul hak hak zero_le_one (by positivity)]
    calc _ ≤ k*(x*q)*(9*a^2) + k*x*(t*(a*x⁻¹)) := by gcongr
      _ = _ := by ring
  have f4 : -(u*(I + P)) ≤ (1+u)*(P*(9/k^2) + t) := by
    have h1 : -(P*(9/k^2) + t) ≤ I + P := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hu
    linarith
  have f1 := mul_le_mul_of_nonneg_left e1 k1
  have f2 := mul_le_mul_of_nonneg_left e2 k1
  have f3 := mul_le_mul_of_nonneg_left e3 k1
  have f5 := mul_le_mul_of_nonneg_left e4 k1
  linarith

/-- The bound for one sample size, given all events and error terms. -/
theorem fixed_row {j : ℕ} {c M V W ρ C₀ δ : ℝ} {E F : Set (Sample n)} (hc : 0 < c)
    (hM3 : M^3 = 2*biasConst) (hV : 1 ≤ V) (hVc : 4 ≤ V*c) (hVW : 20000*V ≤ W)
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hs : Sizes n) (tm : Tame n W) (two : 2 ≤ c*scale n)
    (sub : M*scale n ≤ ρ*n)
    (sl : 24*(M*scale n*longWidth n) + Strip.radius n W^2 ≤ 1/2)
    (gV : Pair.Geometry n (Pair.joins n) (Pair.cell n V))
    (gW : Pair.Geometry n (Pair.joins n) (Pair.cell n W))
    (mE : MeasurableSet E) (mF : MeasurableSet F)
    (pE : (iid n).real E ≤ 1/(n:ℝ)^4) (pF : (iid n).real F ≤ 4/(log n)^4)
    (cE : ∀ X ∉ E, Calm n X) (gF : ∀ X ∉ E, X ∉ F → Good n W X)
    (p3 : (j:ℝ) ≤ ρ*n → (iid n).real (missing n j) ≤ C₀/n)
    (p2 : -(n*biasConst/((j+1:ℕ):ℝ)^2*(1+9/((j+1:ℕ):ℝ)^2)) - root n ≤ ∫ X, train j X ∂iid n)
    (hj : c*scale n ≤ (j+1:ℕ)) (hu : ((j+1:ℕ):ℝ) ≤ M*scale n) :
    perfect n j ≤ ((j+1:ℕ):ℝ)*Pair.center n*δ +
      ((j+1:ℕ):ℝ)*Pair.center n*total n W δ c M (C₀+1) := by
  have hn := hs.pos
  have hB := biasConst_bounds
  have hL := hs.logLarge
  have hL0 : 0 < log n := by linarith
  have hx : 0 < Pair.center n := by unfold Pair.center; linarith
  have hd : 0 < scale n := by unfold scale root factor; positivity
  set k := ((j+1:ℕ):ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; positivity
  have cube : Pair.center n*scale n^3 = n := by
    have h1 : 1 < n := by exact_mod_cast hs.sample
    have h2 := Pair.cell_cube h1 1
    unfold Pair.cell at h2
    rw [one_div, inv_pow, one_pow, one_mul, ← div_eq_mul_inv, div_eq_iff (by positivity)] at h2
    exact h2.symm
  have hk3 : Pair.center n*k^3 ≤ 2*(n*biasConst) := by
    have := pow_le_pow_left₀ hk0.le hu 3
    calc _ ≤ Pair.center n*(M*scale n)^3 := mul_le_mul_of_nonneg_left this hx.le
      _ = M^3*(Pair.center n*scale n^3) := by ring
      _ = _ := by rw [hM3, cube]; ring
  have lw0 : 0 ≤ longWidth n := by unfold longWidth Pair.cell; positivity
  have sle : slack n j W ≤ 24*(M*scale n*longWidth n) + Strip.radius n W^2 := by
    have := mul_le_mul_of_nonneg_right hu lw0
    unfold slack
    rw [← hk]
    linarith
  have hq : slack n j W ≤ 1/2 := sle.trans sl
  have caps : ∀ X, Calm n X → Valid (mle n j X) X → ∀ i, cap X (pathCap n W)
      (left (mle n j X) X i) (right (mle n j X) X i) := fun X g hv i => by
    have := Bisect.scan_window_cap hV hVc hVW hs gV ⟨gW, g.regular, g.scan⟩ hv two hj i
    unfold Segment.cap at this ⊢
    unfold pathCap
    omega
  let u := weight n δ
  have eu : u = loud n^2/(3*(δ*Pair.center n)*Pair.center n) := rfl
  have hu0 : 0 ≤ u := by rw [eu]; positivity
  have rad0 : 0 ≤ Strip.radius n W := by
    have : 0 ≤ scanLevel n := by linarith [hs.level.1]
    unfold Strip.radius Broad.span error; positivity
  have cr := crude_ge hs rad0
  have cr0 : 0 ≤ crude n W := cr.1.trans cr.2
  have few0 : 0 ≤ few n := by unfold few; positivity
  have ll : 0 ≤ log (log n) := log_nonneg (by linarith)
  have q0 : 0 ≤ quiet n := by
    have := swell_one tm
    have := double_nonneg this
    have : 0 ≤ tide n := rpow_nonneg hL0.le _
    unfold quiet; linarith
  have sl0 : 0 ≤ slack n j W := by unfold slack; positivity
  have hr0 : 0 ≤ rest n j W := by
    have := hB.1
    unfold rest; positivity
  have pU : (iid n).real (E ∪ missing n j) ≤ (C₀+1)/n := by
    have h1 : (j:ℝ) ≤ ρ*n := by
      have : (j:ℝ) ≤ k := by rw [hk]; push_cast; linarith
      exact this.trans (hu.trans sub)
    have h2 := p3 h1
    have h3 : 1/(n:ℝ)^4 ≤ 1/n := one_div_le_one_div_of_le hn
      (le_self_pow₀ hs.sample.le (by norm_num))
    refine (measureReal_union_le _ _).trans ?_
    rw [add_div]; linarith
  have row := gap_row (j := j) (W := W) (e := δ*Pair.center n) (u := u) hs hu0 (by positivity)
    mE mF pU pF hr0 cr0
    (fun X hE hF hv => good_trade (gF X hE hF) tm hv (caps X (cE X hE) hv) hq hk3 (by positivity))
    (fun X hE hv => fit_crude (cE X hE) hs hv (caps X (cE X hE) hv))
  have mean := p2
  have hN0 : 0 ≤ (n:ℝ)*biasConst := by have := hB.1; positivity
  have dk : c*scale n ≤ k := hj
  have hNk : (n:ℝ)*biasConst/k^3 ≤ Pair.center n*(c^3)⁻¹ := by
    have h1 := pow_le_pow_left₀ (by positivity) dk 3
    rw [div_le_iff₀ (by positivity)]
    have h2 : (n:ℝ)*biasConst ≤ Pair.center n*scale n^3 := by rw [cube]; nlinarith [hB.2]
    calc (n:ℝ)*biasConst ≤ Pair.center n*(c^3)⁻¹*(c*scale n)^3 := by
          rw [mul_pow]; field_simp; exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine collect (I := ∫ X, train j X ∂iid n) (s := slack n j W) hk0 hx hd hc hL0 hn hu0
    (show 0 ≤ 4*few n + 2 by linarith) cr0 (show 0 ≤ H n by unfold H; linarith)
    (show 0 ≤ root n by unfold root; positivity) (show 0 ≤ C₀+1 by linarith) hN0 sl0 sle dk hNk
    ?_ mean
  refine row.trans (le_of_eq ?_)
  unfold rest
  rfl

/-- **The RMG penalty is much larger than the perfect correction near the best count.** Take n
independent points with density 1/2 + x, cuts at observations, bins of width at least 1/n and exact
likelihood fits. Let d = (n/((2/3) log n))^(1/3) be the scale of the count and
u₀ = (2B)^(1/3), where B/k² is the leading term of the least bias of k bins. At k = u₀ d one more
bin saves (2/3) log n of the total bias, which is what a bin around an isolated observation gains.
For every c > 0 the perfect correction C(k) is positive and at most ε
times the RMG penalty for all large n, uniformly in c d ≤ k ≤ u₀ d. Here k = j+1. -/
theorem rmg_exceeds {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ j : ℕ, c*scale n ≤ (j+1:ℕ) → ((j+1:ℕ):ℝ) ≤ (2*biasConst)^(1/3:ℝ)*scale n →
      0 < perfect n j ∧ perfect n j ≤ ε*rmg n (j+1) := by
  let M := (2*biasConst)^(1/3:ℝ)
  have hB := biasConst_bounds
  have hM : 0 < M := rpow_pos_of_pos (by linarith) _
  have hM3 : M^3 = 2*biasConst := by
    simp only [M]
    rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  let V := max 1 (4/c)
  have hV : 1 ≤ V := le_max_left _ _
  have hVc : 4 ≤ V*c := by
    have := le_max_right 1 (4/c)
    rw [div_le_iff₀ hc] at this
    exact this
  let W := 20000*V
  have hW : 1 ≤ W := by simp only [W]; linarith
  obtain ⟨ρ, C₀, hρ, hC₀, hmiss⟩ := missing_rate
  let δ := ε/8
  have hδ : 0 < δ := by positivity
  have T := total_zero hW δ c M (C₀+1)
  have pull := tendsto_add_atTop_nat 1
  have big : ∀ᶠ n : ℕ in atTop, Sizes n ∧ Tame n W ∧ 2 ≤ c*scale n ∧ M*scale n ≤ ρ*n ∧
      24*(M*scale n*longWidth n) + Strip.radius n W^2 ≤ 1/2 ∧ total n W δ c M (C₀+1) ≤ δ ∧
      Pair.Geometry n (Pair.joins n) (Pair.cell n V) ∧
      Pair.Geometry n (Pair.joins n) (Pair.cell n W) ∧
      ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ M*scale n → (k:ℝ)*Pair.center n ≤ 4*rmg n k := by
    filter_upwards [sizes, tame hW, Pair.scale_top.eventually_ge_atTop (2/c), sublinear hM hρ,
      ((slack_rate hW M).vanish (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by
        norm_num)), T.eventually (ge_mem_nhds hδ), Pair.geometry hV, Pair.geometry hW,
      rmg_lower hM] with n h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, by rw [div_le_iff₀ hc] at h3; linarith, h4, h5, h6, h7, h8, h9⟩
  filter_upwards [perfect_equivalence hc hM zero_lt_one, train_mean hc M, hmiss,
    pull.eventually big, pull.eventually (good_event hW)] with m p1 p2 p3 p4 p5
  intro n j hj hu
  obtain ⟨hs, tm, two, sub, sl, tot, gV, gW, rl⟩ := p4
  obtain ⟨E, F, mE, mF, pE, pF, cE, gF⟩ := p5
  refine ⟨(p1 j hj hu).1, ?_⟩
  have fin := fixed_row hc hM3 hV hVc (le_refl (20000*V)) hC₀ hδ hs tm two sub sl gV gW mE mF pE pF
    cE gF (p3 j) (p2 j hj hu) hj hu
  have hx : 0 < Pair.center n := by have := hs.logLarge; unfold Pair.center; linarith
  have hk0 : (0:ℝ) < (j+1:ℕ) := by positivity
  have g1 := mul_le_mul_of_nonneg_left tot (mul_nonneg hk0.le hx.le)
  have g2 := rl (j+1) (by
    have : (2:ℝ) ≤ (j+1:ℕ) := two.trans hj
    exact_mod_cast this) hu
  have g3 : perfect n j ≤ ((j+1:ℕ):ℝ)*Pair.center n*(2*δ) := by linarith
  refine g3.trans ?_
  have := mul_le_mul_of_nonneg_right g2 (show 0 ≤ 2*δ by positivity)
  calc _ ≤ 4*rmg n (j+1)*(2*δ) := this
    _ = _ := by simp only [δ]; ring

/-- The same for one multiple z of the scale, as a limit of the ratio. -/
theorem rmg_ratio {z : ℝ} (hz : 0 < z) (hz' : z ≤ (2*biasConst)^(1/3:ℝ)) {k : ℕ → ℕ}
    (hk : ∀ m, k m + 1 = ⌊z*scale (m+1)⌋₊ ∨ z*scale (m+1) < 1) :
    Tendsto (fun m : ℕ => perfect (m+1) (k m) / rmg (m+1) (k m + 1)) atTop (𝓝 0) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      0 < perfect (m+1) (k m) ∧ perfect (m+1) (k m) ≤ ε*rmg (m+1) (k m + 1) := fun ε hε => by
    filter_upwards [rmg_exceeds (half_pos hz) hε,
      (tendsto_add_atTop_nat 1).eventually (Pair.scale_top.eventually_ge_atTop (2/z))] with m h hb
    have h1 : 2 ≤ z*scale (m+1) := by rw [div_le_iff₀ hz] at hb; linarith
    have e : k m + 1 = ⌊z*scale (m+1)⌋₊ := (hk m).resolve_right (by linarith)
    have h2 := Nat.lt_floor_add_one (z*scale (m+1))
    have h3 := Nat.floor_le (show 0 ≤ z*scale (m+1) by linarith)
    have hd : 0 ≤ scale (m+1) := ((mul_pos_iff_of_pos_left hz).mp (by linarith)).le
    rw [← e] at h2 h3
    exact h (k m) (by linarith) (h3.trans (mul_le_mul_of_nonneg_right hz' hd))
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [key 1 one_pos] with m h
    exact ha.trans (div_pos h.1 (by linarith [h.1, h.2]))
  · filter_upwards [key (a/2) (half_pos ha)] with m h
    have hp : 0 < rmg (m+1) (k m + 1) := (mul_pos_iff_of_pos_left (half_pos ha)).mp (h.1.trans_le h.2)
    rw [div_lt_iff₀ hp]
    linarith [mul_pos ha hp, h.2]

end OracleCount.RmgGap
