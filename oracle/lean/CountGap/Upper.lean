module

public import CountGap.UpRisk
public import CountGap.Final
public import HaarRisk.RationalPhase
import Mathlib.Tactic

/-! # The upper bound for a dense set of split fractions

If every point of [0,1] is within δ ≤ 1/4 of one of the fractions, the recursive oracle is within
K √δ log(2/δ)⁵ of the free oracle, at every phase (`net_profile`). For q equally spaced fractions
the limit constant lies between C + κ/q² and C + K log(q)⁵/√q (`equal_price`). -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open GeneralPilot SharpRisk HaarRisk Information

/-- Every point of [0,1] is within δ of a point of S. -/
def IsNet (S : Finset ℝ) (δ : ℝ) : Prop := ∀ x ∈ Icc (0:ℝ) 1, ∃ s ∈ S, |x - s| ≤ δ

/-- A net has a small part that is almost as good. -/
theorem small_net {S : Finset ℝ} {δ η : ℝ} (hS : IsNet S δ) (hη : 0 < η) :
    ∃ F ⊆ S, IsNet F (δ+η) ∧ (F.card:ℝ) ≤ 1/η + 2 := by
  classical
  set n := ⌈1/η⌉₊ with hn
  have hn1 : 1/η ≤ n := Nat.le_ceil _
  have hn0 : (0:ℝ) < n := (by positivity : 0 < 1/η).trans_le hn1
  have hg (k : ℕ) (hk : k ≤ n) : (k:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hk)⟩
  choose f hf1 hf2 using fun k : Finset.range (n+1) =>
    hS _ (hg k (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2)))
  refine ⟨Finset.univ.image f, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact hf1 k
  · have h1 : ⌊x*n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn0.le hx.2)
    let k : Finset.range (n+1) := ⟨⌊x*n⌋₊, Finset.mem_range.2 (by omega)⟩
    refine ⟨f k, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have h2 := Nat.floor_le (mul_nonneg hx.1 hn0.le)
    have h3 := Nat.lt_floor_add_one (x*n)
    have h4 : |x - (⌊x*n⌋₊:ℝ)/n| ≤ η := by
      have e : x - (⌊x*n⌋₊:ℝ)/n = (x*n - ⌊x*n⌋₊)/n := by field_simp
      rw [e, abs_of_nonneg (div_nonneg (by linarith) hn0.le)]
      calc _ ≤ 1/(n:ℝ) := div_le_div_of_nonneg_right (by linarith) hn0.le
        _ ≤ _ := (one_div_le hn0 hη).2 hn1
    refine (abs_sub_le x ((⌊x*n⌋₊:ℝ)/n) (f k)).trans ?_
    linarith [hf2 k]
  · have h1 : (Finset.univ.image f).card ≤ n+1 :=
      Finset.card_image_le.trans_eq (by simp)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1/η by positivity)
    have h3 : ((Finset.univ.image f).card:ℝ) ≤ n+1 := by exact_mod_cast h1
    linarith

/-- The error terms, for u = 1/√δ. -/
private theorem tail_small {u l : ℝ} (hl : 1 ≤ l) (hu : exp l = u) (hu1 : 1000 ≤ u) {T m c : ℝ}
    {D : ℕ} (hT : 0 < T) (hT4 : T ≤ 4*u) (hm0 : 0 ≤ m) (hm : m ≤ u^4) (hc0 : 0 ≤ c)
    (hc : 2*c+1 ≤ u^3) (hD : (D:ℝ) ≤ 7*l) :
    (T^3+8)*exp (-(800*l^2/8))*(1 + 2*(m+1+2*(2*c+1)^(D+D))^2) ≤ 1/u := by
  have hll : l ≤ l^2 := by nlinarith
  have e4 : u^4 = exp (4*l) := by rw [← hu, ← exp_natCast_mul]; norm_num
  have a1 : (2*c+1)^(D+D) ≤ exp (42*l^2) := by
    calc _ ≤ (u^3)^(D+D) := pow_le_pow_left₀ (by linarith) hc _
      _ = exp (6*D*l) := by
        rw [← hu, ← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  have a2 : m+1 ≤ 2*exp (42*l^2) := by
    have h1 : 1 ≤ exp (42*l^2) := one_le_exp (by positivity)
    have h2 : u^4 ≤ exp (42*l^2) := by rw [e4]; exact exp_le_exp.2 (by nlinarith)
    linarith
  have a3 : 1 + 2*(m+1+2*(2*c+1)^(D+D))^2 ≤ exp (88*l^2) := by
    have h1 : (m+1+2*(2*c+1)^(D+D))^2 ≤ (4*exp (42*l^2))^2 := by
      have h0 : 0 ≤ (2*c+1)^(D+D) := by positivity
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (4*exp (42*l^2))^2 = 16*exp (84*l^2) := by
      rw [mul_pow, ← exp_natCast_mul]; norm_num; ring_nf
    have h3 : 1 ≤ exp (84*l^2) := one_le_exp (by positivity)
    have h4 : 33 ≤ exp (4*l^2) := by
      have h5 : (2.7:ℝ)^4 ≤ exp 1^4 := by
        have := exp_one_gt_d9
        gcongr; linarith
      rw [← exp_natCast_mul] at h5
      refine (le_trans (by norm_num) h5).trans (exp_le_exp.2 ?_)
      push_cast; nlinarith
    calc _ ≤ 33*exp (84*l^2) := by linarith
      _ ≤ exp (4*l^2)*exp (84*l^2) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have a4 : T^3+8 ≤ exp (4*l^2) := by
    have h1 : T^3 ≤ (4*u)^3 := pow_le_pow_left₀ hT.le hT4 3
    have h2 : (4*u)^3 + 8 ≤ u^4 := by
      have h3 : 0 < u^3 := by positivity
      have h4 : 1 ≤ u^3 := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hu1 h3.le]
    have h5 : u^4 ≤ exp (4*l^2) := by rw [e4]; exact exp_le_exp.2 (by linarith)
    linarith
  calc _ ≤ exp (4*l^2)*exp (-(800*l^2/8))*exp (88*l^2) := by gcongr
    _ = exp (-(8*l^2)) := by rw [← exp_add, ← exp_add]; congr 1; ring
    _ ≤ exp (-l) := exp_le_exp.2 (by nlinarith)
    _ = _ := by rw [exp_neg, hu, one_div]

/-- Collecting the errors. -/
private theorem collect {K₀ C l v T h q r M : ℝ} {D : ℕ} (hK₀ : 0 < K₀) (hl : 1 ≤ l) (hi0 : 0 < v)
    (hT0 : 0 < T) (hTv : 1 ≤ v*T) (hlu1 : 1000*l*v ≤ 1) (hD7 : (D:ℝ) ≤ 7*l) (t3 : √h ≤ v)
    (t4 : q ≤ 4*l) (hv1 : v ≤ 1) (t2 : M ≤ (C + K₀*√h)*T + (40 + 16*q)) {e : ℝ} (t1 : e ≤ v)
    (key : T*r ≤ M + (6*(1000*l*v) + (1000*l*v)^2 + 13*(800*l^2)*(50*l)^2*(2*D+32)*v)*T + e) :
    r ≤ C + (K₀ + 2*10^9)*l^5*v := by
  have hl0 : 0 < l := by linarith
  have hp (j : ℕ) (hj : j ≤ 5) : l^j ≤ l^5 := pow_le_pow_right₀ hl hj
  have hvT : 0 < v*T := by positivity
  have s1 : K₀*√h*T ≤ K₀*l^5*(v*T) := by
    have h2 : K₀*√h ≤ K₀*l^5*v := by
      have h3 := hp 0 (by norm_num)
      rw [pow_zero] at h3
      calc _ ≤ K₀*v := mul_le_mul_of_nonneg_left t3 hK₀.le
        _ ≤ _ := by nlinarith [mul_pos hK₀ hi0]
    calc _ ≤ K₀*l^5*v*T := mul_le_mul_of_nonneg_right h2 hT0.le
      _ = _ := by ring
  have s2 : 40 + 16*q + v ≤ 105*l^5*(v*T) := by
    have h3 := hp 1 (by norm_num)
    rw [pow_one] at h3
    have h4 : 105*l^5 ≤ 105*l^5*(v*T) := le_mul_of_one_le_right (by positivity) hTv
    linarith
  have s3 : (6*(1000*l*v) + (1000*l*v)^2 + 13*(800*l^2)*(50*l)^2*(2*D+32)*v)*T ≤
      1300000000*l^5*(v*T) := by
    have h3 := hp 1 (by norm_num)
    rw [pow_one] at h3
    have h4 : (1000*l*v)^2 ≤ 1000*l*v := by nlinarith [mul_pos hl0 hi0]
    have h5 : 13*(800*l^2)*(50*l)^2*(2*D+32) ≤ 26000000*l^4*(46*l) := by
      have h6 : (2*(D:ℝ)+32) ≤ 46*l := by linarith
      calc _ = 26000000*l^4*(2*D+32) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h7 : 6*(1000*l*v) + (1000*l*v)^2 + 13*(800*l^2)*(50*l)^2*(2*D+32)*v ≤
        1300000000*l^5*v := by
      have h8 := mul_le_mul_of_nonneg_right h5 hi0.le
      have h9 := mul_le_mul_of_nonneg_right h3 hi0.le
      have h10 : 26000000*l^4*(46*l)*v = 1196000000*(l^5*v) := by ring
      rw [h10] at h8
      have h11 : 0 ≤ l^5*v := by positivity
      linarith
    calc _ ≤ 1300000000*l^5*v*T := mul_le_mul_of_nonneg_right h7 hT0.le
      _ = _ := by ring
  have s4 : T*r ≤ T*(C + (K₀ + 2*10^9)*l^5*v) := by
    have h3 : 0 ≤ l^5*(v*T) := by positivity
    linarith
  exact le_of_mul_le_mul_left s4 hT0

/-- **The risk at the length of one block.** Here u = 1/√δ and l = log u. -/
theorem block_risk : ∃ K U : ℝ, 0 < K ∧ 1000 ≤ U ∧ ∀ u : ℝ, U ≤ u → ∀ S : Finset ℝ,
    ∀ hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1, IsNet S (1/(2*u^2)) → ∀ x : ℝ, log u ≤ x → x ≤ log (4*u) →
      (whiteField hs).risk x ≤ sharpC + K * (log u)^5/u := by
  obtain ⟨K₀, hK₀, hr⟩ := risk_le
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/1000 by norm_num)).and (eventually_ge_atTop 1000))
  refine ⟨K₀ + 2*10^9, max U 1000, by positivity, le_max_right _ _, fun u hu S hs hS x hx hx4 => ?_⟩
  obtain ⟨h1, hu1⟩ := hU u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  set l := log u with hldef
  have hl : 1 ≤ l := by
    rw [hldef, le_log_iff_exp_le hu0]
    linarith [exp_one_lt_d9]
  have hel : exp l = u := exp_log hu0
  have hlu : 1000*l ≤ u := by
    rw [Real.norm_of_nonneg (by linarith), id, Real.norm_of_nonneg hu0.le] at h1
    linarith
  -- the block
  set T := exp x with hT
  have hTu : u ≤ T := by rw [← hel]; exact exp_le_exp.2 hx
  have hT4 : T ≤ 4*u := by
    rw [← exp_log (show 0 < 4*u by linarith)]; exact exp_le_exp.2 hx4
  have hT0 : 0 < T := exp_pos x
  set m := ⌈T*u^2⌉₊ with hm
  have hm1 : T*u^2 ≤ m := Nat.le_ceil _
  have hm0 : (0:ℝ) < m := (by positivity : 0 < T*u^2).trans_le hm1
  have hm4 : (m:ℝ) ≤ u^4 := by
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ T*u^2 by positivity)).le
    have h3 : T*u^2 ≤ 4*u*u^2 := mul_le_mul_of_nonneg_right hT4 (sq_nonneg u)
    have h4 : 1 ≤ u^3 := one_le_pow₀ (by linarith)
    have h5 := mul_le_mul_of_nonneg_right hu1 (show 0 ≤ u^3 by positivity)
    nlinarith
  set h := T/m with hh
  have hh0 : 0 < h := by positivity
  have hmh : m*h = T := by rw [hh]; field_simp
  have hhu : h ≤ (1/u)^2 := by
    rw [hh, div_le_iff₀ hm0, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hm1
  have hu2 : (1/u) ≤ 1 := (div_le_one hu0).2 (by linarith)
  have hh1 : h ≤ 1 := hhu.trans (pow_le_one₀ (by positivity) hu2)
  -- the net
  obtain ⟨F, hFS, hF, hFc⟩ := small_net hS (η := 1/(2*u^2)) (by positivity)
  have e1 : 1/(2*u^2) + 1/(2*u^2) = (1/u)^2 := by field_simp; norm_num
  rw [e1] at hF
  have hFc3 : 2*(F.card:ℝ)+1 ≤ u^3 := by
    rw [one_div_one_div] at hFc
    have h5 := mul_le_mul_of_nonneg_right hu1 (show 0 ≤ u^2 by positivity)
    have h4 : 1 ≤ u^2 := one_le_pow₀ (by linarith)
    nlinarith
  -- the depth
  set D := ⌈6*l⌉₊ with hD
  have hD1 : 6*l ≤ D := Nat.le_ceil _
  have hD7 : (D:ℝ) ≤ 7*l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 6*l by linarith)).le
    linarith
  have hd : m ≤ 2^D := by
    have h2 : (m:ℝ) ≤ 2^D := by
      refine hm4.trans ?_
      have h3 : (2:ℝ)^D = exp (D*log 2) := by rw [exp_natCast_mul, exp_log two_pos]
      rw [h3, ← hel, ← exp_natCast_mul]
      refine exp_le_exp.2 ?_
      push_cast
      have := log_two_gt_d9
      nlinarith
    exact_mod_cast h2
  have hk : T ≤ 16*(50*l)*(4/3)^D := by
    have h2 : u ≤ (4/3:ℝ)^D := by
      rw [← hel, ← exp_log (show (0:ℝ) < 4/3 by norm_num), ← exp_natCast_mul]
      refine exp_le_exp.2 ?_
      have h3 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num)
      norm_num at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ D by positivity)
      linarith
    nlinarith
  have hlu1 : 1000*l*(1/u) ≤ 1 := by rw [mul_one_div, div_le_one hu0]; exact hlu
  have hl0 : 0 < l := by linarith
  have hi0 : 0 < 1/u := by positivity
  have key := risk_step (θ := 1000*l*(1/u)) (H := 50*l) (R := 800*l^2) (E := 5*u) (δ := (1/u)^2)
    (ν := 1/u) (m := m) (h := h) (d := D) (k := D) hs hFS hF (by positivity) hi0 le_rfl
    (le_mul_of_one_le_left hi0.le (by linarith)) hlu1 (by nlinarith) (by linarith)
    (by nlinarith [pow_pos hl0 2]) hh0 hh1 (by rw [hmh]; linarith) (by linarith)
    (by rw [hmh]; linarith) (by
      apply le_of_eq; field_simp; norm_num) hd (by rw [hmh]; exact hk)
  rw [hmh, hT, log_exp, ← hT] at key
  have t1 := tail_small hl hel hu1 (T := T) (m := m) (c := F.card) (D := D) hT0 hT4 hm0.le hm4
    (Nat.cast_nonneg _) hFc3 hD7
  have t2 := hr h hh0 hh1 m (by exact_mod_cast hm0)
  rw [hmh] at t2
  have t3 : √h ≤ 1/u := Real.sqrt_le_iff.2 ⟨hi0.le, hhu⟩
  have t4 : log m ≤ 4*l := by
    have := log_le_log hm0 hm4
    rwa [log_pow] at this
  -- collect
  have hTv : 1 ≤ 1/u*T := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hu0]; linarith
  have := collect hK₀ hl hi0 hT0 hTv hlu1 hD7 t3 t4 hu2 t2 t1 key
  rwa [mul_one_div] at this

/-! ### All lengths -/

section
variable {S : Finset ℝ} (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)

/-- One cut. -/
private theorem risk_cut (x : ℝ) (p : S) : (whiteField hs).risk x ≤
    p.val * (whiteField hs).risk (x+log p.val) +
      (1-p.val) * (whiteField hs).risk (x+log (1-p.val)) := by
  set W := whiteField hs
  have int (u : ℝ) (φ : (ℝ → ℝ) → ℝ → ℝ) (hp : MeasurePreserving φ pathLaw pathLaw) :
      Integrable (fun ω => W.best u (φ ω)) pathLaw ∧
        ∫ ω, W.best u (φ ω) ∂pathLaw = W.risk u := by
    have hi := W.best_int u
    refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
    have := integral_map (μ := pathLaw) hp.measurable.aemeasurable (f := W.best u)
      (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
    rw [hp.map_eq] at this
    exact this.symm
  obtain ⟨il, el⟩ := int (x+log p.val) _ (W.leftLaw p)
  obtain ⟨ir, er⟩ := int (x+log (1-p.val)) _ (W.rightLaw p)
  rw [← el, ← er, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (il.const_mul _) (ir.const_mul _)]
  exact integral_mono (W.best_int x) ((il.const_mul _).add (ir.const_mul _)) (W.best_split x p)

/-- A bound on one block of scales holds for all larger scales. -/
theorem risk_all (hS : IsNet S (1/4)) {a M : ℝ}
    (h : ∀ x, a ≤ x → x ≤ a + log 4 → (whiteField hs).risk x ≤ M) (x : ℝ) (hx : a ≤ x) :
    (whiteField hs).risk x ≤ M := by
  have h43 : 0 < log (4/3:ℝ) := log_pos (by norm_num)
  obtain ⟨p, hp, hp1⟩ := hS (1/2) ⟨by norm_num, by norm_num⟩
  rw [abs_le] at hp1
  have hl {q : ℝ} (h1 : 1/4 ≤ q) (h2 : q ≤ 3/4) : -log 4 ≤ log q ∧ log q ≤ -log (4/3) := by
    rw [← log_inv, ← log_inv]
    exact ⟨log_le_log (by norm_num) (by linarith), log_le_log (by linarith) (by linarith)⟩
  obtain ⟨l1, l2⟩ := hl (q := p) (by linarith) (by linarith)
  obtain ⟨l3, l4⟩ := hl (q := 1-p) (by linarith) (by linarith)
  have key : ∀ n : ℕ, ∀ x, a ≤ x → x ≤ a + log 4 + n*log (4/3) → (whiteField hs).risk x ≤ M := by
    intro n
    induction n with
    | zero => intro x h1 h2; exact h x h1 (by simpa using h2)
    | succ n ih =>
      intro x h1 h2
      rcases le_total x (a + log 4) with h3 | h3
      · exact h x h1 h3
      push_cast at h2
      have g1 := ih (x+log p) (by linarith) (by linarith)
      have g2 := ih (x+log (1-p)) (by linarith) (by linarith)
      have g3 := risk_cut hs x ⟨p, hp⟩
      have g4 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ p by linarith)
      have g5 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 1-p by linarith)
      simp only at g3
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((x - (a + log 4))/log (4/3))
  rw [div_le_iff₀ h43] at hn
  exact key n x hx (by linarith)

/-- A profile is bounded by any bound for the risk at large scales. -/
theorem profile_le {P : ℝ → ℝ} (hP : FieldProfile (whiteField hs) P) {a M : ℝ}
    (h : ∀ x, a ≤ x → (whiteField hs).risk x ≤ M) (x : ℝ) : P x ≤ M := by
  obtain ⟨s, hs'⟩ := ((whiteField hs).delay hP.cut).active
  have hs0 := ((whiteField hs).delay hP.cut).pos _ hs'
  have hper : Function.Periodic P s := hP.periods s (AddSubgroup.subset_closure hs')
  have ht : Tendsto (fun n : ℕ => x + n*s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hs0)
  have h1 : Tendsto (fun n : ℕ => (whiteField hs).risk (x+n*s)) atTop (𝓝 (P x)) := by
    have := (hP.limit.comp ht).add_const (P x)
    rw [zero_add] at this
    refine this.congr fun n => ?_
    have := hper.nat_mul n x
    simp only [Function.comp_apply, this, sub_add_cancel]
  exact le_of_tendsto h1 ((ht.eventually (eventually_ge_atTop a)).mono fun n hn => h _ hn)

theorem IsNet.mono {δ δ' : ℝ} (h : IsNet S δ) (hδ : δ ≤ δ') : IsNet S δ' := fun x hx => by
  obtain ⟨s, h1, h2⟩ := h x hx
  exact ⟨s, h1, h2.trans hδ⟩

/-- One bin at the scales of order one. -/
theorem risk_leaf (x : ℝ) (hx : 0 ≤ x) (hx4 : x ≤ log 4) : (whiteField hs).risk x ≤ 3 := by
  have hh := exp_pos x
  have h1 := risk_eq hs x
  have hX := scaled_clock hh
  have h4 : exp x ≤ 4 := by rw [← exp_log (show (0:ℝ) < 4 by norm_num)]; exact exp_le_exp.2 hx4
  have h5 : 1 ≤ exp x := one_le_exp hx
  have hb (w : ℝ → ℝ) : ⨅ T : Shape S, listCost (fun t => √(exp x) * w (t/exp x)) (exp x) 0
      (knots T 0 (exp x)) ≤ listCost (fun t => √(exp x) * w (t/exp x)) (exp x) 0 [] := by
    refine ciInf_le ⟨0, forall_mem_range.2 fun T' => ?_⟩ (.leaf : Shape S)
    obtain ⟨k1, k2⟩ := knots_sorted hs T' hh
    refine listCost_nonneg _ (List.pairwise_cons.2 ⟨fun t ht => (k2 t ht).1, k1⟩) ?_
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [hh, (k2 t ht).2]
  have h2 := integral_mono_of_nonneg (μ := pathLaw) (ae_of_all _ fun w => Real.iInf_nonneg
    fun T' : Shape S => by
      obtain ⟨k1, k2⟩ := knots_sorted hs T' hh
      refine listCost_nonneg _ (List.pairwise_cons.2 ⟨fun t ht => (k2 t ht).1, k1⟩) ?_
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      exacts [hh, (k2 t ht).2]) (listCost_integrable hX (exp x) 0 []) (ae_of_all _ hb)
  rw [h1] at h2
  have := hX.gaussian.isProbabilityMeasure
  have h3 : ∫ w : ℝ → ℝ, listCost (fun t => √(exp x) * w (t/exp x)) (exp x) 0 [] ∂pathLaw =
      exp x^3/12 + 1 := by
    simp only [listCost, binCost, sub_zero]
    have h6 := hX.second hh.le
    have h7 := hX.integrable_sq 0 (exp x)
    rw [scaled_end hh _ ⟨hh.le, le_rfl⟩, scaled_end hh _ ⟨le_rfl, hh.le⟩, sub_zero] at h6
    rw [integral_add (integrable_const _) (h7.div_const _), integral_div, integral_div, h6, div_self hh.ne']
    simp
  rw [h3] at h2
  have h6 : exp x^3/12 + 1 ≤ exp x*3 := by nlinarith [sq_nonneg (exp x - 1)]
  exact le_of_mul_le_mul_left (h2.trans h6) hh

end

/-- **The upper bound.** If the split fractions S are a δ-net of [0,1] with δ ≤ 1/4, the limiting
profile of the recursive oracle is at most C + K √δ log(2/δ)⁵ everywhere, with an absolute K. -/
theorem net_profile : ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset ℝ) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) (δ : ℝ),
    0 < δ → δ ≤ 1/4 → IsNet S δ → ∀ P : ℝ → ℝ, FieldProfile (whiteField hs) P →
      ∀ x, P x ≤ sharpC + K * √δ * (log (2/δ))^5 := by
  obtain ⟨K, U, hK, hU, h⟩ := block_risk
  refine ⟨2*K + 6*U, by positivity, fun S hs δ hδ hδ4 hS P hP x => ?_⟩
  have hU0 : 0 < U := by linarith
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have hq2 := Real.sq_sqrt hδ.le
  have hL : 1 ≤ log (2/δ) := by
    rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have hL5 : 1 ≤ (log (2/δ))^5 := one_le_pow₀ hL
  have hC := sharpC_nonneg
  set u := 1/√(2*δ) with hu
  have h2q : √(2*δ) ≤ 2*√δ := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, hq2]; linarith⟩
  have h2q0 : 0 < √(2*δ) := Real.sqrt_pos.2 (by positivity)
  have hu2 : 1/(2*u^2) = δ := by
    rw [hu, div_pow, one_pow, Real.sq_sqrt (by positivity)]; field_simp
  rcases le_total U u with hUu | hUu
  · have hu0 : 0 < u := by positivity
    have h1 := h u hUu S hs (by rw [hu2]; exact hS)
    refine (profile_le hs hP (risk_all hs (hS.mono hδ4) fun x h2 h3 => h1 x h2 (by
      rw [log_mul (by norm_num) hu0.ne']; linarith)) x).trans ?_
    have h2 : 0 ≤ log u := log_nonneg (by linarith)
    have h3 : log u ≤ log (2/δ) := by
      refine log_le_log hu0 ?_
      rw [hu, div_le_div_iff₀ h2q0 hδ]
      have h4 : δ ≤ √(2*δ) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    have h4 := pow_le_pow_left₀ h2 h3 5
    have h5 : K*(log u)^5/u = K*(log u)^5*√(2*δ) := by rw [hu, div_div_eq_mul_div, div_one]
    rw [h5]
    have h6 : K*(log u)^5*√(2*δ) ≤ K*(log (2/δ))^5*(2*√δ) := by gcongr
    have h7 : 0 ≤ 6*U*√δ*(log (2/δ))^5 := by positivity
    linarith
  · have h1 := profile_le hs hP (risk_all hs (hS.mono hδ4) (a := 0) (M := 3)
      fun x h2 h3 => risk_leaf hs x h2 (by linarith)) x
    have h2 : 1 ≤ U*(2*√δ) := by
      rw [hu, div_le_iff₀ h2q0] at hUu
      exact hUu.trans (mul_le_mul_of_nonneg_left h2q hU0.le)
    have h3 : 1 ≤ 2*(U*√δ*(log (2/δ))^5) := by
      nlinarith [mul_pos hU0 hq]
    have h4 : 0 ≤ 2*K*√δ*(log (2/δ))^5 := by positivity
    linarith

/-- **Both bounds for the density problem.** For a δ-net S of split fractions, δ ≤ 1/4, the risk of
the recursive oracle follows one continuous profile P for all densities in H¹, and
C + κ/|S|² ≤ P ≤ C + K √δ log(2/δ)⁵ at every phase. -/
theorem net_price : ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ S : Finset ℝ, (∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → IsNet S δ →
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ s ∈ AddSubgroup.closure (logSteps S), Function.Periodic P s) ∧
      (∀ x, sharpC + κ/(S.card:ℝ)^2 ≤ P x ∧ P x ≤ sharpC + K * √δ * (log (2/δ))^5) ∧
      ∀ f, H1Density f →
      Tendsto (fun n => empiricalRisk S f n - phaseIntegral P f (widthScale n)) atTop (𝓝 0) := by
  obtain ⟨κ, K₀, hκ, hm⟩ := exists_meshGap
  obtain ⟨K, hK, hu⟩ := net_profile
  refine ⟨κ/16, K, by positivity, hK, fun S hs δ hδ hδ4 hn => ?_⟩
  have hS : S.Nonempty := let ⟨s, h, _⟩ := hn 0 ⟨le_rfl, zero_le_one⟩; ⟨s, h⟩
  obtain ⟨C, c, hC, hc, hk⟩ := exists_uniformKMT
  obtain ⟨P, hP, hp⟩ := white_profile hs hS
  refine ⟨P, hP, hp.periods, fun x => ⟨field_gap hm hp x, hu S hs δ hδ hδ4 hn P hp x⟩,
    fun f hf => ?_⟩
  simpa only [Function.comp_def, sub_add_sub_cancel, add_zero] using
    (empirical_transfer hf (hk.approximation hC hc hf) hS hs).add
      ((gaussian_phase_limit hf hP hp).comp scale_top)

/-- The q equally spaced fractions 1/(q+1), …, q/(q+1). -/
def equalFractions (q : ℕ) : Finset ℝ := (Finset.Icc 1 q).image fun j : ℕ => (j:ℝ)/(q+1)

theorem equalFractions_mem {q : ℕ} : ∀ p ∈ equalFractions q, p ∈ Ioo (0:ℝ) 1 := fun p hp => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have h3 : (1:ℝ) ≤ j := by exact_mod_cast h1
  have h4 : (j:ℝ) ≤ q := by exact_mod_cast h2
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem equalFractions_card (q : ℕ) : (equalFractions q).card = q := by
  have hq : (0:ℝ) < q+1 := by positivity
  rw [equalFractions, Finset.card_image_of_injective, Nat.card_Icc, Nat.add_sub_cancel]
  intro i j h
  exact_mod_cast (div_left_inj₀ hq.ne').1 h

theorem equalFractions_net {q : ℕ} (hq : 1 ≤ q) : IsNet (equalFractions q) (1/(q+1)) := by
  intro x hx
  have h0 : (0:ℝ) < q+1 := by positivity
  have h1 := Nat.floor_le (mul_nonneg hx.1 h0.le)
  have h2 := Nat.lt_floor_add_one (x*((q:ℝ)+1))
  have h3 : ⌊x*((q:ℝ)+1)⌋₊ ≤ q+1 := Nat.floor_le_of_le (by
    push_cast; exact mul_le_of_le_one_left h0.le hx.2)
  obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧ |x*((q:ℝ)+1) - j| ≤ 1 := by
    have hx1 : x*((q:ℝ)+1) ≤ q+1 := mul_le_of_le_one_left h0.le hx.2
    rcases Nat.eq_zero_or_pos ⌊x*((q:ℝ)+1)⌋₊ with h | h
    · refine ⟨1, le_rfl, hq, ?_⟩
      rw [h, Nat.cast_zero] at h1 h2
      rw [abs_le]; push_cast; constructor <;> linarith
    · rcases h3.lt_or_eq with h4 | h4
      · exact ⟨_, h, by omega, by rw [abs_le]; constructor <;> linarith⟩
      · refine ⟨q, hq, le_rfl, ?_⟩
        rw [h4] at h1; push_cast at h1
        rw [abs_le]; constructor <;> linarith
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hj1, hj2⟩), ?_⟩
  have e : x - (j:ℝ)/(q+1) = (x*((q:ℝ)+1) - j)/(q+1) := by field_simp
  rw [e, abs_div, abs_of_pos h0]
  exact div_le_div_of_nonneg_right hj3 h0.le

/-- **The price of q equally spaced fractions.** The recursive oracle that cuts at the fractions
j/(q+1), q ≥ 3, has one limit constant L for all densities in H¹, and
C + κ/q² ≤ L ≤ C + K log(q)⁵/√q. -/
theorem equal_price : ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ q : ℕ, 3 ≤ q →
    ∃ L : ℝ, sharpC + κ/(q:ℝ)^2 ≤ L ∧ L ≤ sharpC + K * (log q)^5/√q ∧ ∀ f, H1Density f →
      Tendsto (gaussianRisk (equalFractions q) f) atTop (𝓝 (L * J f)) ∧
      Tendsto (empiricalRisk (equalFractions q) f) atTop (𝓝 (L * J f)) := by
  obtain ⟨κ, K₀, hκ, hm⟩ := exists_meshGap
  obtain ⟨K, hK, hu⟩ := net_profile
  refine ⟨κ/16, 3^5*K, by positivity, by positivity, fun q hq => ?_⟩
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hs := equalFractions_mem (q := q)
  have hS : (equalFractions q).Nonempty := by
    rw [← Finset.card_pos, equalFractions_card]; omega
  have hd : Dense (AddSubgroup.closure (logSteps (equalFractions q)) : Set ℝ) := by
    refine rational_dense (i := 1) (j := q) one_pos (by omega) (Nat.coprime_one_left q)
      (by omega) ?_
    exact Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by rw [add_comm (q:ℝ)]; simp⟩
  obtain ⟨C, c, hC, hc, hk⟩ := exists_uniformKMT
  obtain ⟨L, -, hP⟩ := white_constant_profile hs hS hd
  have h1 := field_gap hm hP 0
  rw [equalFractions_card] at h1
  refine ⟨L, h1, ?_, fun f hf => ?_⟩
  · refine (hu _ hs (1/(q+1)) (by positivity) ?_ (equalFractions_net (by omega)) _ hP 0).trans ?_
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hq0 : 0 < √(q:ℝ) := Real.sqrt_pos.2 (by linarith)
    have h2 : √(1/((q:ℝ)+1)) ≤ 1/√q := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      exact one_div_le_one_div_of_le hq0 (Real.sqrt_le_sqrt (by linarith))
    have h3 : log (2/(1/((q:ℝ)+1))) ≤ 3*log q := by
      rw [div_div_eq_mul_div, div_one]
      have : (3:ℝ)*log q = log ((q:ℝ)^3) := by rw [log_pow]; norm_num
      rw [this]
      refine log_le_log (by positivity) ?_
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q by positivity) (show 0 ≤ (q:ℝ)-3 by linarith),
        mul_nonneg (sq_nonneg (q:ℝ)) (show 0 ≤ (q:ℝ)-3 by linarith)]
    have h4 : 0 ≤ log (2/(1/((q:ℝ)+1))) := by
      rw [div_div_eq_mul_div, div_one]; exact log_nonneg (by linarith)
    have h5 := pow_le_pow_left₀ h4 h3 5
    have h6 : K*√(1/((q:ℝ)+1))*(log (2/(1/((q:ℝ)+1))))^5 ≤ K*(1/√q)*(3*log q)^5 := by gcongr
    calc _ ≤ sharpC + K*(1/√q)*(3*log q)^5 := add_le_add_right h6 _
      _ = _ := by ring
  · have hg := constant_price_limit hf L (gaussian_phase_limit hf continuous_const hP)
    refine ⟨hg, ?_⟩
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (empirical_transfer hf (hk.approximation hC hc hf) hS hs).add (hg.comp scale_top)

end OracleCount.CountGap
