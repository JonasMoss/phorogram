module

public import SharpCount.PerturbedChain
public import H1Counts.Localize

/-! # The perturbed comparison on one block

The cost of a mesh step is changed by θ times its tube mass. The least changed cost of the block is
at most the bound of `block_compare`, plus θ times the tube mass of the histogram, plus |θ| times
an error. This holds for all real θ. The error depends on the histogram only through its squared
error on the block, and this dependence is linear with a small factor. Blocks with a long bin or
with a large squared error are treated by the trivial bound for tube mass. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-! ### A long bin is expensive -/

theorem line_sq (c α w : ℝ) : ∫ y in (0:ℝ)..w, (c - α*y)^2 = w*(c-α*w/2)^2 + α^2*w^3/12 := by
  have h (y : ℝ) : HasDerivAt (fun y => c^2*y - c*α*y^2 + α^2*y^3/3) ((c-α*y)^2) y := by
    have h1 := ((hasDerivAt_id y).const_mul (c^2)).sub (((hasDerivAt_pow 2 y)).const_mul (c*α))
    have h2 := h1.add (((hasDerivAt_pow 3 y).const_mul (α^2)).div_const 3)
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · norm_num; ring
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- A constant is far from f on an interval on which f' is close to α. -/
theorem flat_cost (hD : Dens f g) {α p q c : ℝ} (hpq : p ≤ q)
    (h : (∫ x in p..q, |g x - α|) ≤ |α|/8*(q-p)) :
    α^2*(q-p)^3/40 ≤ ∫ x in p..q, (c - f x)^2 := by
  have hw := sub_nonneg.mpr hpq
  have h1 (x) (hx : x ∈ Icc p q) : |f x - (f p + α*(x-p))| ≤ |α|/8*(q-p) := by
    have e : f x - (f p + α*(x-p)) = ∫ v in p..x, (g v - α) := by
      rw [intervalIntegral.integral_sub (hD.int _ _) intervalIntegrable_const, ← hD.ftc,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [e]
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans (le_trans ?_ h)
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hD.dev_int _ _ _)
  have h2 (x) (hx : x ∈ Icc p q) :
      1/2*((c - f p) - α*(x-p))^2 - α^2*(q-p)^2/64 ≤ (c - f x)^2 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1 x hx) 2
    rw [sq_abs, mul_pow, div_pow, sq_abs] at h3
    nlinarith [sq_nonneg ((c - f p) - α*(x-p) - 2*(f x - (f p + α*(x-p))))]
  have h4 := intervalIntegral.integral_mono_on (μ := volume) hpq
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by have := hD.cont; fun_prop) _ _) h2
  refine le_trans ?_ h4
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  have e := intervalIntegral.integral_comp_sub_right (a := p) (b := q)
    (fun y => ((c - f p) - α*y)^2) p
  rw [sub_self, line_sq] at e
  rw [e]
  have h5 : 0 ≤ (q-p)*((c - f p)-α*(q-p)/2)^2 := by positivity
  have h6 : 0 ≤ α^2*(q-p)^3 := by positivity
  linarith

/-- An interval without knots lies in O or contributes much to the squared error. -/
theorem long_bin (hD : Dens f g) (hB : FreePartition B) {O : Set ℝ} {α l r p q : ℝ}
    (hc : Calm g α l r O) (h0 : 0 ≤ p) (hl : l ≤ p) (hpq : p ≤ q) (hr : q ≤ r) (h1 : q ≤ 1)
    (hno : ∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x) :
    Icc p q ⊆ O ∨ α^2*(q-p)^3/40 ≤ sqErr f X B p q := by
  by_cases h : Icc p q ⊆ O
  · exact Or.inl h
  obtain ⟨y, hy, hyO⟩ := not_subset.mp h
  obtain ⟨c, hcc⟩ := const_of_no_knot X hB h0 h1 hno
  refine Or.inr ((flat_cost hD hpq (hc y hyO p q hl hy.1 hy.2 hr) (c := c)).trans_eq ?_)
  rw [sqErr, intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hcc x hx]

/-! ### Tilted costs -/

/-- Increments of a potential change the optimum by at most the total increment. -/
theorem opt_potential (c : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (m : ℕ) :
    opt (fun i j => c i j + (G j - G i)) m ≤ opt c m + (G m - G 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      have h1 := opt_le (fun i j => c i j + (G j - G i)) hi
      have h2 := ih i hi
      rw [he]; linarith

/-- Cost plus θ times tube mass. -/
def tiltCost (a θ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (z D : ℝ) (i j : ℕ) : ℝ :=
  cellCost f X z D i j + θ * cellTube a f X z D i j

/-- The bound of `block_compare`. It does not depend on θ or a. -/
def compareBound (f g : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (T : ℕ) (z U ε η ω R : ℝ) : ℝ :=
  (1+3*ε)*(n*sqErr f X B z (z+T*U)) + 8*T/(ε*η^2)*ω + R + 2*η*n*U*(T*U)*en g z (z+T*U) +
    9*n*U^2*(en g z (z+3*U) + en g (z+T*U-3*U) (z+T*U))

/-- Squared error allowed on a good block, and all errors of the costs. -/
def costCap (g : ℝ → ℝ) (n T : ℕ) (z U ε η ω Q : ℝ) : ℝ :=
  2*Q + 8*T/(ε*η^2)*ω + 2*η*n*U*(T*U)*en g z (z+T*U)

/-- Tube error of the inner steps per unit of scaled mass. -/
def innerErr (a : ℝ) (g : ℝ → ℝ) (n T : ℕ) (z U ε η ω Q : ℝ) : ℝ :=
  (2*√ω + 3*√(2*η*costCap g n T z U ε η ω Q))/a^2

section
variable {T k : ℕ} {z D U ε η ω R a hi : ℝ} (S : Setting f g X B T k z D U ε η ω R)
include S

theorem scaled_mass (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : 0 ≤ (n:ℝ)^(1/3:ℝ) * (prim f r - prim f l) ∧
      (n:ℝ)^(1/3:ℝ) * (prim f r - prim f l) ≤ (n:ℝ)^(1/3:ℝ) * (hi*(r-l)) := by
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (S.dens.mono hlr)),
    mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  have h := intervalIntegral.integral_mono_on (μ := volume) hlr
    (S.dens.cont.intervalIntegrable _ _) intervalIntegrable_const
    fun x hx => hhi x ⟨hl.trans hx.1, hx.2.trans hr⟩
  rw [← prim_sub S.dens.cont, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- The trivial bound for a tilted step. -/
theorem tiltCost_le (ha : 0 < a) (θ : ℝ) {p q : ℕ} (hpq : p < q) :
    tiltCost a θ f X z D p q ≤ cellCost f X z D p q +
      ((θ*histTube a f X B z (pt z D q) +
        |θ| * ((n:ℝ)^(1/3:ℝ) * (prim f (pt z D q) - prim f z)/a)) -
       (θ*histTube a f X B z (pt z D p) +
        |θ| * ((n:ℝ)^(1/3:ℝ) * (prim f (pt z D p) - prim f z)/a))) := by
  have h1 := cellTube_bound ha S.dens X S.D_pos.le (z := z) hpq.le
  have h2 := histTube_bound ha S.dens X B (S.pt_le hpq.le)
  rw [← histTube_add ha S.dens.cont X B z (pt z D p) (pt z D q)]
  set l := (n:ℝ)^(1/3:ℝ) * (prim f (pt z D q) - prim f (pt z D p))/a with hl
  have h3 : |cellTube a f X z D p q - histTube a f X B (pt z D p) (pt z D q)| ≤ l := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 := (le_abs_self _).trans ((abs_mul θ _).le.trans
    (mul_le_mul_of_nonneg_left h3 (abs_nonneg θ)))
  have h5 : l = (n:ℝ)^(1/3:ℝ) * (prim f (pt z D q) - prim f z)/a -
      (n:ℝ)^(1/3:ℝ) * (prim f (pt z D p) - prim f z)/a := by rw [hl]; ring
  rw [h5] at h4
  unfold tiltCost
  linarith

/-- Any block. This is used for the blocks with a long bin or a large squared error. -/
theorem tilt_bad (ha : 0 < a) (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi) (θ : ℝ) :
    opt (tiltCost a θ f X z D) (T*k) ≤ compareBound f g X B T z U ε η ω R +
      θ*histTube a f X B z (z+T*U) + |θ| * ((n:ℝ)^(1/3:ℝ)*(hi*(T*U))*(1/a)) := by
  let G (j : ℕ) : ℝ := θ*histTube a f X B z (pt z D j) +
        |θ| * ((n:ℝ)^(1/3:ℝ) * (prim f (pt z D j) - prim f z)/a)
  have h1 : opt (tiltCost a θ f X z D) (T*k) ≤
      opt (fun i j => cellCost f X z D i j + (G j - G i)) (T*k) :=
    opt_mono fun p q hpq _ => tiltCost_le S ha θ hpq
  have h2 := h1.trans (opt_potential (cellCost f X z D) G (T*k))
  have h3 := S.compare
  have hU := S.U_pos
  have hTU : (0:ℝ) ≤ T*U := by positivity
  have h4 := (scaled_mass S hhi S.left (by linarith) S.right).2
  have z0 : pt z D 0 = z := by simp [pt]
  have e0 : G 0 = 0 := by simp [G, z0, histTube]
  have e1 : G (T*k) = θ*histTube a f X B z (z+T*U) +
        |θ| * ((n:ℝ)^(1/3:ℝ) * (prim f (z+T*U) - prim f z)/a) := by simp only [G, S.pt_end]
  have h5 : (n:ℝ)^(1/3:ℝ) * (prim f (z+T*U) - prim f z)/a ≤
      (n:ℝ)^(1/3:ℝ)*(hi*(T*U))*(1/a) := by
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right (h4.trans_eq ?_) ha.le
    ring
  have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg θ)
  rw [e0, e1] at h2
  unfold compareBound
  linarith

/-- A block without long bins and with squared error at most Q. -/
theorem tilt_good (ha : 0 < a) (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi)
    (hU1 : (n:ℝ)^(1/3:ℝ)*U ≤ 1) {Q L : ℝ} (hQ : n*sqErr f X B z (z+T*U) ≤ Q)
    (hlong : ∀ p q, z ≤ p → p ≤ q → q ≤ z+T*U → (∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x) →
      q-p ≤ L) (hL : 0 ≤ L) (hLT : L < T*U-2*U) (θ : ℝ) :
    opt (tiltCost a θ f X z D) (T*k) ≤ compareBound f g X B T z U ε η ω R +
      θ*histTube a f X B z (z+T*U) +
      |θ| * (innerErr a g n T z U ε η ω Q * ((n:ℝ)^(1/3:ℝ)*(hi*(T*U))) +
        2*((n:ℝ)^(1/3:ℝ)*(hi*(L+3*U))*(1/a))) := by
  obtain ⟨-, hn, h23⟩ := cube_scale n
  have hU := S.U_pos
  have hnp := S.np
  have hη := S.η_pos
  have hε := S.ε_pos
  have hω := S.ω_nonneg
  have hDp := S.D_pos
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  set t := (n:ℝ)^(1/3:ℝ)
  have hTU : (0:ℝ) ≤ T*U := by positivity
  have hz1 : z ≤ z+T*U := by linarith
  have hen : 0 ≤ en g z (z+T*U) := en_nonneg hz1
  have hhi0 : 0 ≤ hi := (S.dens.nonneg 0).trans (hhi 0 ⟨le_rfl, zero_le_one⟩)
  have hsq0 : 0 ≤ (n:ℝ)*sqErr f X B z (z+T*U) := mul_nonneg hnp.le (sqErr_nonneg hz1)
  have hQ0 := hsq0.trans hQ
  set E := costCap g n T z U ε η ω Q with hE
  have hEQ : 2*Q ≤ E := by
    have : 0 ≤ 8*T/(ε*η^2)*ω + 2*η*n*U*(T*U)*en g z (z+T*U) := by positivity
    unfold costCap at hE; linarith
  set κ := innerErr a g n T z U ε η ω Q with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ, innerErr]; positivity
  have z0 : pt z D 0 = z := by simp [pt]
  let l (j : ℕ) : ℝ := t * (prim f (pt z D j) - prim f z)
  let G (j : ℕ) : ℝ := θ*histTube a f X B z (pt z D j) + |θ| * (l j/a)
  let G' (j : ℕ) : ℝ := θ*histTube a f X B z (pt z D j) + |θ| * (κ * l j)
  let W := |θ| * (t*(hi*(L+3*U))*(1/a))
  have hdiff (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ T*k) (hs : pt z D q - pt z D p ≤ L+3*U) :
      G q - G p ≤ G' q - G' p + W := by
    obtain ⟨h1, h2⟩ := scaled_mass S hhi (S.pt_nonneg p) (S.pt_le hpq)
      ((S.pt_le_end hq).trans S.right)
    have e : l q - l p = t*(prim f (pt z D q) - prim f (pt z D p)) := by unfold l; ring
    change 0 ≤ t*_ at h1
    change t*_ ≤ t*_ at h2
    rw [← e] at h1 h2
    have h3 : (l q - l p)/a ≤ κ*(l q - l p) + t*(hi*(L+3*U))*(1/a) := by
      have h4 : (l q - l p)/a ≤ t*(hi*(L+3*U))*(1/a) := by
        rw [mul_one_div]
        refine div_le_div_of_nonneg_right (h2.trans ?_) ha.le
        gcongr
      linarith [mul_nonneg hκ0 h1]
    have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg θ)
    unfold G G' W
    linear_combination h5
  have key := compare_tilt (c := tiltCost a θ f X z D) (G := G) (G' := G') (L := L) (W := W) S
    (fun p q hpq _ => tiltCost_le S ha θ hpq) ?_ hlong hL hLT
    (fun i hi h => hdiff i _ hi le_rfl (by rw [S.pt_end]; exact h))
    (fun j hj h => hdiff 0 j (Nat.zero_le j) hj (by rw [z0]; exact h))
  · have e0 : G' 0 = 0 := by simp [G', l, z0, histTube]
    have h4 := (scaled_mass S hhi S.left hz1 S.right).2
    have h5 : κ * l (T*k) ≤ κ*(t*(hi*(T*U))) := by
      refine mul_le_mul_of_nonneg_left ?_ hκ0
      simp only [l, S.pt_end]
      exact h4.trans_eq (by ring)
    have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg θ)
    have e1 : G' (T*k) = θ*histTube a f X B z (z+T*U) + |θ| * (κ * l (T*k)) := by
      simp only [G', S.pt_end]
    rw [e0, e1] at key
    unfold compareBound
    unfold W at key
    linarith
  · intro s e i j ks ke hse hzs hez hno hij hj hsi hej hcost
    have he1 : e ≤ 1 := hez.trans S.right
    have hst : s ≤ e := by linarith [S.ηU_pos]
    have b1 : (n:ℝ)*sqErr f X B (pt z D i) e ≤ E := by
      have := mul_le_mul_of_nonneg_left (sqErr_mono (X := X) S.dens.cont S.part S.left
        (S.le_pt i) (hsi.1.trans hst) hez S.right) hnp.le
      linarith
    have b2 : cellCost f X z D i j ≤ E := by
      refine hcost.trans ?_
      have c1 := mul_le_mul_of_nonneg_left (sqErr_mono (X := X) S.dens.cont S.part S.left
        hzs hst hez S.right) hnp.le
      have c0 : 0 ≤ (n:ℝ)*sqErr f X B s e := mul_nonneg hnp.le (sqErr_nonneg hst)
      have c2 : (1+3*ε)*(n*sqErr f X B s e) ≤ 2*Q := by
        refine mul_le_mul (by linarith [S.ε_le]) (c1.trans hQ) c0 zero_le_two
      have c3 : 8*ω/(ε*η^2)*((e-s)/U) ≤ 8*T/(ε*η^2)*ω := by
        have : (e-s)/U ≤ T := by rw [div_le_iff₀ hU]; linarith
        calc _ ≤ 8*ω/(ε*η^2)*T := by gcongr
          _ = _ := by ring
      have c4 := mul_le_mul_of_nonneg_left (en_mono S.dens (S.le_pt i) (S.pt_le hij.le)
        (S.pt_le_end hj.le)) (by positivity : 0 ≤ 2*η*n*U*(T*U))
      rw [hE, costCap]; linarith
    have b3 : t*(η*U+D) ≤ 2*η := by
      have c1 : D ≤ η*U := by linarith [S.D_le_third, S.ηU_pos]
      calc t*(η*U+D) ≤ t*(η*U+η*U) := by gcongr
        _ = 2*η*(t*U) := by ring
        _ ≤ 2*η*1 := by gcongr
        _ = _ := by ring
    have b4 (m : ℕ) (hm : m ≤ j) (y : ℝ) (hy : y ∈ Icc (pt z D m) (pt z D (m+1))) (_ : y ≤ e) :
        (n:ℝ)^(2/3:ℝ)*|massErr f X (pt z D m) y| ≤ √ω := by
      have c1 := S.cell m (hm.trans_lt hj) y hy
      refine Real.le_sqrt_of_sq_le ?_
      rw [← h23, mul_pow, sq_abs]
      rw [hn] at c1
      set M := massErr f X (pt z D m) y
      have c2 : t^2*M^2*t^4 ≤ (ω*(t*U))*t^2 := by nlinarith
      have c3 : t^2*((t^2)^2*M^2) ≤ t^2*ω := by
        calc t^2*((t^2)^2*M^2) = t^2*M^2*t^4 := by ring
          _ ≤ _ := c2
          _ ≤ (ω*1)*t^2 := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left c3 (by positivity)
    have h1 := step_tube S.dens S.n_pos S.obs S.part ha S.left hDp hij hsi hej he1 ks ke
      S.ηU_pos.le hno b1 b2 b3 b4
    have h2 := (le_abs_self _).trans ((abs_mul θ _).le.trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg θ)))
    change θ*_ ≤ |θ| * (κ * (t*(prim f (pt z D j) - prim f (pt z D i)))) at h2
    have h3 := histTube_add ha S.dens.cont X B z (pt z D i) (pt z D j)
    have h4 : θ*histTube a f X B z (pt z D j) = θ*histTube a f X B z (pt z D i) +
        θ*histTube a f X B (pt z D i) (pt z D j) := by rw [← h3]; ring
    unfold tiltCost G' l
    linear_combination h2 - h4

/-- The error of a block, per unit of |θ|. It is affine in the squared error of the histogram. -/
def blockErr (a hi : ℝ) (g : ℝ → ℝ) (O : Set ℝ) (n T : ℕ) (z U ε η ω Q ς c q : ℝ) : ℝ :=
  (n:ℝ)^(1/3:ℝ)*(hi*(T*U)) * (1/a * (q/Q + volume.real (O ∩ Icc z (z+T*U))/(ς*(T*U)) +
      q*(40/(n*(c^2*(ς*(T*U))^3))))) +
    (innerErr a g n T z U ε η ω Q * ((n:ℝ)^(1/3:ℝ)*(hi*(T*U))) +
      2*((n:ℝ)^(1/3:ℝ)*(hi*(ς*(T*U)+3*U))*(1/a)))

/-- **Perturbed comparison on one block** inside an interval [l,r] on which f' is close to α. -/
theorem tilt_block (ha : 0 < a) (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi)
    (hU1 : (n:ℝ)^(1/3:ℝ)*U ≤ 1) {Q ς c α l r : ℝ} {O : Set ℝ} (hQ : 0 < Q) (hς : 0 < ς)
    (hς1 : ς ≤ 1/2) (hc : 0 < c) (hα : c ≤ |α|) (hcalm : Calm g α l r O) (hl : l ≤ z)
    (hr : z+T*U ≤ r) (θ : ℝ) :
    opt (tiltCost a θ f X z D) (T*k) ≤ compareBound f g X B T z U ε η ω R +
      θ*histTube a f X B z (z+T*U) +
      |θ| * blockErr a hi g O n T z U ε η ω Q ς c (n*sqErr f X B z (z+T*U)) := by
  have hU := S.U_pos
  have hnp := S.np
  have hT5 : (5:ℝ) ≤ T := by exact_mod_cast S.five
  have hTU : 0 < T*U := by positivity
  have hz1 : z ≤ z+T*U := by linarith
  have hhi0 : 0 ≤ hi := (S.dens.nonneg 0).trans (hhi 0 ⟨le_rfl, zero_le_one⟩)
  have hsq0 : 0 ≤ (n:ℝ)*sqErr f X B z (z+T*U) := mul_nonneg hnp.le (sqErr_nonneg hz1)
  set q := (n:ℝ)*sqErr f X B z (z+T*U) with hq
  have hcapp : 0 ≤ innerErr a g n T z U ε η ω Q := by unfold innerErr; positivity
  have x1 : 0 ≤ q/Q := by positivity
  have x2 : 0 ≤ volume.real (O ∩ Icc z (z+T*U))/(ς*(T*U)) := by positivity
  have x3 : 0 ≤ q*(40/(n*(c^2*(ς*(T*U))^3))) := by positivity
  have x4 : 0 ≤ 2*((n:ℝ)^(1/3:ℝ)*(hi*(ς*(T*U)+3*U))*(1/a)) := by positivity
  have x5 : 0 ≤ innerErr a g n T z U ε η ω Q * ((n:ℝ)^(1/3:ℝ)*(hi*(T*U))) := by positivity
  by_cases hgood : q ≤ Q ∧ ∀ p q, z ≤ p → p ≤ q → q ≤ z+T*U →
      (∀ x ∈ Ioo p q, ¬ SharpRisk.IsKnot B x) → q-p ≤ ς*(T*U)
  · refine (tilt_good S ha hhi hU1 hgood.1 hgood.2 (by positivity) (by nlinarith) θ).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ))
    unfold blockErr
    have : 0 ≤ (n:ℝ)^(1/3:ℝ)*(hi*(T*U)) * (1/a * (q/Q +
      volume.real (O ∩ Icc z (z+T*U))/(ς*(T*U)) + q*(40/(n*(c^2*(ς*(T*U))^3))))) := by positivity
    linarith
  · refine (tilt_bad S ha hhi θ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ)))
    have hone : 1 ≤ q/Q + volume.real (O ∩ Icc z (z+T*U))/(ς*(T*U)) +
        q*(40/(n*(c^2*(ς*(T*U))^3))) := by
      rcases not_and_or.mp hgood with h | h
      · have : 1 ≤ q/Q := by rw [one_le_div hQ]; exact (not_le.mp h).le
        linarith
      · push Not at h
        obtain ⟨p, e, h1, h2, h3, hno, h4⟩ := h
        rcases long_bin (X := X) S.dens S.part hcalm (S.left.trans h1) (hl.trans h1) h2
          (h3.trans hr) (h3.trans S.right) hno with h5 | h5
        · have h6 : e-p ≤ volume.real (O ∩ Icc z (z+T*U)) := by
            rw [← Real.volume_real_Icc_of_le h2]
            exact measureReal_mono (subset_inter h5 (Icc_subset_Icc h1 h3))
              ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
          have : 1 ≤ volume.real (O ∩ Icc z (z+T*U))/(ς*(T*U)) := by
            rw [one_le_div (by positivity)]; linarith
          linarith
        · have h6 := h5.trans (sqErr_mono (X := X) S.dens.cont S.part S.left h1 h2 h3 S.right)
          have h7 : c^2*(ς*(T*U))^3/40 ≤ sqErr f X B z (z+T*U) := by
            refine le_trans ?_ h6
            rw [← sq_abs α]
            gcongr
          have h8 : 1 ≤ q*(40/(n*(c^2*(ς*(T*U))^3))) := by
            rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul, hq]
            have := mul_le_mul_of_nonneg_left h7 hnp.le
            linarith
          linarith
    have h9 : 0 ≤ (n:ℝ)^(1/3:ℝ)*(hi*(T*U)) := by positivity
    have h10 : 0 ≤ 1/a := by positivity
    unfold blockErr
    have h11 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hone h10) h9
    rw [mul_one] at h11
    linarith

end
end OracleCount.SharpCount
