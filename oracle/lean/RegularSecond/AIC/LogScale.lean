module
public import RegularSecond.AIC.LogRefine

/-! # Scaling the likelihood form at the optimal count
See oracle/notes/regular-ranking.md sections 13.1 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}

def optimum (f f' : ℝ → ℝ) (n : ℕ) := (fisher f f' * n / 6)^(1/3:ℝ)

theorem optimum_cube (h : 0 < fisher f f') (n : ℕ) :
    optimum f f' n ^ 3 = fisher f f' * n / 6 := by
  rw [optimum,← rpow_natCast,← rpow_mul (by positivity)]
  norm_num

theorem optimum_top (h : 0 < fisher f f') :
    Tendsto (optimum f f') atTop atTop := by
  have e : optimum f f' = fun n : ℕ =>
      (fisher f f'/6)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by
    ext n; rw [optimum,← mul_rpow (by positivity) (by positivity)]; congr 1; ring
  rw [e]
  exact (tendsto_natCast_rpow (by norm_num)).const_mul_atTop (by positivity)

variable {a : ℕ → ℝ} {R : ℕ → ℕ}

def refines (a : ℕ → ℝ) (R : ℕ → ℕ) :=
  ∀ᶠ p in nearF a, p.1 ≤ R p.1 ∧ p.2 ∣ R p.1

theorem near_small (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) :
    Tendsto (fun p : ℕ × ℕ => (p.2:ℝ)/p.1) (nearF a) (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (fisher f f'/6)/(a n)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ha)
    refine t.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0,eventually_gt_atTop 0] with n p q
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith only [cube n]
  have t := (nearF_ratio (ha.eventually_gt_atTop 0)).mul (h.comp (nearF_n a))
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [(nearF_n a).eventually (ha.eventually_gt_atTop 0)] with p u
  simp only [Function.comp_apply] at u ⊢
  field_simp

theorem factorial_refines (h : 0 < fisher f f') :
    refines (optimum f f') Nat.factorial := by
  have ha := optimum_top h
  filter_upwards [(near_small ha (optimum_cube h)).eventually_lt_const zero_lt_one,
    (nearF_n _).eventually_gt_atTop 0,(nearF_m ha).eventually_gt_atTop 0] with p a b d
  have e : p.2 ≤ p.1 := by
    exact_mod_cast ((div_lt_one (by positivity : (0:ℝ)<p.1)).mp a).le
  exact ⟨Nat.le_of_dvd p.1.factorial_pos (Nat.dvd_factorial b le_rfl),Nat.dvd_factorial d e⟩

theorem refine_small (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R) :
    Tendsto (fun p : ℕ × ℕ => (p.2:ℝ)/R p.1) (nearF a) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (near_small ha cube)
  filter_upwards [hr,(nearF_n a).eventually_gt_atTop 0] with p u v
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast u.1)

def tiltCov (f : ℝ → ℝ) (a : ℕ → ℝ) (t : ℝ) (n M m k : ℕ) :=
  gCov (tiltMat f n M m t) (vec f n M m) (tiltMat f n M k t) (vec f n M k) /
    (a n/(2*(n:ℝ)^2))

theorem scale_eq (h : 0 < fisher f f') (cube : a n ^ 3 = fisher f f' * n / 6)
    (ha : 0 < a n) (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    tiltCov f a t n M m k = (1+t)^2 * scaledCov f a n M m k +
      (fineCross f n M m k / (fisher f f'/12)) / (((m:ℝ)/a n)*(k/a n)) := by
  rw [tiltCov,tilt_cov,add_div,scaledCov,mul_div_assoc]
  congr 1
  unfold fineCross
  field_simp
  rw [cube]
  ring

theorem tilt_limit {ι : Type*} {l : Filter ι} {p q N : ι → ℕ} {L Q : ℝ}
    (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    (ha : Tendsto a atTop atTop) (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6)
    (hr : refines a R) (hp : Tendsto (fun i => (N i,p i)) l (nearF a))
    (hq : Tendsto (fun i => (N i,q i)) l (nearF a))
    (hl : Tendsto (fun i => cross f (p i) (q i)) l (𝓝 L))
    (hu : Tendsto (fun i => scaledCov f a (N i) (R (N i)) (p i) (q i)) l (𝓝 Q))
    (t : ℝ) : Tendsto (fun i => tiltCov f a t (N i) (R (N i)) (p i) (q i)) l
      (𝓝 ((1+t)^2*Q + L/(fisher f f'/12))) := by
  have h := fisher_pos hf hc hb
  have hn : Tendsto N l atTop := (nearF_n a).comp hp
  have hm : Tendsto p l atTop := (nearF_m ha).comp hp
  have hk : Tendsto q l atTop := (nearF_m ha).comp hq
  have hR : Tendsto (fun i => R (N i)) l atTop :=
    tendsto_atTop_mono' l (show ∀ᶠ i in l, N i ≤ R (N i) from
      (hp.eventually hr).mono fun i e => e.1) hn
  have hd : ∀ᶠ i in l, 0 < N i ∧ p i ∣ R (N i) ∧ q i ∣ R (N i) := by
    filter_upwards [hn.eventually_gt_atTop 0,hp.eventually hr,hq.eventually hr] with i u w z
    exact ⟨u,w.2,z.2⟩
  have r := refine_small ha cube hr
  have v := fine_limit hf hc hb hm hk hR hd (r.comp hp) (r.comp hq) hl
  have b := nearF_ratio (ha.eventually_gt_atTop 0)
  have y := (hu.const_mul ((1+t)^2)).add
    ((v.div_const (fisher f f'/12)).div ((b.comp hp).mul (b.comp hq)) (by norm_num))
  rw [one_mul,div_one] at y
  refine y.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0,hm.eventually_gt_atTop 0,hk.eventually_gt_atTop 0,
    hn.eventually (ha.eventually_gt_atTop 0)] with i n m k u
  exact (scale_eq (M := R (N i)) h (cube (N i)) u n m k t).symm

theorem tilt_diag (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R) (t : ℝ) :
    Tendsto (fun p : ℕ × ℕ => tiltCov f a t p.1 (R p.1) p.2 p.2)
      (nearF a) (𝓝 ((1+t)^2+1)) := by
  have q : Tendsto (fun p : ℕ × ℕ => scaledCov f a p.1 (R p.1) p.2 p.2)
      (nearF a) (𝓝 1) := by
    refine (nearF_ratio (ha.eventually_gt_atTop 0)).congr' ?_
    filter_upwards [hr,(nearF_m ha).eventually_gt_atTop 0,(nearF_n a).eventually_gt_atTop 0]
      with p h m n
    have v := matrix_var hf hc hb m (n.trans_le h.1) h.2 p.1
    rw [scaledCov,← gVar,v]
    field_simp
  have z := tilt_limit (p := Prod.snd) (q := Prod.snd) (N := Prod.fst)
    hf hc hb ha cube hr tendsto_id tendsto_id ((cross_diag hf hc hb).comp (nearF_m ha)) q t
  have h := fisher_pos hf hc hb
  rw [mul_one,div_self (by positivity)] at z
  exact z

theorem tilt_far (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R) (t : ℝ) :
    Tendsto (fun p : ℕ × ℕ × ℕ => tiltCov f a t p.1 (R p.1) p.2.1 p.2.2)
      (farF a) (𝓝 ((1+t)^2*(2/3))) := by
  have r : ∀ᶠ p in farF a, 0 < R p.1 ∧ p.2.1 ∣ R p.1 ∧ p.2.2 ∣ R p.1 := by
    filter_upwards [(farF_fst a).eventually hr,(farF_snd a).eventually hr,
      ((nearF_n a).comp (farF_fst a)).eventually_gt_atTop 0] with p u v w
    exact ⟨w.trans_le u.1,u.2,v.2⟩
  have z := tilt_limit (N := Prod.fst) (p := fun p : ℕ × ℕ × ℕ => p.2.1)
    (q := fun p => p.2.2) hf hc hb ha cube hr (farF_fst a) (farF_snd a)
    (cross_far hf hc hb ha) (covariance_far (R := fun p => R p.1) hf hc hb ha r) t
  rw [zero_div,add_zero] at z
  exact z

def gapVar (f : ℝ → ℝ) (n M m k : ℕ) (t : ℝ) :=
  gVar (tiltMat f n M m t - tiltMat f n M k t) (vec f n M m - vec f n M k)

private theorem gap_algebra {κ : Type*} [Fintype κ] (A B : Matrix κ κ ℝ) (b d : κ → ℝ) :
    gVar (A-B) (b-d) = gVar A b + gVar B d - 2*gCov A b B d := by
  rw [gVar,gCov_sub_left,gCov_comm A (A-B),gCov_comm B (A-B),
    gCov_sub_left,gCov_sub_left,gCov_comm B A,gVar,gVar]
  ring

theorem gap_limit (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R) (t : ℝ) :
    Tendsto (fun p : ℕ × ℕ × ℕ =>
      gapVar f p.1 (R p.1) p.2.1 p.2.2 t / (a p.1/(3*(p.1:ℝ)^2)))
      (farF a) (𝓝 (4+2*t+t^2)) := by
  have d := tilt_diag hf hc hb ha cube hr t
  have g := tilt_far hf hc hb ha cube hr t
  have h := (((d.comp (farF_fst a)).add (d.comp (farF_snd a))).sub
    (g.const_mul 2)).const_mul (3/2)
  rw [show (3:ℝ)/2 * (((1+t)^2+1 + ((1+t)^2+1)) - 2*((1+t)^2*(2/3))) =
    4+2*t+t^2 by ring] at h
  refine h.congr fun p => ?_
  rw [gapVar,gap_algebra]
  simp only [Function.comp_apply,tiltCov,gVar]
  ring

theorem gap_optimum (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (t : ℝ) :
    Tendsto (fun p : ℕ × ℕ × ℕ =>
      gapVar f p.1 (Nat.factorial p.1) p.2.1 p.2.2 t /
        (optimum f f' p.1/(3*(p.1:ℝ)^2)))
      (farF (optimum f f')) (𝓝 (4+2*t+t^2)) := by
  have h := fisher_pos hf hc hb
  exact gap_limit hf hc hb (optimum_top h) (optimum_cube h) (factorial_refines h) t

end OracleCount.RegularSecond.AIC.LogScore
