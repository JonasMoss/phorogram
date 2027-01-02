module

public import GridMiddle.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

/-- Compare the radius to logarithms uniformly over the grid range. -/
theorem log_slack {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r → (log n)^2 ≤ r →
    2048*(1+2*log n) ≤ θ*r ∧ (n:ℝ)^2*exp (-4*(r/16)) ≤ ε := by
  let d := min (θ/8192) (1/16)
  have hd : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max (4096/θ) (-8*log ε)),
    ht.eventually_ge_atTop (1/d), ht.eventually_ge_atTop 1,eventually_ge_atTop 1]
    with n hlarge hd' h1 hn1 r hr hg
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hlog : log n ≤ d*r := by
    have h2 := (div_le_iff₀ hd).mp hd'
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ log n),
      mul_le_mul_of_nonneg_left hg hd.le]
  obtain ⟨h2,h3⟩ := max_le_iff.mp (hlarge.trans ((le_self_pow₀ h1 two_ne_zero).trans hg))
  rw [div_le_iff₀ hθ] at h2
  constructor
  · linarith only [hlog,h2,mul_le_mul_of_nonneg_right (min_le_left (θ/8192) (1/16)) hr.le,
      show d*r = min (θ/8192) (1/16)*r from rfl]
  · calc _ = exp (2*log n + -4*(r/16)) := by
           rw [exp_add,two_mul,exp_add,exp_log hn0,sq]
         _ ≤ exp (log ε) := exp_le_exp.mpr (by
           have h := mul_le_mul_of_nonneg_right (show d ≤ 1/16 from min_le_right _ _) hr.le
           linarith)
         _ = ε := exp_log hε

/-- Choose the auxiliary width so every remaining denominator has
K ν r² > 16 T. Rounding the length down preserves the original tolerance. -/
theorem cover_parameters {n G Q : ℕ} {θ K T M h radius : ℝ}
    (hn : 4 ≤ n) (hg : 0 < G) (hsq : G ≤ n^2)
    (ht : 1 ≤ T) (htn : (n:ℝ) = T^3) (hcoarse : K*T^2 ≤ G)
    (hθ : 0 < θ) (hk : 1 ≤ K) (hkθ : 512*(M+1) ≤ θ*K)
    (hh : 128 ≤ radius) (hr : radius ≤ h*Q)
    (hlog : 2048*(1+2*log n) ≤ θ*radius) :
    ∃ β : ℝ, ∃ W : ℕ, 0 < β ∧ β^2 = K*((n:ℝ)/G)/T ∧
      64 ≤ β*W ∧ β*W ≤ h*Q ∧
      256*G/(β*W)*(1+log (⌊4/β⌋₊:ℝ)) +
        128*((n:ℝ)/G)*(M/T)*G/β^2 + 128*((n:ℝ)/G)/β^2 ≤ θ*G := by
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hg0 : (0:ℝ) < G := by exact_mod_cast hg
  have ht0 : 0 < T := by linarith
  have hk0 : 0 < K := by linarith
  let β := √(K*((n:ℝ)/G)/T)
  have hb : 0 < β := by unfold β; positivity
  have he : β^2 = K*((n:ℝ)/G)/T := sq_sqrt (by positivity)
  have he' : β^2*(G:ℝ) = K*T^2 := by rw [he,htn]; field_simp
  have hb1 : β ≤ 1 := by
    have h1 : β^2 ≤ 1 := (mul_le_mul_iff_left₀ hg0).mp (by rw [he',one_mul]; exact hcoarse)
    nlinarith only [h1]
  have hTG : T ≤ G := calc
    T ≤ T^2 := le_self_pow₀ ht two_ne_zero
    _ ≤ K*T^2 := le_mul_of_one_le_left (sq_nonneg _) hk
    _ ≤ _ := hcoarse
  have hbn : 1 ≤ β*n := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [one_pow,mul_pow]
    calc (1:ℝ) ≤ K*T^2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ ht)
         _ = β^2*G := he'.symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hsq) (sq_nonneg _)
  have hR : (⌊4/β⌋₊:ℝ) ≤ (n:ℝ)^2 := by
    refine (Nat.floor_le (by positivity)).trans ((div_le_iff₀ hb).mpr ?_)
    linarith only [hn4,mul_le_mul_of_nonneg_right hbn hn0.le]
  have hR0 : 0 < (⌊4/β⌋₊:ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr ((le_div_iff₀ hb).mpr (by linarith))
  have hRlog : log (⌊4/β⌋₊:ℝ) ≤ 2*log n := by
    simpa [log_pow] using log_le_log hR0 hR
  let W := ⌊h*Q/β⌋₊
  have hW : β*W ≤ h*Q := by
    rw [mul_comm,← le_div_iff₀ hb]
    exact Nat.floor_le (div_nonneg (by linarith) hb.le)
  have hW' : radius ≤ 2*(β*W) := by
    have hw : h*Q/β < (W:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hb] at hw
    linarith
  refine ⟨β,W,hb,he,by linarith,hW,?_⟩
  have h1 : 256*G/(β*W)*(1+log (⌊4/β⌋₊:ℝ)) ≤ θ*G/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < β*W)]
    have h : 1024*(1+log (⌊4/β⌋₊:ℝ)) ≤ θ*(β*W) := by
      linarith only [hRlog,hlog,mul_le_mul_of_nonneg_left hW' hθ.le]
    linarith only [mul_le_mul_of_nonneg_right h hg0.le]
  have h2 : 128*((n:ℝ)/G)*(M/T)*G/β^2 + 128*((n:ℝ)/G)/β^2 ≤ θ*G/4 := by
    rw [← add_div,he]
    field_simp
    linarith only [hTG,mul_le_mul_of_nonneg_right hkθ hg0.le]
  linarith only [h1,h2,mul_pos hθ hg0]

/-- The short transfer window has mass between radius/32 and radius/16.
Its length times T² is comparable from below to the required site count. -/
theorem transfer_parameters {n G Q : ℕ} {T h l lam : ℝ}
    (w : Scale n G Q T h l lam) (hl : 32 ≤ l) (hlam : 2 ≤ lam)
    (hn : (n:ℝ) = T^3) (ht : 0 < T) (hg : 0 < G) :
    let radius := √((n:ℝ)/G)*√(Q:ℝ)
    radius ≤ T ∧ radius ≤ h*Q ∧ ∃ b : ℕ, b ≤ Q ∧
      (n:ℝ)*(b/(G:ℝ)) ≤ radius/16 ∧ Q*√(T*G/Q) ≤ 32*T^2*b := by
  intro r
  let ν := (n:ℝ)/G
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hv : 0 < ν := by unfold ν; positivity
  have hq : (0:ℝ) < Q := by exact_mod_cast w.pos
  have hr : 128 ≤ r := by linarith only [hlam,show 64*lam ≤ r from w.height]
  have hr0 : 0 < r := by linarith
  have he : r^2 = ν*Q := by unfold r; rw [mul_pow,sq_sqrt hv.le,sq_sqrt hq.le]
  have htq : T*Q ≤ G := by
    have hh := sq_le_sq₀ ht.le (sqrt_nonneg (T*G/Q)) |>.mpr
      (show T ≤ √(T*G/Q) from (le_mul_of_one_le_left ht.le (by linarith : 1 ≤ lam)).trans w.time)
    rw [sq_sqrt (by positivity),le_div_iff₀ hq] at hh
    exact (mul_le_mul_iff_right₀ ht).mp (by linarith only [hh])
  refine ⟨?_,?_,?_⟩
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) ht.le ?_
    rw [he,show ν = T^3/G by unfold ν; rw [hn],div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left htq (sq_nonneg T)]
  · have hh := mul_le_mul_of_nonneg_right w.one hr0.le
    have heq : √((Q:ℝ)/ν)*r = Q := by
      unfold r
      rw [sqrt_div hq.le,show (n:ℝ)/G = ν from rfl]
      have hs := sq_sqrt hq.le
      field_simp
      exact hs
    change 1*r ≤ h*√((Q:ℝ)/ν)*r at hh
    rwa [one_mul,mul_assoc,heq] at hh
  let b := ⌈r/(32*ν)⌉₊
  have hmesh : 32*ν ≤ r := (mul_le_mul_of_nonneg_right hl hv.le).trans w.mesh
  have hb : ν*b ≤ r/16 := by
    have hb' : (b:ℝ) < r/(32*ν)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hb'
    linarith
  refine ⟨b,?_,?_,?_⟩
  · have : (b:ℝ) ≤ Q := (mul_le_mul_iff_right₀ hv).mp (by nlinarith only [hb,hr,he])
    exact_mod_cast this
  · unfold ν at hb
    convert hb using 1
    ring
  · have heq : (Q:ℝ)*√(T*G/Q)*ν = r*T^2 := by
      have hsq : ((Q:ℝ)*√(T*G/Q)*ν)^2 = (r*T^2)^2 := by
        rw [mul_pow,mul_pow,sq_sqrt (by positivity),mul_pow,he]
        unfold ν
        rw [hn]
        field_simp
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have hb' : r ≤ (b:ℝ)*(32*ν) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    apply (mul_le_mul_iff_left₀ hv).mp
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg T)]

end OracleCount.GridMiddle
