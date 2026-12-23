module

public import SharpCount.PerturbedSum
public import SharpRisk.LowerBound

/-! # Means of the errors of the perturbed comparison

Both errors of `tilt_sum` have small means after division by n^{1/3}, for a suitable choice of the
parameters. The order of the choices is: the length ς of short bins, the atlas, the block length M,
the merging length η, the number k of cells per unit, and n. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ}

/-- The total error is affine in H and Ω. -/
theorem totalErr_affine {a hi : ℝ} {n N T : ℕ} {ε η Q ς c δ V γ : ℝ} (ha : 0 < a) (hhi : 0 ≤ hi)
    (hε : 0 < ε) (hη : 0 < η) (hQ : 0 < Q) (hς : 0 < ς) (hδ : 0 < δ) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧
      ∀ H Ω, totalErr a hi n N T ε η Q ς c δ H V Ω γ = p*H + q*Ω + r := by
  refine ⟨(n:ℝ)^(1/3:ℝ)*(hi/N) * (1/a * (1/Q + 40*(N:ℝ)^3/(n*(c^2*ς^3)))),
    (n:ℝ)^(1/3:ℝ)*(hi/N) * (1/a^2 * (1/δ + 3/2*√(2*η)*(8*T/(ε*η^2)))),
    totalErr a hi n N T ε η Q ς c δ 0 V 0 γ, by positivity, by positivity, fun H Ω => ?_⟩
  unfold totalErr
  ring

theorem totalErr_mono {a hi : ℝ} {n N T : ℕ} {ε η Q ς c δ γ H H' V V' Ω Ω' : ℝ} (ha : 0 < a)
    (hhi : 0 ≤ hi) (hε : 0 < ε) (hη : 0 < η) (hQ : 0 < Q) (hς : 0 < ς) (hδ : 0 < δ)
    (hH : H ≤ H') (hV : V ≤ V') (hΩ : Ω ≤ Ω') :
    totalErr a hi n N T ε η Q ς c δ H V Ω γ ≤ totalErr a hi n N T ε η Q ς c δ H' V' Ω' γ := by
  unfold totalErr
  gcongr

/-- The size of the total error. -/
theorem totalErr_le {a hi : ℝ} {n N T : ℕ} {ε η ς c δ γ K w : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hT : 0 < T) (ha : 0 < a) (hhi : 0 ≤ hi) (hε : 0 < ε) (hη : 0 < η) (hς : 0 < ς)
    (hc : 0 < c) (hδ : 0 < δ) (hK : 0 ≤ K) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (h1 : (n:ℝ)^(1/3:ℝ) ≤ N*T) (h2 : (N:ℝ)*T ≤ 2*(n:ℝ)^(1/3:ℝ)) :
    totalErr a hi n N T ε η (T/ς) ς c δ (K*(n:ℝ)^(1/3:ℝ)) (ς^2) (N*w) γ ≤
      (n:ℝ)^(1/3:ℝ) * (hi/a*((K+3)*ς + 160*K/((T:ℝ)^2*(c^2*ς^3)) + 6/T) +
        hi/a^2*(δ + w/δ + 3/2*√(2*η)*(1 + 2*(T/ς) + 8*T/(ε*η^2)*w + 2*η*T^2*γ))) := by
  obtain ⟨-, hn3, -⟩ := cube_scale n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  unfold totalErr
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  set t := (n:ℝ)^(1/3:ℝ)
  have hr : t/N ≤ T := by rw [div_le_iff₀ hN']; linarith
  have hr' : (N:ℝ)/t ≤ 2/T := by rw [div_le_div_iff₀ ht hT']; exact h2
  have hr0 : 0 ≤ t/N := by positivity
  have p1 : t*(hi/N)*(1/a*(K*t/(T/ς))) ≤ t*(hi/a*(K*ς)) := by
    calc _ = t*(hi/a*(K*ς))*((t/N)/T) := by field_simp
      _ ≤ t*(hi/a*(K*ς))*1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rwa [div_le_one hT']
      _ = _ := mul_one _
  have p2 : t*(hi/N)*(1/a*(ς^2*(N/ς))) = t*(hi/a*ς) := by field_simp
  have p3 : t*(hi/N)*(1/a*(K*t*(40*(N:ℝ)^3/(n*(c^2*ς^3))))) ≤
      t*(hi/a*(160*K/((T:ℝ)^2*(c^2*ς^3)))) := by
    rw [hn3]
    calc _ = t*(hi/a*(40*K/(c^2*ς^3)))*(N/t)^2 := by field_simp
      _ ≤ t*(hi/a*(40*K/(c^2*ς^3)))*(2/T)^2 := by gcongr
      _ = _ := by field_simp; ring
  have p4 : 2*η*n/((N:ℝ)^2*T)*γ ≤ N*(2*η*T^2*γ) := by
    rw [hn3]
    calc _ = N*(2*η*γ/T)*(t/N)^3 := by field_simp
      _ ≤ N*(2*η*γ/T)*T^3 := by gcongr
      _ = _ := by field_simp
  have p5 : t*(hi/N)*(1/a^2*(N*δ + N*w/δ + 3/2*√(2*η)*(N*(1+2*(T/ς)) + 8*T/(ε*η^2)*(N*w) +
      2*η*n/((N:ℝ)^2*T)*γ))) ≤
      t*(hi/a^2*(δ + w/δ + 3/2*√(2*η)*(1 + 2*(T/ς) + 8*T/(ε*η^2)*w + 2*η*T^2*γ))) := by
    calc _ ≤ t*(hi/N)*(1/a^2*(N*δ + N*w/δ + 3/2*√(2*η)*(N*(1+2*(T/ς)) + 8*T/(ε*η^2)*(N*w) +
          N*(2*η*T^2*γ)))) := by gcongr
      _ = _ := by field_simp
  have p6 : 2*(t*(hi*(ς+3/T))*(1/a)) = t*(hi/a*(2*ς+6/T)) := by ring
  rw [mul_add (1/a), mul_add (1/a), mul_add (t*(hi/N)), mul_add (t*(hi/N)), p2, p6]
  linear_combination p1 + p3 + p5

/-- The choice of the parameters. -/
theorem tilt_params {S γ M₀ K a c ε ς₁ : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) (ha : 0 < a)
    (hc : 0 < c) (hε : 0 < ε) (hς₁ : 0 < ς₁) :
    ∃ ς δ : ℝ, 0 < ς ∧ ς ≤ 1/2 ∧ 0 < δ ∧ ∀ δ' : ℝ, 0 < δ' → ∃ m₀ : ℕ, 5 ≤ m₀ ∧ ∀ T : ℕ, m₀ ≤ T →
      3/T ≤ δ' ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 0 < k ∧ 1 ≤ ε*η*k ∧
        16/(ε*η^2)*(√(M₀*T*k)*(2*S/k)) + 160*√M₀*S*√T/T + 2*η*T*γ + ς₁/4 ≤ ς₁ ∧
        S/a*((K+3)*ς + 160*K/((T:ℝ)^2*(c^2*ς^3)) + 6/T) +
          S/a^2*(δ + √(M₀*T*k)*(2*S/k)/δ + 3/2*√(2*η)*(1 + 2*(T/ς) +
            8*T/(ε*η^2)*(√(M₀*T*k)*(2*S/k)) + 2*η*T^2*γ)) ≤ ς₁ := by
  have small {A : ℝ} (hA : 0 ≤ A) : ∃ s : ℝ, 0 < s ∧ s ≤ 1/2 ∧ A*s ≤ ς₁/8 := by
    refine ⟨min (1/2) (ς₁/8/(A+1)), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1/2) (ς₁/8/(A+1)) ≤ ς₁/8/(A+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < min (1/2) (ς₁/8/(A+1)) := by positivity
    linarith
  obtain ⟨ς, hς, hς2, h1⟩ := small (show 0 ≤ S/a*(K+3) by positivity)
  obtain ⟨δ, hδ, -, h2⟩ := small (show 0 ≤ S/a^2 by positivity)
  refine ⟨ς, δ, hς, hς2, hδ, fun δ' hδ' => ?_⟩
  have hinv : Tendsto (fun T : ℕ => ((T:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hsq : Tendsto (fun k : ℕ => √(k:ℝ)/k) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => (√(k:ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact h.congr fun k => (Real.sqrt_div_self').symm ▸ (one_div _).symm
  have t1 := hinv.const_mul 3
  have t2 := hsq.const_mul (160*√M₀*S)
  have t3 := (((hinv.pow 2).const_mul (160*K/(c^2*ς^3))).add (hinv.const_mul 6)).const_mul (S/a)
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    at t1 t2 t3
  obtain ⟨m₀, hm₀⟩ := ((t1.eventually_lt_const hδ').and ((t2.eventually_lt_const
    (show 0 < ς₁/4 by positivity)).and (t3.eventually_lt_const
      (show 0 < ς₁/4 by positivity)))).exists_forall_of_atTop
  refine ⟨max m₀ 5, le_max_right _ _, fun T hT => ?_⟩
  obtain ⟨u1, u2, u3⟩ := hm₀ T ((le_max_left _ _).trans hT)
  have hT5 : 5 ≤ T := (le_max_right _ _).trans hT
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  refine ⟨by rw [div_eq_mul_inv]; exact u1.le, ?_⟩
  -- the merging length
  have e1 : Tendsto (fun η : ℝ => 2*η*T*γ) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => 2*η*T*γ := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have e2 : Tendsto (fun η : ℝ => S/a^2*(3/2*√(2*η)*(2 + 2*(T/ς) + 2*η*T^2*γ))) (𝓝[>] 0)
      (𝓝 0) := by
    have : Continuous fun η : ℝ => S/a^2*(3/2*√(2*η)*(2 + 2*(T/ς) + 2*η*T^2*γ)) := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨η, v1, v2, v3, v4⟩ := ((e1.eventually_lt_const (show 0 < ς₁/4 by positivity)).and
    ((e2.eventually_lt_const (show 0 < ς₁/4 by positivity)).and
      ((eventually_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioi (0:ℝ)).and
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (zero_lt_one' ℝ)))))).exists
  have v3 : 0 < η := v3
  have v4 : η ≤ 1 := v4
  refine ⟨η, v3, v4, ?_⟩
  -- the cells
  have hw : Tendsto (fun k : ℕ => √(M₀*T*k)*(2*S/k)) atTop (𝓝 0) := by
    have h := hsq.const_mul (√(M₀*T)*(2*S))
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rw [Real.sqrt_mul' _ (Nat.cast_nonneg k)]; ring
  have s1 := hw.const_mul (16/(ε*η^2))
  have s2 := hw.const_mul (S/a^2/δ)
  have s3 := hw.const_mul (8*T/(ε*η^2))
  rw [mul_zero] at s1 s2 s3
  have s4 : Tendsto (fun k : ℕ => ε*η*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨k₀, hk₀⟩ := ((s1.eventually_lt_const (show 0 < ς₁/4 by positivity)).and
    ((s2.eventually_lt_const (show 0 < ς₁/8 by positivity)).and
    ((s3.eventually_lt_const one_pos).and
      ((s4.eventually_ge_atTop 1).and (eventually_gt_atTop 0))))).exists_forall_of_atTop
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨w1, w2, w3, w4, w5⟩ := hk₀ k hk
  set w := √(M₀*T*k)*(2*S/k)
  have hw0 : 0 ≤ w := by positivity
  refine ⟨w5, w4, ?_, ?_⟩
  · rw [mul_div_assoc]; linarith
  · have x1 : S/a^2*(3/2*√(2*η)*(1 + 2*(T/ς) + 8*T/(ε*η^2)*w + 2*η*T^2*γ)) ≤
        S/a^2*(3/2*√(2*η)*(2 + 2*(T/ς) + 2*η*T^2*γ)) := by
      gcongr ?_*(?_*?_)
      linarith
    have x2 : 160*K/((T:ℝ)^2*(c^2*ς^3)) = 160*K/(c^2*ς^3)*((T:ℝ)⁻¹)^2 := by field_simp
    have x3 : S/a^2*(w/δ) = S/a^2/δ*w := by ring
    rw [x2, div_eq_mul_inv 6 (T:ℝ)]
    linear_combination x1 + h1 + h2 + u3 + v2 + w2 + x3 + hς₁/8

end OracleCount.SharpCount
