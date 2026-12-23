module

public import PhiFinite.SlopesMean

/-! # Step 2: the slopes of two nearly optimal partitions agree

Section 8 of `oracle/notes/phi-law-finite.md`. The order of the choices is t, τ, γ, N, a, x, δ₀, L.
A block has 2a² intervals of H cells, and the pins are flat up to 2aH cells. So the zones of the
pins have the share 4N/a, and the blocks with long bins the share K/a. -/

open MeasureTheory ProbabilityTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

/-- The eight terms of `path_mean`. Here h = Hδ, j is the number of the blocks, l the length and
η the bound that is wanted. -/
theorem eight_terms {C t τ γ q x A η r₁ h j l a N E E' : ℝ} (hC : 0 < C) (ht : 0 < t) (hτ : 0 < τ)
    (hγ : 0 < γ) (hq : 0 ≤ q) (hA : 0 < A) (hr : 0 < r₁) (hh : r₁/2 ≤ h) (hh1 : h ≤ 1)
    (hj : 0 ≤ j) (hl : 0 ≤ l) (ha : 1 ≤ a) (hN : 0 < N) (hjl : j*(2*a^2*h) ≤ l)
    (c1 : 8*(C*t) ≤ η*r₁) (c2 : 16*a^2*x ≤ η*t) (c3 : 192*γ ≤ η*r₁*t) (c4 : 16*A*τ ≤ η)
    (c5 : 8*a^2 ≤ η*τ*l) (c6 : 16*N ≤ η*τ*a) (c7 : 8*q ≤ η*τ) (c8 : 1920*A ≤ η*τ*r₁^2*a)
    (hE : E ≤ x*l) (hE' : E' ≤ x*l) {F F' : ℝ} (hF : F ≤ A*l) (hF' : F' ≤ A*l) :
    (j*(2*a^2*(C*t^2)) + 2*a^2*(E + E' + 24*γ*j))/(2*t) +
      h*(2*a^2 + 2*(4*N*a)*j + 2*a^2*(2*(j*q) +
        12*(1/((a*h)^2*(2*a^2*h)) + 2/(a*h)^3)*(F + F')))/(2*τ) + τ*(F + F') ≤ η*l := by
  have h0 : 0 < h := by linarith
  have ha0 : 0 < a := by linarith
  -- the number of the intervals in the blocks
  have hjb : j*(2*a^2)*r₁ ≤ 2*l := by
    have : j*(2*a^2)*(r₁/2) ≤ j*(2*a^2)*h := by gcongr
    linarith
  have t1 : j*(2*a^2*(C*t^2))/(2*t) ≤ η*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : j*(2*a^2)*r₁*(8*(C*t)) ≤ 2*l*(8*(C*t)) := by gcongr
    have h2 : 2*l*(8*(C*t)) ≤ 2*l*(η*r₁) := by gcongr
    have h3 : r₁*(j*(2*a^2*(C*t^2))) ≤ r₁*(η*l/8*(2*t)) := by nlinarith
    exact le_of_mul_le_mul_left h3 hr
  have t2 : 2*a^2*(E + E')/(2*t) ≤ η*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2*a^2*(E+E') ≤ 2*a^2*(x*l+x*l) := by gcongr
    have h2 : 16*a^2*x*l ≤ η*t*l := by gcongr
    linarith
  have t3 : 2*a^2*(24*γ*j)/(2*t) ≤ η*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : j*(2*a^2)*r₁*(192*γ) ≤ 2*l*(192*γ) := by gcongr
    have h2 : 2*l*(192*γ) ≤ 2*l*(η*r₁*t) := by gcongr
    have h3 : r₁*(2*a^2*(24*γ*j)) ≤ r₁*(η*l/8*(2*t)) := by nlinarith
    exact le_of_mul_le_mul_left h3 hr
  have t4 : τ*(F+F') ≤ η*l/8 := by
    have h1 : τ*(F+F') ≤ τ*(A*l+A*l) := by gcongr
    have h2 : 16*A*τ*l ≤ η*l := by gcongr
    linarith
  have t5 : h*(2*a^2)/(2*τ) ≤ η*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : h*(2*a^2) ≤ 1*(2*a^2) := by gcongr
    linarith
  have t6 : h*(2*(4*N*a)*j)/(2*τ) ≤ η*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : j*(2*a^2*h)*(16*N) ≤ l*(16*N) := by gcongr
    have h2 : l*(16*N) ≤ l*(η*τ*a) := by gcongr
    have h3 : a*(h*(2*(4*N*a)*j)) ≤ a*(η*l/8*(2*τ)) := by nlinarith
    exact le_of_mul_le_mul_left h3 ha0
  have t7 : h*(2*a^2*(2*(j*q)))/(2*τ) ≤ η*l/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : j*(2*a^2*h)*(8*q) ≤ l*(8*q) := by gcongr
    have h2 : l*(8*q) ≤ l*(η*τ) := by gcongr
    linarith
  have t8 : h*(2*a^2*(12*(1/((a*h)^2*(2*a^2*h)) + 2/(a*h)^3)*(F+F')))/(2*τ) ≤ η*l/8 := by
    have e : h*(2*a^2*(12*(1/((a*h)^2*(2*a^2*h)) + 2/(a*h)^3)*(F+F'))) =
        (12/a + 48)/(a*h^2)*(F+F') := by field_simp; ring
    have h1 : (12/a + 48)/(a*h^2) ≤ 240/(a*r₁^2) := by
      have h2 : 12/a ≤ 12 := div_le_self (by norm_num) ha
      have h3 : (r₁/2)^2 ≤ h^2 := by gcongr
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (12/a+48)*(a*r₁^2) ≤ (12+48)*(a*r₁^2) := by gcongr
        _ = 240*(a*(r₁/2)^2) := by ring
        _ ≤ _ := by gcongr
    have h2 : (12/a + 48)/(a*h^2)*(F+F') ≤ 240/(a*r₁^2)*(A*l+A*l) :=
      (mul_le_mul_of_nonneg_left (add_le_add hF hF') (by positivity)).trans
        (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [e, div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h3 : 1920*A*l ≤ η*τ*r₁^2*a*l := by gcongr
    linarith
  have e : (j*(2*a^2*(C*t^2)) + 2*a^2*(E + E' + 24*γ*j))/(2*t) +
      h*(2*a^2 + 2*(4*N*a)*j + 2*a^2*(2*(j*q) +
        12*(1/((a*h)^2*(2*a^2*h)) + 2/(a*h)^3)*(F + F')))/(2*τ) + τ*(F + F') =
      j*(2*a^2*(C*t^2))/(2*t) + 2*a^2*(E + E')/(2*t) + 2*a^2*(24*γ*j)/(2*t) + τ*(F+F') +
      h*(2*a^2)/(2*τ) + h*(2*(4*N*a)*j)/(2*τ) + h*(2*a^2*(2*(j*q)))/(2*τ) +
      h*(2*a^2*(12*(1/((a*h)^2*(2*a^2*h)) + 2/(a*h)^3)*(F+F')))/(2*τ) := by ring
  rw [e]
  linarith

/-- **Step 2.** Two partitions with a small mean excess have nearly the same mean slopes. They are
any functions of the path. A bounds the mean cost and x the mean excess, per unit length. -/
theorem slopes_agree : ∀ ϑ r₁ A : ℝ, 0 < ϑ → 0 < r₁ → r₁ ≤ 1 → 0 < A →
    ∃ x δ₀ L : ℝ, 0 < x ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m H : ℕ) (π π' : (ℕ → ℝ) → Finset ℕ), 0 < δ → δ ≤ δ₀ → r₁/2 ≤ H*δ → H*δ ≤ r₁ →
      L ≤ δ*m → (∀ g, Part (π g) m) → (∀ g, Part (π' g) m) →
      (∀ P, MeasurableSet {g | π g = P}) → (∀ P, MeasurableSet {g | π' g = P}) →
      Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw →
      Integrable (fun g => tot (cst δ (path δ g)) (π' g) 0 m) gaussLaw →
      ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw ≤ A * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw ≤ A * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw ≤ x * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw ≤ x * (δ*m) →
        Integrable (fun g => cellDiff δ (path δ g) (π g) (π' g) H (m/H)) gaussLaw ∧
          ∫ g, cellDiff δ (path δ g) (π g) (π' g) H (m/H) ∂gaussLaw ≤ ϑ * (δ*m) := by
  intro ϑ r₁ A hϑ hr hr1 hA
  obtain ⟨C, hC, hmean⟩ := path_mean
  -- the constants
  obtain ⟨η, hη⟩ : ∃ η, η = ϑ*(r₁/2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨t, ht, ht1, c1⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ 8*(C*t) ≤ η*r₁ := by
    refine ⟨min 1 (η*r₁/(8*C)), by positivity, min_le_left _ _, ?_⟩
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (η*r₁/(8*C)))
    linarith
  obtain ⟨τ, hτ, c4⟩ : ∃ τ, 0 < τ ∧ 16*A*τ ≤ η :=
    ⟨η/(16*A), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨γ, hγ, hγ1, c3⟩ : ∃ γ, 0 < γ ∧ γ ≤ 1/64 ∧ 192*γ ≤ η*r₁*t := by
    refine ⟨min (1/64) (η*r₁*t/192), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1/64) (η*r₁*t/192)
    linarith
  obtain ⟨p, δ₁, hp, hδ₁, -, hflat⟩ := flat_prob hγ hγ1
  have hp1 : p ≤ 1 := (hflat δ₁ hδ₁ le_rfl 0 0 le_rfl).trans measureReal_le_one
  obtain ⟨N, hN, c7⟩ : ∃ N : ℕ, 0 < N ∧ 8*(1-p)^N ≤ η*τ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η*τ/8 by positivity)
      (show 1-p < 1 by linarith)
    refine ⟨n+1, n.succ_pos, ?_⟩
    have : (1-p)^(n+1) ≤ (1-p)^n :=
      pow_le_pow_of_le_one (by linarith) (by linarith) n.le_succ
    linarith
  obtain ⟨a, ha⟩ := exists_nat_ge
    (1 + 1/r₁ + 4*N + 16*N/(η*τ) + 1920*A/(η*τ*r₁^2))
  have q1 : 0 < 1/r₁ := by positivity
  have q2 : (0:ℝ) ≤ 16*N/(η*τ) := by positivity
  have q3 : 0 ≤ 1920*A/(η*τ*r₁^2) := by positivity
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha1 : (1:ℝ) ≤ a := by linarith
  have har : 1 ≤ a*r₁ := by
    have : 1/r₁ ≤ a := by linarith
    rwa [div_le_iff₀ hr] at this
  have haN : 4*N ≤ a := by
    have : (4*N : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have c6 : 16*N ≤ η*τ*a := by
    have : 16*N/(η*τ) ≤ a := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have c8 : 1920*A ≤ η*τ*r₁^2*a := by
    have : 1920*A/(η*τ*r₁^2) ≤ a := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have ha0 : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith)
  obtain ⟨x, hx, c2⟩ : ∃ x, 0 < x ∧ 16*(a:ℝ)^2*x ≤ η*t :=
    ⟨η*t/(16*a^2), by positivity, le_of_eq (by field_simp)⟩
  refine ⟨x, min δ₁ (min (1/128) (γ/2)), 8*a^2/(η*τ), hx, by positivity,
    fun δ m H π π' hδ hδ0 hh hh1 hL hπ hπ' hm hm' hF hF' eF eF' eE eE' => ?_⟩
  have d1 : δ ≤ δ₁ := hδ0.trans (min_le_left _ _)
  have d2 : δ ≤ 1/128 := (hδ0.trans (min_le_right _ _)).trans (min_le_left _ _)
  have d3 : δ ≤ γ/2 := (hδ0.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hh0 : 0 < H*δ := by linarith
  have hH : 0 < H := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hh0; exact hh0.false
  have c5 : 8*(a:ℝ)^2 ≤ η*τ*(δ*m) := by
    rw [div_le_iff₀ (by positivity)] at hL
    linarith
  -- the guard
  obtain ⟨G, hGe⟩ : ∃ G, G = ⌊γ/δ⌋₊ := ⟨_, rfl⟩
  have hG1 : G*δ ≤ γ := by
    have : (G:ℝ) ≤ γ/δ := by rw [hGe]; exact Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hδ] at this
  have hG : γ/2 ≤ G*δ := by
    have : γ/δ < G + 1 := by rw [hGe]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hah : 1/2 ≤ a*(H*δ) := by
    calc 1/2 ≤ a*(r₁/2) := by linarith
      _ ≤ _ := by gcongr
  have hGΛ : 2*G ≤ 2*(a*H) := by
    have h1 : (G:ℝ)*δ ≤ (a*H : ℕ)*δ := by push_cast; linarith
    have h2 : (G:ℝ) ≤ (a*H : ℕ) := le_of_mul_le_mul_right h1 hδ
    have h3 : G ≤ a*H := by exact_mod_cast h2
    omega
  -- the blocks
  have hq : ∀ c, gaussLaw.real (NoPin δ γ (2*(a*H)) N c) ≤ (1-p)^N := fun c =>
    no_pin (fun c hc => hflat δ hδ d1 _ c hc) hp1 c N
  have hz : 2*(4*N*a) ≤ 2*(a*a) := by
    have := Nat.mul_le_mul_right a haN
    omega
  obtain ⟨hi, hb⟩ := hmean δ γ t τ ((1-p)^N) G (2*(a*H)) N H (2*(a*a)) (4*N*a) m π π' hδ d2 hγ hγ1
    hG hG1 hGΛ hN (even_two_mul _) hH (hh1.trans hr1) (by positivity) (even_two_mul _) hz (by ring)
    ht ht1 hτ hq hπ hπ' hm hm' hF hF'
  have hJ : ((m/H/(2*(a*a)) : ℕ) : ℝ)*(2*(a:ℝ)^2*(H*δ)) ≤ δ*m := by
    have h1 : m/H/(2*(a*a))*(2*(a*a))*H ≤ m :=
      (Nat.mul_le_mul_right H (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
    have h2 : ((m/H/(2*(a*a)) : ℕ) : ℝ)*(2*(a*a))*H ≤ m := by exact_mod_cast h1
    calc _ = δ*(((m/H/(2*(a*a)) : ℕ) : ℝ)*(2*(a*a))*H) := by ring
      _ ≤ _ := by gcongr
  have key := eight_terms (N := N) hC ht hτ hγ (pow_nonneg (by linarith) N) hA hr hh
    (hh1.trans hr1) (Nat.cast_nonneg (m/H/(2*(a*a)))) (by positivity) ha1 (by linarith) hJ c1 c2 c3
    c4 c5 c6 c7 c8 eE eE' eF eF'
  have hD (g : ℕ → ℝ) : cellDiff δ (path δ g) (π g) (π' g) H (m/H) =
      (∑ k ∈ Finset.range (m/H), |cellSlope δ (path δ g) (π g) (k*H) H -
        cellSlope δ (path δ g) (π' g) (k*H) H|) / (H*δ) := by
    rw [cellDiff, Finset.sum_div]
  simp only [hD]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ hh0]
  refine hb.trans (le_trans (le_of_eq ?_) (key.trans ?_))
  · push_cast
    have e1 : (2*(a*H)*δ/2 : ℝ) = a*(H*δ) := by ring
    have e2 : (2*(a*a)*H*δ : ℝ) = 2*a^2*(H*δ) := by ring
    rw [e1, e2]
    ring
  · rw [hη]
    calc ϑ*(r₁/2)*(δ*m) = ϑ*(δ*m)*(r₁/2) := by ring
      _ ≤ _ := by gcongr

end OracleCount.PhiFinite
