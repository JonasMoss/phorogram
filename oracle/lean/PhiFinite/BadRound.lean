module

public import PhiFinite.BadMass
public import PhiFinite.RoundMass
public import PhiFinite.RoundMove

/-! # The price of the knots that are not good

Stage 8, part C, in `oracle/notes/phi-law-finite.md`, 9.3. `bad_point` and the bounds for the masses
give `bad_path` for one path, and here is the mean and the choice of the constants. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ ρ₁ ρ₅ B Y a c d t : ℝ} {b g : ℕ → ℝ} {M : ℕ}

theorem lmean_add {f f' : (ℕ → ℝ) → ℝ} {r r' : ℝ} (hf : Measurable f) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : ∫⁻ g, ENNReal.ofReal (f g) ∂gaussLaw ≤ ENNReal.ofReal r)
    (h' : ∫⁻ g, ENNReal.ofReal (f' g) ∂gaussLaw ≤ ENNReal.ofReal r') :
    ∫⁻ g, ENNReal.ofReal (f g + f' g) ∂gaussLaw ≤ ENNReal.ofReal (r + r') := by
  rw [ENNReal.ofReal_add hr hr']
  refine (lintegral_mono fun g => ENNReal.ofReal_add_le).trans ?_
  rw [lintegral_add_left hf.ennreal_ofReal]
  exact add_le_add h h'

theorem lmean_mul {f : (ℕ → ℝ) → ℝ} {r x : ℝ} (hx : 0 ≤ x)
    (h : ∫⁻ g, ENNReal.ofReal (f g) ∂gaussLaw ≤ ENNReal.ofReal r) :
    ∫⁻ g, ENNReal.ofReal (x * f g) ∂gaussLaw ≤ ENNReal.ofReal (x * r) := by
  simp only [ENNReal.ofReal_mul hx]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h _

open scoped Classical in
/-- All knots that are not good, for one path. -/
theorem bad_path (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b) (g : ℕ → ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hρ₅ : 0 < ρ₅) (hρ : ρ₅ ≤ ρ₁) (ht : 0 < t) (hB : B = √e/(2*ρ₅))
    (hBt : 2/B ≤ t) (h1 : B * √δ ≤ ρ₅) (h2 : B * √δ ≤ d) (hd : 0 < d) (hY : 0 < Y)
    (hm : ∀ i p j, Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) p j →
      moveMain δ g i p j ≤ √δ * (a * (δ * ((j:ℝ) - i)) +
        c * (δ * ((j:ℝ) - i) * (1 + g (p-1)^4)))) :
    knotSum (pts (finCost δ e b g) M)
        (fun i p j => if GoodKnot δ ρ t (3/2*Y) Y g i p j then 0 else moveMain δ g i p j) ≤
      √δ * ((c + 2*t/ρ₁) * knotSum (pts (finCost δ e b g) M)
          (fun i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) +
        a * (2 * shortLen δ ρ₁ (pts (finCost δ e b g) M) +
          (Y/t * shortKink δ ρ g (pts (finCost δ e b g) M) +
            (2 * (Y * (1 + pairCount δ ρ₅ d (pts (finCost δ e b g) M))) +
              864/Y^2 * opt (finCost δ e b g) M)))) := by
  have hB0 : 0 < B := by have := Real.sqrt_pos.2 he; rw [hB]; positivity
  have hρ₁ := hρ₅.trans_le hρ
  have k1 := mass_steep hδ he he1 hY hb g M
  have k2 := mass_short (ρ := ρ₁) hδ (pts (finCost δ e b g) M)
  have k3 : shortKink δ ρ g (pts (finCost δ e b g) M) = _ :=
    kinkSum_ifs hδ g _ fun i p j => δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ
  have k4 := mass_pair_left hδ he he1 hY hb g M h1 h2 hB hd
  have k5 := mass_pair_right hδ he he1 hY hb g M h1 h2 hB hd
  have k6 := knotSum_le (P := pts (finCost δ e b g) M)
    (f := fun i p j => if GoodKnot δ ρ t (3/2*Y) Y g i p j then 0 else moveMain δ g i p j)
    (f' := fun i p j => √δ * ((c + 2*t/ρ₁) * (δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) + a * (
      (if Y < δ * ((j:ℝ) - i) ∨ Y * √δ < |MeshExcess.slope g i p| ∨
        Y * √δ < |MeshExcess.slope g p j| then δ * ((j:ℝ) - i) else 0) +
      (if δ * ((p:ℝ) - i) < ρ₁ ∧ δ * ((j:ℝ) - p) < ρ₁ then δ * ((j:ℝ) - i) else 0) +
      Y/t * (if δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ then |kink δ g i p j| else 0) +
      (if δ * ((j:ℝ) - i) ≤ Y ∧ δ * ((p:ℝ) - i) < B * √δ ∧ ρ₅ ≤ δ * ((j:ℝ) - p)
        then δ * ((j:ℝ) - i) else 0) +
      (if δ * ((j:ℝ) - i) ≤ Y ∧ δ * ((j:ℝ) - p) < B * √δ ∧ ρ₅ ≤ δ * ((p:ℝ) - i)
        then δ * ((j:ℝ) - i) else 0)))) fun i p j l1 l2 => by
    by_cases l3 : GoodKnot δ ρ t (3/2*Y) Y g i p j
    · rw [ite_eq_left l3]
      have h3 : 0 < δ * ((j:ℝ) - i) := mul_pos hδ (len_pos (l1.2.2.1.trans l2.2.2.1))
      have h4 : 0 ≤ 2*t/ρ₁ := by positivity
      have h5 : 0 ≤ Y/t := by positivity
      split_ifs <;> positivity
    · rw [ite_eq_right l3]
      exact bad_point hδ he he1 hb l1 l2 ha hc hB0 hBt hρ₁ hρ ht h1 hY (hm i p j l1 l2) l3
  rw [knotSum_mul, knotSum_add, knotSum_mul, knotSum_mul, knotSum_add, knotSum_add, knotSum_add,
    knotSum_add, knotSum_mul, ← k3] at k6
  refine k6.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ ha)) (Real.sqrt_nonneg _))
  linarith

theorem bad_round : ∀ e ζ : ℝ, 0 < e → e ≤ 1 → 0 < ζ →
    ∃ ρ σ U Y δ₀ L : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 < U ∧ 0 < Y ∧ 0 < δ₀ ∧ 1 ≤ L ∧
    ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → L ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
        if GoodKnot δ ρ σ U Y g i p j then 0 else moveMain δ g i p j)) ∂gaussLaw ≤
          ENNReal.ofReal (ζ * √δ * (δ*M)) := by
  intro e ζ he he1 hζ
  have hse : 0 < √e := Real.sqrt_pos.2 he
  obtain ⟨K, hK, hmass⟩ := knot_mass
  obtain ⟨δ₁, hδ₁, hmass⟩ := hmass e he he1
  obtain ⟨K', hK', hmove⟩ := move_mass
  obtain ⟨A, hA⟩ : ∃ A, A = K/e := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨k, hk⟩ : ∃ k, k = K'/√e := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  -- the constants
  obtain ⟨x, hx, hxl⟩ := small_all [1, ζ/(8*k*A)] (by simp; positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hxl
  obtain ⟨hx1, hx2⟩ := hxl
  have hcA : k*x*A ≤ ζ/8 := by
    rw [le_div_iff₀ (by positivity)] at hx2; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = k*(1/x) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 + 27648*a/ζ := ⟨_, rfl⟩
  have hq : 0 < 27648*a/ζ := by positivity
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hYs : a*(864/Y^2*4) ≤ ζ/8 := by
    have h1 : 27648*a/ζ ≤ Y^2 := by nlinarith
    rw [div_le_iff₀ hζ] at h1
    have h2 : a*(864/Y^2*4) = 3456*a/Y^2 := by ring
    rw [h2, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨ρ₁, δ₂, hρ₁, hδ₂, hlen⟩ := short_len_rare e (ζ/(16*a)) he he1 (by positivity)
  obtain ⟨t, ht⟩ : ∃ t, t = ζ*ρ₁/(16*A) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htA : 2*t/ρ₁*A = ζ/8 := by rw [ht]; field_simp; norm_num
  obtain ⟨ρ₅, hρ₅, hρl⟩ := small_all [ρ₁, 1, t*√e/4] (by simp [hρ₁]; positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hρl
  obtain ⟨B, hB⟩ : ∃ B, B = √e/(2*ρ₅) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hBt : 2/B ≤ t := by
    have h1 := hρl.2.2
    rw [hB, div_div_eq_mul_div, div_le_iff₀ hse]; linarith
  obtain ⟨ρ, δ₃, hρ, hδ₃, hkink⟩ := short_kinks_rare e (ζ*t/(8*a*Y)) he he1 (by positivity)
  obtain ⟨d, δ₄, hd, hδ₄, hpair⟩ := clusters_rare e ρ₅ (ζ/(16*a*Y)) he he1 hρ₅ hρl.2.1
    (by positivity)
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, δ₄, 1/8, (ρ₅/B)^2, (d/B)^2]
    (by simp [hδ₁, hδ₂, hδ₃, hδ₄]; constructor <;> positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hδl
  refine ⟨ρ, t, 3/2*Y, Y, δ₀, 1 + 16*a*Y/ζ, hρ, ht0, by positivity, hY0, hδ₀,
    le_add_of_nonneg_right (by positivity), fun δ M S hδ hδ' hM hL hS => ?_⟩
  have hq' : 0 < 16*a*Y/ζ := by positivity
  have hl : 1 ≤ δ*(M:ℝ) := by linarith
  have h0 : 0 < δ*(M:ℝ) := by linarith
  have hLs : a*(2*Y) ≤ ζ/8*(δ*M) := by
    have h1 : 16*a*Y/ζ ≤ δ*M := by linarith
    rw [div_le_iff₀ hζ] at h1; linarith
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hBs {y : ℝ} (hy : 0 < y) (h : δ₀ ≤ (y/B)^2) : B * √δ ≤ y := by
    have h1 : √δ ≤ y/B := Real.sqrt_le_iff.2 ⟨by positivity, hδ'.trans h⟩
    rw [le_div_iff₀ hB0] at h1; linarith
  have hsite (g : ℕ → ℝ) : Site (wall δ e S M g) := wall_site hδ he hS M g
  -- the means
  have e1 := hmass δ M S hδ (hδ'.trans m1) hM hl hS
  rw [← hA] at e1
  have e2 := hlen δ M S hδ (hδ'.trans m2) hM hl hS
  have e3 := hkink δ M S hδ (hδ'.trans m3) hM hl hS
  have e4 := hpair δ M S hδ (hδ'.trans m4) hM hl hS
  have e5 := mean_price hδ (hδ'.trans m5) he he1 hM hl (b := fun g => wall δ e S M g) hsite
  simp only [← ENNReal.ofReal_natCast] at e4
  have n1 : Measurable fun g => knotSum (chain δ e S M g)
      fun i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4) :=
    knotSum_chain_measurable δ e S M (f := fun g i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4))
      fun i p j => by fun_prop
  have n4 : Measurable fun g =>
      (pairCount δ ρ₅ d (pts (finCost δ e (wall δ e S M g) g) M) : ℝ) :=
    (measurable_of_countable _).comp (pairCount_measurable δ e ρ₅ d S M)
  have e0 : ∫⁻ _g : ℕ → ℝ, ENNReal.ofReal 1 ∂gaussLaw ≤ ENNReal.ofReal 1 := by
    rw [lintegral_const, measure_univ, mul_one]
  have f4 := lmean_mul zero_le_two (lmean_mul hY0.le
    (lmean_add (f := fun _ => 1) measurable_const zero_le_one (by positivity) e0 e4))
  have f5 := lmean_mul (x := 864/Y^2) (by positivity) e5
  have f3 := lmean_mul (x := Y/t) (by positivity) e3
  have f2 := lmean_mul (x := 2) (by positivity) e2
  have s4 := lmean_add (((n4.const_add 1).const_mul Y).const_mul 2) (by positivity)
    (by positivity) f4 f5
  have s3 := lmean_add ((shortKink_measurable δ e ρ S M).const_mul (Y/t)) (by positivity)
    (by positivity) f3 s4
  have s2 := lmean_add ((shortLen_measurable δ e ρ₁ S M).const_mul 2) (by positivity)
    (by positivity) f2 s3
  have s1 := lmean_add (n1.const_mul (k*x + 2*t/ρ₁)) (by positivity) (by positivity)
    (lmean_mul (x := k*x + 2*t/ρ₁) (by positivity) e1) (lmean_mul ha0.le s2)
  have s0 := lmean_mul hr.le s1
  refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_).trans
    (s0.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine bad_path hδ he he1 (hsite g) g ha0.le (by positivity) hρ₅ hρl.1 ht0 hB hBt
      (hBs hρ₅ m6) (hBs hd m7) hd hY0 fun i p j h1 h2 => ?_
    refine (hmove δ e x M _ g i p j hδ he he1 hx hx1 (hsite g) h1 h2).trans (le_of_eq ?_)
    rw [← hk, ha]; ring
  · obtain ⟨l, hl'⟩ : ∃ l, l = δ*(M:ℝ) := ⟨_, rfl⟩
    rw [← hl'] at h0 hLs ⊢
    have i1 := mul_le_mul_of_nonneg_right hcA h0.le
    have i2 : 2*t/ρ₁*A*l = ζ/8*l := by rw [htA]
    have i3 : a*(2*(ζ/(16*a)*l)) = ζ/8*l := by field_simp; norm_num
    have i4 : a*(Y/t*(ζ*t/(8*a*Y)*l)) = ζ/8*l := by field_simp
    have i5 : a*(2*(Y*(1+ζ/(16*a*Y)*l))) = a*(2*Y) + ζ/8*l := by field_simp; ring
    have i6 := mul_le_mul_of_nonneg_right hYs h0.le
    have i7 := mul_pos hζ h0
    calc _ = √δ * (k*x*A*l + 2*t/ρ₁*A*l + (a*(2*(ζ/(16*a)*l)) + a*(Y/t*(ζ*t/(8*a*Y)*l)) +
          a*(2*(Y*(1+ζ/(16*a*Y)*l))) + a*(864/Y^2*4)*l)) := by ring
      _ ≤ √δ * (ζ*l) := by
          refine mul_le_mul_of_nonneg_left ?_ hr.le
          rw [i2, i3, i4, i5]; linarith
      _ = _ := by ring

end OracleCount.PhiFinite
