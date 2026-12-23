module

public import GridH1.ZeroLevel
public import GridH1.ZeroShell
public import GridCounts.UpperBound

/-! # The sum of the levels on an interval

`Cov` says that the sum of the levels of all pairs of bins inside [u,v] has mean at most b, for all
minimizers at once, on the event `Calm`. Two such intervals can be joined. A pair of bins across the
common end costs at most K, and there are at most two. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {c b b' u v w lo hi a ρ : ℝ} {n G K m : ℕ} {X : Fin n → ℝ}
  {k : ℕ → ℕ}

/-- The pairs of adjacent bins inside [u,v], without the first pair. -/
def pairsIn (u v : ℝ) (G m : ℕ) (k : ℕ → ℕ) : Finset ℕ :=
  (Finset.range (m-1)).filter fun j => 0 < j ∧ u ≤ (k j:ℝ)/G ∧ (k (j+2):ℝ)/G ≤ v

/-- The sum of the levels in [u,v] has mean at most b. -/
def Cov (f g : ℝ → ℝ) (c : ℝ) (n G K : ℕ) (u v b : ℝ) : Prop :=
  ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
    ∫ X, V X ∂iidLaw (densLaw f) n ≤ b ∧
    ∀ᵐ X ∂iidLaw (densLaw f) n, Calm f G X → ∀ B, GridFit f X G B → ∀ m k, GridSeq B G m k →
      Full X G m k →
      ((∑ j ∈ pairsIn u v G m k, locLev f g c n G K (k j) (k (j+2)) : ℕ):ℝ) ≤ V X

theorem Cov.mono (h : Cov f g c n G K u v b) (hb : b ≤ b') : Cov f g c n G K u v b' := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  exact ⟨V, h1, h2, h3.trans hb, h4⟩

theorem Cov.sub {u' v' : ℝ} (h : Cov f g c n G K u v b) (hu : u ≤ u') (hv : v' ≤ v) :
    Cov f g c n G K u' v' b := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  refine ⟨V, h1, h2, h3, ?_⟩
  filter_upwards [h4] with X hX hc B hB m k hs hfull
  refine le_trans (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset fun j hj => ?_))
    (hX hc B hB m k hs hfull)
  obtain ⟨i1, i2, i3, i4⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨i1, i2, hu.trans i3, i4.trans hv⟩

theorem across_card (hk : ∀ i j, i ≤ j → j ≤ m → k i ≤ k j) (w : ℝ) :
    ((Finset.range (m-1)).filter fun j => (k j:ℝ)/G < w ∧ w < (k (j+2):ℝ)/G).card ≤ 2 := by
  set E := (Finset.range (m-1)).filter fun j => (k j:ℝ)/G < w ∧ w < (k (j+2):ℝ)/G
  rcases E.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image E id hne
  have hsub : E ⊆ {a, a+1} := by
    intro b hb
    have h2 : a ≤ b := hmin b hb
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨-, -, h3⟩ := Finset.mem_filter.mp ha
    obtain ⟨h4, h5, -⟩ := Finset.mem_filter.mp hb
    have h6 := Finset.mem_range.mp h4
    have h7 := grid_le G (hk (a+2) b (by omega) (by omega))
    linarith
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem Cov.join (hf : Dens f g) (h : Cov f g c n G K u w b) (h' : Cov f g c n G K w v b') :
    Cov f g c n G K u v (b+b'+2*K) := by
  have := hf.prob
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  obtain ⟨W, i1, i2, i3, i4⟩ := h'
  refine ⟨fun X => V X + W X + 2*K, (h1.add i1).add (integrable_const _),
    fun X => by have := h2 X; have := i2 X; positivity, ?_, ?_⟩
  · have e : ∫ X, (V X + W X + 2*K) ∂iidLaw (densLaw f) n =
        (∫ X, (V X + W X) ∂iidLaw (densLaw f) n) + ∫ _, (2*(K:ℝ)) ∂iidLaw (densLaw f) n :=
      integral_add (h1.add i1) (integrable_const _)
    rw [e, integral_add h1 i1, integral_const, probReal_univ, one_smul]
    linarith
  · filter_upwards [h4, i4] with X hX hX' hc B hB m k hs hfull
    have j1 := hX hc B hB m k hs hfull
    have j2 := hX' hc B hB m k hs hfull
    let S := (Finset.range (m-1)).filter fun j => (k j:ℝ)/G < w ∧ w < (k (j+2):ℝ)/G
    have hS : S.card ≤ 2 := across_card (fun i j hij hj => hs.le_of_le hij hj) w
    have hsub : pairsIn u v G m k ⊆ (pairsIn u w G m k ∪ pairsIn w v G m k) ∪ S := by
      intro j hj
      obtain ⟨p1, p2, p3, p4⟩ := Finset.mem_filter.mp hj
      rcases le_or_gt ((k (j+2):ℝ)/G) w with h5 | h5
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨p1, p2, p3, h5⟩))
      rcases le_or_gt w ((k j:ℝ)/G) with h6 | h6
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨p1, p2, h6, p4⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨p1, h6, h5⟩)
    let F (j : ℕ) := locLev f g c n G K (k j) (k (j+2))
    have hsum : ∑ j ∈ pairsIn u v G m k, F j ≤
        ∑ j ∈ pairsIn u w G m k, F j + ∑ j ∈ pairsIn w v G m k, F j + 2*K := by
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      have hun (s t : Finset ℕ) : ∑ j ∈ s ∪ t, F j ≤ ∑ j ∈ s, F j + ∑ j ∈ t, F j := by
        rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
      refine (hun _ _).trans (add_le_add (hun _ _) ?_)
      refine (Finset.sum_le_card_nsmul S F K fun j _ => locLev_le _ _ _ _ _ _ _ _).trans ?_
      rw [smul_eq_mul]; exact Nat.mul_le_mul_right K hS
    have hsum' : ((∑ j ∈ pairsIn u v G m k, F j : ℕ):ℝ) ≤
        (∑ j ∈ pairsIn u w G m k, F j : ℕ) + (∑ j ∈ pairsIn w v G m k, F j : ℕ) + 2*K := by
      exact_mod_cast hsum
    linarith

/-- An interval with few expected observations. -/
theorem cov_few (hf : Dens f g) (hn : 0 < n) {h : ℝ} (hh : 1 ≤ h)
    (hF : n*(prim f v - prim f u) ≤ h*(1+log n)) :
    Cov f g c n G K u v (26*h*(1+log n)*K) := by
  have := hf.prob
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  refine ⟨fun _ => 26*h*(1+log n)*K, integrable_const _, fun _ => by positivity, ?_,
    ae_of_all _ fun X hc B hB m k hs hfull => ?_⟩
  · rw [integral_const, probReal_univ, one_smul]
  have hk (i j) (hij : i ≤ j) (hj : j ≤ m) : k i ≤ k j := hs.le_of_le hij hj
  set J := pairsIn u v G m k with hJ
  have hcard : (J.card:ℝ) ≤ 26*h*(1+log n) := by
    rcases J.eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp; positivity
    have hm {j} (hj : j ∈ J) : j+2 ≤ m ∧ u ≤ (k j:ℝ)/G ∧ (k (j+2):ℝ)/G ≤ v := by
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp hj
      exact ⟨by have := Finset.mem_range.mp h1; omega, h3, h4⟩
    refine pairs_few hf hn hc hfull hk hs.last hne (fun j hj => (hm hj).1) hh ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) hF
    exact sub_le_sub (hf.mono (hm (J.max'_mem hne)).2.2) (hf.mono (hm (J.min'_mem hne)).2.1)
  have h1 : ∑ j ∈ J, locLev f g c n G K (k j) (k (j+2)) ≤ J.card*K :=
    (Finset.sum_le_card_nsmul J _ K fun j _ => locLev_le _ _ _ _ _ _ _ _).trans
      (by rw [smul_eq_mul])
  calc _ ≤ ((J.card*K : ℕ):ℝ) := by exact_mod_cast h1
    _ ≤ _ := by push_cast; gcongr

/-- In a shell a pair that does not fit is not fine. -/
theorem shell_rough (s : Shell f g lo hi u v a ρ) {p q i : ℕ} (hu : u ≤ (p:ℝ)/G)
    (hv : (q:ℝ)/G ≤ v) (h : ¬ LocFits f g c n G K i p q) :
    Rough g (c*(lo*a)/(G^2*n)*32^i) (c*n*(lo*a)/G^2*2^i) ((p:ℝ)/G) ((q:ℝ)/G) := by
  intro hr
  refine h (.inr ⟨lo*a, mul_pos s.lo_pos s.a_pos,
    fun x hx => s.low x ⟨hu.trans hx.1, hx.2.trans hv⟩, ?_, ?_⟩)
  · have e : gridLen G p q = (q:ℝ)/G-(p:ℝ)/G := by unfold gridLen; ring
    rw [e]; exact hr.1
  · have e : gridLen G p q = (q:ℝ)/G-(p:ℝ)/G := by unfold gridLen; ring
    rw [e]; exact hr.2

/-- The levels in a shell, given a bound R₀ for the scale 0. -/
theorem cov_shell_dens {lo hi : ℝ} (hlo : 0 < lo) (hhi : 1 ≤ hi) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n G K : ℕ), 0 < G → 0 < n → ∀ τ : ℝ, 0 < τ → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ {u v a ρ : ℝ}, Shell f g lo hi u v a ρ →
    (n:ℝ)*a*ρ = τ^3 → ∀ {c R : ℝ}, 0 < c → 0 < R →
    (ρ/(lo*(c*n*(lo*a)/G^2)))^5 + hi*ρ^3*a^2/(lo^4*(c*(lo*a)/(G^2*n))) ≤ R^5 →
    Cov f g c n G K u v (A*(crowd n G (lo*a)*√(τ*R) + (1+log n)^3*K)) := by
  obtain ⟨A, hA, hpair⟩ := shell_pairs hlo hhi
  refine ⟨4*A+208*hi, by positivity, ?_⟩
  intro n G K hG hn τ hτ f g hf u v a ρ s hnτ c R hc hR hRR
  have := hf.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hL1 : 1 ≤ 1+log n := by linarith
  have ha := s.a_pos
  have hρ := s.rho_pos
  have hc1 := crowd_one n G (lo*a)
  have hc2 : crowd n G (lo*a) ≤ 1+log n := by
    unfold crowd; split_ifs
    · exact hL1
    · exact le_rfl
  set q := crowd n G (lo*a)
  have hq0 : 0 < q := by linarith
  by_cases hτL : τ < 2*(1+log n)
  · refine (cov_few hf hn (h := 8*hi*(1+log n)^2) ?_ ?_).mono ?_
    · nlinarith [one_le_pow₀ hL1 (n := 2)]
    · have h1 := (s.mass hf le_rfl s.lt.le le_rfl).2
      calc _ ≤ n*(hi*a*ρ) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) hn'.le
            have := s.len; gcongr
        _ = hi*τ^3 := by rw [← hnτ]; ring
        _ ≤ hi*(2*(1+log n))^3 := by gcongr
        _ = _ := by ring
    · have h1 : 0 ≤ (4*A+208*hi)*(q*√(τ*R)) := by positivity
      have h2 : 0 ≤ 4*A*((1+log n)^3*K) := by positivity
      linarith
  push Not at hτL
  let κ₁ (i : ℕ) := c*(lo*a)/(G^2*n)*32^i
  let κ₂ (i : ℕ) := c*n*(lo*a)/G^2*2^i
  have hκ (i : ℕ) := hpair n G hG τ (by linarith) (by linarith) hf s hnτ
    (κ₁ := κ₁ i) (κ₂ := κ₂ i) (R := R*(1/2)^i) (by simp only [κ₁]; positivity)
    (by simp only [κ₂]; positivity) (by positivity) (by
      have e1 : (R*(1/2)^i)^5 = R^5*(1/32^i) := by
        rw [mul_pow, ← pow_mul, mul_comm i 5, pow_mul, show (1/2:ℝ)^5 = 1/32 by norm_num,
          one_div_pow]
      have e2 : (ρ/(lo*κ₂ i))^5 = (ρ/(lo*(c*n*(lo*a)/G^2)))^5*(1/32^i) := by
        have e3 : (32:ℝ)^i = (2^i)^5 := by
          rw [← pow_mul, mul_comm i 5, pow_mul]; norm_num
        simp only [κ₂]; rw [e3]; field_simp
      have e4 : hi*ρ^3*a^2/(lo^4*κ₁ i) =
          hi*ρ^3*a^2/(lo^4*(c*(lo*a)/(G^2*n)))*(1/32^i) := by
        simp only [κ₁]; field_simp
      rw [e1, e2, e4, ← add_mul]
      exact mul_le_mul_of_nonneg_right hRR (by positivity))
  choose V hV hV0 hVm hVa using hκ
  refine ⟨fun X => ∑ i ∈ Finset.range K, V i X, integrable_finsetSum _ fun i _ => hV i,
    fun X => Finset.sum_nonneg fun i _ => hV0 i X, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => hV i]
    have hterm (i : ℕ) : ∫ X, V i X ∂iidLaw (densLaw f) n ≤
        A*q*√(τ*R)*(1/√((2:ℝ)^i)) + A*(1+log n)^3 := by
      refine (hVm i).trans ?_
      have e : √(τ*(R*(1/2)^i)) = √(τ*R)*(1/√((2:ℝ)^i)) := by
        rw [← mul_assoc, sqrt_mul (by positivity), one_div_pow, sqrt_div zero_le_one, sqrt_one]
      rw [e]
      have h1 : q*(1+log n)^2 ≤ (1+log n)^3 := by
        calc _ ≤ (1+log n)*(1+log n)^2 := by gcongr
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left h1 hA
      linarith
    calc _ ≤ ∑ i ∈ Finset.range K, (A*q*√(τ*R)*(1/√((2:ℝ)^i)) + A*(1+log n)^3) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = A*q*√(τ*R)*∑ i ∈ Finset.range K, 1/√((2:ℝ)^i) + K*(A*(1+log n)^3) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ A*q*√(τ*R)*4 + K*(A*(1+log n)^3) := by
          have := geometric_root K
          gcongr
      _ ≤ _ := by
          have h1 : 0 ≤ 208*hi*(q*√(τ*R)) := by positivity
          have h2 : 0 ≤ (3*A+208*hi)*((1+log n)^3*K) := by positivity
          linarith
  · filter_upwards [ae_all_iff.mpr hVa] with X hX hcalm B hB m k hs hfull
    have h1 : ∑ j ∈ pairsIn u v G m k, locLev f g c n G K (k j) (k (j+2)) ≤
        ∑ i ∈ Finset.range K, ((pairsIn u v G m k).filter fun j =>
          ¬ LocFits f g c n G K i (k j) (k (j+2))).card := by
      refine (Finset.sum_le_sum fun j _ => locLev_card f g c n G K (k j) (k (j+2))).trans ?_
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm.le
    refine (Nat.cast_le (α := ℝ).mpr h1).trans ?_
    push_cast
    refine Finset.sum_le_sum fun i _ => hX i hcalm B hB m k hs hfull _ fun j hj => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hj
    obtain ⟨h4, h5, h6, h7⟩ := Finset.mem_filter.mp h2
    exact ⟨h5, by have := Finset.mem_range.mp h4; omega, h6, h7, shell_rough s h6 h7 h3⟩

/-- The same with a strictly increasing distribution function. -/
theorem cov_shell {lo hi : ℝ} (hlo : 0 < lo) (hhi : 1 ≤ hi) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n G K : ℕ), 0 < G → 0 < n → ∀ τ : ℝ, 0 < τ → ∀ {f g : ℝ → ℝ}, Dens f g →
    StrictMonoOn (prim f) (Icc 0 1) → ∀ {u v a ρ : ℝ}, Shell f g lo hi u v a ρ →
    (n:ℝ)*a*ρ = τ^3 → ∀ {c R : ℝ}, 0 < c → 0 < R →
    (ρ/(lo*(c*n*(lo*a)/G^2)))^5 + hi*ρ^3*a^2/(lo^4*(c*(lo*a)/(G^2*n))) ≤ R^5 →
    Cov f g c n G K u v (A*(crowd n G (lo*a)*√(τ*R) + (1+log n)^3*K)) := by
  obtain ⟨A, hA, h⟩ := cov_shell_dens hlo hhi
  exact ⟨A, hA, fun n G K hG hn τ hτ _ _ hf _ => h n G K hG hn τ hτ hf⟩

end OracleCount.GridH1
