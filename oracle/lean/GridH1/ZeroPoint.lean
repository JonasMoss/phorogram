module

public import GridH1.ZeroPower
public import GridH1.UpperBound

/-! # The levels near one point

`Good` says that the levels in [u,v] cost at most a constant times n^{4/15} G^{1/5}. Near a zero of
f the interval is cut at distances δ 2^(-i), down to distance 1/n. The costs form a geometric
sum. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {c C₀ u v w z : ℝ} {n G K : ℕ}

/-- **A zero of f with an exponent below 2.** Near z the density is of order |x-z|^α, and the
integral of f'² up to distance r is at most of the order that belongs to this power. -/
def PowerZero (f g : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ α c C r₀ : ℝ, 0 < α ∧ α < 2 ∧ 0 < c ∧ 0 < r₀ ∧
    (∀ x ∈ Icc (0:ℝ) 1, |x-z| ≤ r₀ → c*|x-z|^α ≤ f x ∧ f x ≤ C*|x-z|^α) ∧
    ∀ r, 0 < r → r ≤ r₀ → ∫ x in Icc 0 1 ∩ Icc (z-r) (z+r), g x ^ 2 ≤ C*r^(2*α-1)

/-- The levels in [u,v] cost at most a constant times n^{4/15} G^{1/5}. -/
def Good (f g : ℝ → ℝ) (c C₀ u v : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n G K : ℕ), 0 < G → 0 < n → (n:ℝ)^(1/3:ℝ) ≤ G →
    (G:ℝ) ≤ C₀*(n:ℝ)^(3/4:ℝ) → (K:ℝ) ≤ 10*(1+log n) → Cov f g c n G K u v (C*gridOrder n G)

theorem log_order : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n G : ℕ), 0 < G → 0 < n → (n:ℝ)^(1/3:ℝ) ≤ G →
    (1+log n)^5 ≤ C*gridOrder n G := by
  obtain ⟨C, hC, h⟩ := log_pow_le 5 (show (0:ℝ) < 1/3 by norm_num)
  refine ⟨C, hC, fun n G hG hn hT => (h n hn).trans ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := le_gridOrder hn hG (T := (n:ℝ)^(1/3:ℝ)) (by positivity)
    (by rw [← rpow_natCast, ← rpow_mul hn'.le]; norm_num) hT
  gcongr

theorem Good.sub {u' v' : ℝ} (h : Good f g c C₀ u v) (hu : u ≤ u') (hv : v' ≤ v) :
    Good f g c C₀ u' v' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun n G K h1 h2 h3 h4 h5 => (h n G K h1 h2 h3 h4 h5).sub hu hv⟩

theorem Good.join (hf : Dens f g) (h : Good f g c C₀ u w) (h' : Good f g c C₀ w v) :
    Good f g c C₀ u v := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨Q, hQ, hlog⟩ := log_order
  refine ⟨C+D+20*Q, by positivity, fun n G K h1 h2 h3 h4 h5 =>
    ((h n G K h1 h2 h3 h4 h5).join hf (h' n G K h1 h2 h3 h4 h5)).mono ?_⟩
  have h6 := hlog n G h1 h2 h3
  have h7 : 1+log n ≤ (1+log n)^5 :=
    le_self_pow₀ (by linarith [log_natCast_nonneg n]) (by norm_num)
  linarith

theorem Good.refl (hf : Dens f g) (c C₀ u : ℝ) : Good f g c C₀ u u := by
  obtain ⟨Q, hQ, hlog⟩ := log_order
  refine ⟨260*Q, by positivity, fun n G K h1 h2 h3 h4 h5 =>
    (cov_few hf h2 (h := 1) le_rfl ?_).mono ?_⟩
  · rw [sub_self, mul_zero]; have := log_natCast_nonneg n; positivity
  · have h0 := log_natCast_nonneg n
    have h6 := hlog n G h1 h2 h3
    have h7 : (1+log n)^2 ≤ (1+log n)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc _ ≤ 26*1*(1+log n)*(10*(1+log n)) := by gcongr
      _ = 260*(1+log n)^2 := by ring
      _ ≤ _ := by linarith

/-- An interval on which f is positive. -/
theorem good_pos (hf : Dens f g) (hF : StrictMonoOn (prim f) (Icc 0 1)) (hc : 0 < c)
    (hC₀ : 0 < C₀) {m : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hlow : ∀ x ∈ Icc u v, m ≤ f x) : Good f g c C₀ u v := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := u) (b := v)).bddAbove_image hf.cont.continuousOn
  set Γ := ∫ x in u..v, g x ^ 2
  have hhi : 1 ≤ max 1 (max M Γ) := le_max_left _ _
  obtain ⟨C, s, hC, hs, h⟩ := power_shell (α := 1) hc (lt_min one_pos hm) hhi hC₀ one_pos
    (by norm_num)
  obtain ⟨Q, hQ, hlog⟩ := log_order
  have hsh : Shell f g (min 1 m) (max 1 (max M Γ)) u v ((1:ℝ)^(1:ℝ)) 1 := by
    rw [one_rpow]
    refine ⟨lt_min one_pos hm, min_le_left _ _, hhi, one_pos, one_pos, hu, huv, hv,
      by linarith, by norm_num, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [mul_one]; exact (min_le_right _ _).trans (hlow x hx)
    · rw [mul_one]
      exact (hM (mem_image_of_mem f hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [one_pow, mul_one, div_one]
      exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C*(1+10*Q), by positivity, fun n G K h1 h2 h3 h4 h5 =>
    (h n G K h1 h2 h4 hf hF one_pos le_rfl hsh).mono ?_⟩
  have h0 := log_natCast_nonneg n
  have h6 := hlog n G h1 h2 h3
  have h7 : (1+log n)^4 ≤ (1+log n)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [one_rpow, mul_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h8 : (1+log n)^3*K ≤ (1+log n)^3*(10*(1+log n)) := by gcongr
  have h9 : (1+log n)^3*(10*(1+log n)) = 10*(1+log n)^4 := by ring
  linarith

/-- The total cost near a zero. -/
theorem zero_total {C s h : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hh : 1 ≤ h) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (n G K I : ℕ), 0 < G → 0 < n → (n:ℝ)^(1/3:ℝ) ≤ G → (K:ℝ) ≤ 10*(1+log n) →
    (I:ℝ) ≤ 2*(1+log n) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (26*1*(1+log n)*K + ∑ i ∈ Finset.range I,
        (C*(gridOrder n G*(δ*(1/2)^i)^s + (1+log n)^3*K) + 2*K)) +
        26*h*(1+log n)*K + 2*K ≤ D*gridOrder n G := by
  obtain ⟨Q, hQ, hlog⟩ := log_order
  have hθ : (1/2:ℝ)^s < 1 := rpow_lt_one (by norm_num) (by norm_num) hs
  have hθ0 : 0 < (1/2:ℝ)^s := by positivity
  set θ := (1/2:ℝ)^s
  have hθ1 : 0 < 1-θ := by linarith
  refine ⟨C/(1-θ) + Q*(320+20*C+260*h), by positivity, ?_⟩
  intro n G K I hG hn hT hK hI δ hδ hδ1
  have h0 := log_natCast_nonneg n
  have hJ := gridOrder_nonneg (n := n) (G := G)
  have h6 := hlog n G hG hn hT
  set L := 1+log n
  set J := gridOrder n G
  have hL : 1 ≤ L := by linarith
  have hsum : ∑ i ∈ Finset.range I, (δ*(1/2)^i)^s ≤ 1/(1-θ) := by
    have h1 (i : ℕ) : (δ*(1/2)^i)^s ≤ θ^i := by
      rw [mul_rpow hδ.le (by positivity), ← rpow_natCast (1/2:ℝ) i, ← rpow_mul (by norm_num),
        mul_comm (i:ℝ), rpow_mul (by norm_num), rpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (rpow_le_one hδ.le hδ1 hs.le)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [geom_sum_eq hθ.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    refine div_le_div_of_nonneg_right ?_ hθ1.le
    linarith [pow_nonneg hθ0.le I]
  have hsplit : ∑ i ∈ Finset.range I, (C*(J*(δ*(1/2)^i)^s + L^3*K) + 2*K) =
      C*J*∑ i ∈ Finset.range I, (δ*(1/2)^i)^s + I*(C*(L^3*K)+2*K) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_range I, ← Finset.sum_const,
      Finset.card_range, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  have a1 : C*J*∑ i ∈ Finset.range I, (δ*(1/2)^i)^s ≤ C/(1-θ)*J := by
    calc _ ≤ C*J*(1/(1-θ)) := by gcongr
      _ = _ := by ring
  have p2 : L^2 ≤ L^5 := pow_le_pow_right₀ hL (by norm_num)
  have p1 : L ≤ L^5 := le_self_pow₀ hL (by norm_num)
  have a2 : (I:ℝ)*(C*(L^3*K)+2*K) ≤ (20*C+40)*L^5 := by
    calc _ ≤ 2*L*(C*(L^3*(10*L))+2*(10*L)) := by gcongr
      _ = 20*C*L^5 + 40*L^2 := by ring
      _ ≤ _ := by linarith
  have a3 : 26*1*L*K ≤ 260*L^5 := by
    calc _ ≤ 26*1*L*(10*L) := by gcongr
      _ = 260*L^2 := by ring
      _ ≤ _ := by linarith
  have a4 : 26*h*L*K ≤ 260*h*L^5 := by
    calc _ ≤ 26*h*L*(10*L) := by gcongr
      _ = 260*h*L^2 := by ring
      _ ≤ _ := by gcongr
  have a5 : 0 ≤ 320+20*C+260*h := by positivity
  have a6 := mul_le_mul_of_nonneg_left h6 a5
  linarith

/-- The part of the interval at distance r/2 to r from the zero is a shell. -/
theorem ring_shell (hf : Dens f g) {α c' C r₀ r : ℝ} (hα : 0 < α) (hα2 : α < 2) (hc : 0 < c')
    (hfz : ∀ x ∈ Icc (0:ℝ) 1, |x-z| ≤ r₀ → c'*|x-z|^α ≤ f x ∧ f x ≤ C*|x-z|^α)
    (hgz : ∀ r, 0 < r → r ≤ r₀ → ∫ x in Icc 0 1 ∩ Icc (z-r) (z+r), g x ^ 2 ≤ C*r^(2*α-1))
    (hr : 0 < r) (hr0 : r ≤ r₀) (hr1 : r ≤ 1) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hlen : v-u ≤ r) (hd : ∀ x ∈ Icc u v, r/2 ≤ |x-z| ∧ |x-z| ≤ r) :
    Shell f g (min 1 (c'/4)) (max 1 C) u v (r^α) r := by
  have hra : 0 < r^α := by positivity
  have hx {x : ℝ} (hx : x ∈ Icc u v) := hfz x ⟨hu.trans hx.1, hx.2.trans hv⟩
    ((hd x hx).2.trans hr0)
  refine ⟨lt_min one_pos (by positivity), min_le_left _ _, le_max_left _ _, hra, hr, hu, huv, hv,
    hlen, by
      calc _ ≤ 1*r := mul_le_mul_of_nonneg_right (rpow_le_one hr.le hr1 hα.le) hr.le
        _ ≤ 1 := by rw [one_mul]; exact hr1, fun x h => ?_, fun x h => ?_, ?_⟩
  · refine le_trans ?_ (hx h).1
    have h1 : (r/2)^α ≤ |x-z|^α := rpow_le_rpow (by positivity) (hd x h).1 hα.le
    have h2 : r^α/4 ≤ (r/2)^α := by
      rw [div_rpow hr.le (by norm_num)]
      refine div_le_div_of_nonneg_left hra.le (by positivity) ?_
      calc (2:ℝ)^α ≤ 2^(2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hα2.le
        _ = 4 := by norm_num
    calc _ ≤ c'/4*r^α := by have := min_le_right 1 (c'/4); gcongr
      _ = c'*(r^α/4) := by ring
      _ ≤ _ := by gcongr; exact h2.trans h1
  · refine (hx h).2.trans ?_
    have h1 : |x-z|^α ≤ r^α := rpow_le_rpow (abs_nonneg _) (hd x h).2 hα.le
    have h2 : 0 ≤ |x-z|^α := by positivity
    calc _ ≤ max 1 C*|x-z|^α := mul_le_mul_of_nonneg_right (le_max_right _ _) h2
      _ ≤ _ := by gcongr
  · have hsub : Ioc u v ⊆ Icc 0 1 ∩ Icc (z-r) (z+r) := fun x hx' => by
      have h1 := abs_le.mp (hd x ⟨hx'.1.le, hx'.2⟩).2
      exact ⟨⟨hu.trans hx'.1.le, hx'.2.trans hv⟩, by linarith [h1.1], by linarith [h1.2]⟩
    have hint : IntegrableOn (fun x => g x ^ 2) (Icc 0 1 ∩ Icc (z-r) (z+r)) := by
      have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hf.sq 0 1)
      exact h1.mono_set inter_subset_left
    rw [intervalIntegral.integral_of_le huv.le]
    refine (setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans ((hgz r hr hr0).trans ?_)
    have e : (r^α)^2/r = r^(2*α-1) := by
      rw [rpow_sub_one hr.ne', two_mul, rpow_add hr, sq]
    rw [mul_div_assoc, e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end OracleCount.GridH1
