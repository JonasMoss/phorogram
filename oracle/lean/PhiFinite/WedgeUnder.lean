module

public import PhiFinite.WedgeKnot

/-! # A path that comes close to the level is under a wedge

9.6(c) of `oracle/notes/phi-law-finite.md`, the claim `LevelUnder`. A line with a kink above s is at
the height of the window almost as low as the chains without a knot there. So its knot cannot be
put on a much higher point t outside of the window. With Z for the rise from a to t this gives
2s(Z - H) ≤ C√δ + k(Z² + D). So Z - H is small or at least s/(2k). The path starts low and has small
steps, so it does not reach the second case.

* `wedge_real`: the first case.
* `level_knot_at`: the inequality for one point t.
* `level_under`: the claim. K and w depend on h, and not on N. -/

open Set
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y u x : ℝ} {S : Set ℕ} {g : ℕ → ℝ} {i j t a N M : ℕ}

theorem wedge_real {s k κ C Z H D r E : ℝ} (hs : 0 < s) (hk : 0 < k) (hκ : s ≤ κ) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hE : 0 ≤ E) (hH : H^2 ≤ r) (hD : D ≤ E + r)
    (h : 2*κ*(Z-H) ≤ C*r + k*(Z^2+D)) (hZ : Z - H ≤ s/(2*k)) :
    Z - H ≤ (C+3*k)/s * (r+E) := by
  rcases le_total (Z-H) 0 with h0 | h0
  · exact h0.trans (by positivity)
  have h1 : 2*s*(Z-H) ≤ 2*κ*(Z-H) := by gcongr
  have h2 : k*Z^2 ≤ k*(2*(Z-H)^2 + 2*r) := by
    gcongr; nlinarith [sq_nonneg (Z-H-H)]
  have h3 : 2*k*(Z-H)^2 ≤ s*(Z-H) := by
    calc 2*k*(Z-H)^2 = 2*k*(Z-H)*(Z-H) := by ring
      _ ≤ 2*k*(s/(2*k))*(Z-H) := by gcongr
      _ = s*(Z-H) := by field_simp
  have h4 : k*D ≤ k*(E+r) := by gcongr
  have h5 : s*(Z-H) ≤ (C+3*k)*(r+E) := by nlinarith [mul_nonneg hC hE, mul_nonneg hk.le hE]
  calc Z - H = s*(Z-H)/s := by field_simp
    _ ≤ (C+3*k)*(r+E)/s := by gcongr
    _ = _ := by ring

theorem Outer.kink_le (hδ : 0 < δ) (h : Outer δ ρ Y a N M g i j) : kink δ g i a j ≤ 4*Y := by
  obtain ⟨-, -, -, -, -, -, -, o8, o9⟩ := h
  rw [kink, div_le_iff₀ (Real.sqrt_pos.2 hδ)]
  linarith [(abs_le.1 o8).1, (abs_le.1 o9).2]

/-- The knot of a low line at a point t outside of the window. -/
theorem level_knot_at {H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ)
    (_hY : 0 < Y) (hN : 0 < N) (hS : ∀ k ∈ S, Odd k) (hm : Outer δ ρ Y a N M g i j)
    (hk : 0 < kink δ g i a j) (hH : 0 ≤ H) (hx : x < high a N g + H)
    (hl : lineCost δ e S a M g i j x ≤ cost δ e (S ∪ Ioo a (a+N)) M g) (ht : Even t)
    (hta : t ≤ a ∨ a + N ≤ t) (htρ : δ*|(t:ℝ)-a| ≤ ρ/4) :
    2 * kink δ g i a j * (√δ*(psum g t - psum g a) - √δ*high a N g) ≤
      (8*Y*H + √e*(4*Y)) * √δ +
        2 * sideK (ρ/2) (2*Y) * ((√δ*(psum g t - psum g a))^2 + δ*|(t:ℝ)-a|) := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hm' := hm
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hm'
  have htρ' := htρ
  rw [show δ*|(t:ℝ)-a| = |δ*((t:ℝ)-a)| by rw [abs_mul, abs_of_pos hδ], abs_le] at htρ'
  have hsub {x y : ℕ} (hxy : δ*(x:ℝ) < δ*(y:ℝ)) : x < y := by
    exact_mod_cast lt_of_mul_lt_mul_left hxy hδ.le
  have hit : i < t := hsub (by linarith [htρ'.1])
  have htj : t < j := hsub (by linarith [htρ'.2])
  have htS : t ∉ S ∪ Ioo a (a+N) := by
    rintro (h | h)
    · exact Nat.not_even_iff_odd.2 (hS _ h) ht
    · have := h.1; have := h.2; omega
  have a1 := (abs_le.1 (via_line (t := t) (by positivity) hδ hδ1 he he1 S M (hm.arms hN) hit htj
    (by linarith))).2
  have a2 := cost_le_via (δ := δ) (e := e) (g := g) (S := S) hit htj o3 htS
    fun k hk => ⟨fun h => h.resolve_right fun h => by
      have := h.1; have := h.2; omega, fun h => .inl h⟩
  have a3 : √e * (δ*√δ) * ((j:ℝ) - i) * flagF g t ≤ √e*(4*Y)*√δ := by
    have h1 := hm.len
    have h2 : (0:ℝ) < (j:ℝ) - i := len_pos (by omega)
    calc _ ≤ √e * (δ*√δ) * ((j:ℝ) - i) * 1 := by gcongr; exact flagF_le_one g t
      _ = √e * (δ * ((j:ℝ) - i)) * √δ := by ring
      _ ≤ _ := by gcongr
  rw [line_sub δ e S a M g i j _ x] at a1
  have a4 : 2 * √δ * kink δ g i a j * (x - high a N g) ≤ 8*Y*H*√δ := by
    have h1 := hm.kink_le hδ
    calc _ ≤ 2 * √δ * kink δ g i a j * H := by gcongr; linarith
      _ ≤ 2 * √δ * (4*Y) * H := by gcongr
      _ = _ := by ring
  have e1 : (√δ*(psum g t - psum g a))^2 = δ * (psum g t - psum g a)^2 := by
    rw [mul_pow, Real.sq_sqrt hδ.le]
  rw [e1]
  linarith

theorem level_under : ∀ e ρ s U Y h : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y →
    1 ≤ h → ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧ ∀ N : ℕ, 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → (c+1)*N ≤ M →
      (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g → LevelUnder δ e ρ s U Y h K w S (c*N) N M g := by
  intro e ρ s U Y h he he1 hρ hρ1 hs _ hY1 hh1
  have hY : 0 < Y := by linarith
  set k := 2 * sideK (ρ/2) (2*Y) with hk
  have hk0 : 0 < k := mul_pos two_pos (sideK_pos (by positivity) (by positivity))
  set C := 8*Y*(h+2) + √e*(4*Y) with hC
  have hC0 : 0 < C := by positivity
  set K := (C+3*k)/s with hK
  have hK0 : 0 < K := by positivity
  set r := s/(2*k) with hr
  have hr0 : 0 < r := by positivity
  set w := min (ρ/8) (r/(4*K)) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ ρ/8 := min_le_left _ _
  have hw2 : w ≤ r/(4*K) := min_le_right _ _
  refine ⟨K, w, hK0, hw0, by linarith, fun N hN hNe => ?_⟩
  obtain ⟨δ₁, d1, H1⟩ := window_err 1 Y (min 1 (min (ρ/8) ((r/2)^2))) N one_pos hY (by positivity)
    hN
  obtain ⟨δ₂, d2, -, H2⟩ := tiny (min (r/4) (r/(4*K))) (by positivity)
  obtain ⟨δ₃, d3, H3⟩ := high_small Y (h+2) N hY hN
  refine ⟨min 1 (min δ₁ (min δ₂ δ₃)), by positivity, fun δ M c S g hδ hδ0 _ _ hS hg u hu hlev => ?_⟩
  have hδ1 : δ ≤ 1 := hδ0.trans (min_le_left _ _)
  replace H1 := fun t => H1 δ (c*N) t g hδ (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hg
  replace H2 := H2 δ hδ (hδ0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))))
  replace H3 := H3 δ (c*N) g hδ (hδ0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))) hg
  set a := c*N with ha
  have hae : Even a := hNe.mul_left c
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have hq1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
  have hsq (z : ℝ) : (√δ*z)^2 = δ*z^2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
  -- the sizes of a step, of the window, and of its height
  have hcalm := calm_one hδ hδ1
  have hstep : √δ * calm δ ≤ r/4 := by
    refine le_trans ?_ (H2.trans (min_le_left _ _))
    gcongr; nlinarith
  have hqK : K*√δ ≤ r/4 := by
    have h1 : √δ ≤ r/(4*K) := by
      refine le_trans ?_ (H2.trans (min_le_right _ _))
      exact le_mul_of_one_le_right hq.le (by nlinarith)
    calc K*√δ ≤ K*(r/(4*K)) := by gcongr
      _ = r/4 := by field_simp
  have hE (t : ℕ) (h1 : a ≤ t) (h2 : t ≤ a + N) :
      (√δ*(psum g t - psum g a))^2 ≤ min 1 (min (ρ/8) ((r/2)^2)) * √δ ∧
      δ*|(t:ℝ)-a| ≤ min 1 (min (ρ/8) ((r/2)^2)) * √δ := by
    have h3 := (H1 t h1 h2).1
    rw [one_mul, ← hsq] at h3
    exact ⟨by linarith [show 0 ≤ δ*|(t:ℝ)-a| by positivity],
      by linarith [sq_nonneg (√δ*(psum g t - psum g a))]⟩
  have hmin : min 1 (min (ρ/8) ((r/2)^2)) * √δ ≤ √δ := mul_le_of_le_one_left hq.le (min_le_left _ _)
  have hmin' : min 1 (min (ρ/8) ((r/2)^2)) * √δ ≤ min (ρ/8) ((r/2)^2) :=
    (mul_le_of_le_one_right (by positivity) hq1).trans (min_le_right _ _)
  have hNN : δ*(N:ℝ) = δ*|((a+N:ℕ):ℝ)-a| := by
    rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg N)]
  have hN1 : δ*(N:ℝ) ≤ √δ := by
    rw [hNN]; exact (hE _ (Nat.le_add_right _ _) le_rfl).2.trans hmin
  have hN2 : δ*(N:ℝ) ≤ ρ/8 := by
    rw [hNN]; exact (hE _ (Nat.le_add_right _ _) le_rfl).2.trans (hmin'.trans (min_le_left _ _))
  have hH0 := high_floor a N g
  have hH2 : (√δ*high a N g)^2 ≤ √δ := by
    obtain ⟨t, h1, h2, h3⟩ := high_attained hN a g
    rw [← h3]; exact (hE t h1 h2.le).1.trans hmin
  -- the line, and the inequality for one point
  obtain ⟨y, hy0, hyh, i, j, g1, g2, g3, -⟩ := lev_near hlev (by linarith)
  have hκ : s ≤ kink δ g i a j := by linarith [hu.1]
  have key {t : ℕ} {d : ℝ} (ht : Even t) (hta : t ≤ a ∨ a + N ≤ t) (hd : 0 ≤ d)
      (hdw : δ*d ≤ w) (hD : δ*|(t:ℝ)-a| ≤ δ*d + √δ) (hDρ : δ*|(t:ℝ)-a| ≤ ρ/4)
      (hv : √δ*(psum g t - psum g a) - √δ*high a N g ≤ r) :
      √δ*(psum g t - psum g a) - √δ*high a N g ≤ K*(√δ + δ*d) ∧
      √δ*(psum g t - psum g a) - √δ*high a N g ≤ r/2 := by
    have h1 := wedge_real hs hk0 hκ hC0.le hq.le (by positivity) hH2 hD
      (level_knot_at hδ hδ1 he he1 hρ hY hN hS g1.outer (hs.trans_le hκ) (by linarith)
        (by linarith) g3 ht hta hDρ) hv
    refine ⟨h1, h1.trans ?_⟩
    calc _ = K*√δ + K*(δ*d) := by ring
      _ ≤ r/4 + K*(r/(4*K)) := by gcongr; exact hdw.trans hw2
      _ = r/2 := by field_simp; norm_num
  -- two steps are small
  have two {t : ℕ} (h1 : δ*|(t:ℝ)-a| ≤ 1) (h2 : δ*|((t+1:ℕ):ℝ)-a| ≤ 1) :
      |√δ*(psum g (t+2) - psum g t)| ≤ r/2 := by
    have h3 : psum g (t+2) - psum g t = g t + g (t+1) := by
      rw [show t+2 = t+1+1 from rfl, psum_succ, psum_succ]; ring
    rw [h3, abs_mul, abs_of_pos hq]
    calc _ ≤ √δ*(calm δ + calm δ) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (hg t (by linarith)) (hg (t+1) (by linarith)))
      _ ≤ r/2 := by linarith
  have hla (n : ℕ) (hn : 2*n ≤ a) : |((a-2*n:ℕ):ℝ)-a| = 2*n := by
    rw [Nat.cast_sub hn, abs_of_nonpos] <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hra (n : ℕ) : |((a+N+2*n:ℕ):ℝ)-a| = N + 2*n := by
    rw [abs_of_nonneg] <;> push_cast <;>
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) N]
  have left (n : ℕ) : 2*n ≤ a → δ*(2*n) ≤ w →
      √δ*(psum g (a-2*n) - psum g a) - √δ*high a N g ≤ K*(√δ + δ*(2*n)) ∧
      √δ*(psum g (a-2*n) - psum g a) - √δ*high a N g ≤ r/2 := by
    induction n with
    | zero =>
      intro _ _
      have h1 : 0 ≤ √δ*high a N g := by positivity
      have h2 : 0 ≤ K*(√δ + δ*(2*((0:ℕ):ℝ))) := by positivity
      simp only [mul_zero, Nat.sub_zero, sub_self] at h2 ⊢
      constructor <;> linarith
    | succ n ih =>
      intro h1 h2
      have h3 : δ*(2*(n:ℝ)) ≤ δ*(2*((n+1:ℕ):ℝ)) := by gcongr; linarith
      have h4 := (ih (by omega) (h3.trans h2)).2
      have h5 := hla (n+1) h1
      refine key ((Nat.even_sub h1).2 (by simp [hae])) (.inl (Nat.sub_le _ _)) (by positivity) h2
        (by rw [h5]; linarith) (by rw [h5]; linarith) ?_
      have h6 := two (t := a-2*(n+1)) (by rw [h5]; linarith) (by
        rw [Nat.cast_add, Nat.cast_sub h1]
        push_cast at h2 ⊢
        rw [abs_of_nonpos] <;> [skip; linarith [Nat.cast_nonneg (α := ℝ) n]]
        linarith)
      rw [show a-2*(n+1)+2 = a-2*n by omega] at h6
      linarith [(abs_le.1 h6).1]
  have right (n : ℕ) : δ*(2*n) ≤ w →
      √δ*(psum g (a+N+2*n) - psum g a) - √δ*high a N g ≤ K*(√δ + δ*(2*n)) ∧
      √δ*(psum g (a+N+2*n) - psum g a) - √δ*high a N g ≤ r/2 := by
    induction n with
    | zero =>
      intro h2
      have h5 := hra 0
      refine key (by simpa using hae.add hNe) (.inr (Nat.le_add_right _ _)) (by positivity) h2
        (by rw [h5]; push_cast; linarith) (by rw [h5]; push_cast; linarith) ?_
      have h1 := (hE (a+N) (Nat.le_add_right _ _) le_rfl).1.trans (hmin'.trans (min_le_right _ _))
      have h3 := abs_le_of_sq_le_sq h1 (by positivity)
      have h4 : 0 ≤ √δ*high a N g := by positivity
      rw [mul_zero, add_zero]
      linarith [(abs_le.1 h3).2]
    | succ n ih =>
      intro h2
      have h3 : δ*(2*(n:ℝ)) ≤ δ*(2*((n+1:ℕ):ℝ)) := by gcongr; linarith
      have h4 := (ih (h3.trans h2)).2
      have h5 := hra (n+1)
      have h7 := hra n
      refine key ((hae.add hNe).add (even_two_mul _)) (.inr (Nat.le_add_right _ _)) (by positivity)
        h2 (by rw [h5]; linarith) (by rw [h5]; linarith) ?_
      have h6 := two (t := a+N+2*n) (by rw [h7]; linarith) (by
        push_cast at h2 ⊢
        rw [abs_of_nonneg] <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) N])
      rw [show a+N+2*n+2 = a+N+2*(n+1) by ring] at h6
      linarith [(abs_le.1 h6).2]
  -- back to the units of the path
  have back {X d : ℝ} (h : √δ*X - √δ*high a N g ≤ K*(√δ + δ*d)) :
      X ≤ high a N g + K*(1 + √δ*d) := by
    refine le_of_mul_le_mul_left ?_ hq
    have h1 : δ*d = √δ*(√δ*d) := by rw [← mul_assoc, Real.mul_self_sqrt hδ.le]
    rw [h1] at h
    linarith
  refine ⟨?_, fun t ht => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · have h1 := g1.2.2.2.1
    have : 0 ≤ δ*(i:ℝ) := by positivity
    linarith
  · obtain ⟨n, hn⟩ := (Nat.even_sub h1).2 (iff_of_true hae ht)
    obtain rfl : t = a - 2*n := by omega
    have h3 : 2*n ≤ a := by omega
    have h4 : (a:ℝ) - ((a-2*n:ℕ):ℝ) = 2*n := by rw [Nat.cast_sub h3]; push_cast; ring
    rw [h4] at h2 ⊢
    exact back (left n h3 h2).1
  · obtain ⟨n, hn⟩ := (Nat.even_sub h1).2 (iff_of_true ht (hae.add hNe))
    obtain rfl : t = a + N + 2*n := by omega
    have h4 : ((a+N+2*n:ℕ):ℝ) - ((a+N:ℕ):ℝ) = 2*n := by push_cast; ring
    rw [h4] at h2 ⊢
    exact back (right n h2).1

end OracleCount.PhiFinite
