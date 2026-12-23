module

public import PhiFinite.KinkExchange

/-! # Numbers for the exchange, and walks that cannot cross a gap

Part A of stage 5 in `oracle/notes/phi-law-finite.md`.

* `chord_move`: (5.2'), the square of a chord when its end is moved.
* `peak_core`: the inequality behind (5.3).
* `run_core`: the inequality behind (5.4). u may have both signs, so it serves the left and the
  right run.
* `walk_gap`, `walk_bound`: small steps do not cross a gap at the coarse points. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ### Numbers -/

/-- (5.2') for one chord of length n and slope s. Its end moves by u, and the path there by y. -/
theorem chord_move {s n u y : ℝ} (hu : 0 < n + u) :
    (s*n + y)^2 / (n+u) = (s*n)^2 / n + 2*s*y - s^2*u + (y - s*u)^2 / (n+u) := by
  field_simp; ring

theorem cube_move {n u L : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ n + u) (hL : n + |u| ≤ L) :
    (n+u)^3 - n^3 ≤ 3 * L^2 * |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hL ⊢
    have h1 : (n+u)^2 ≤ L^2 := by gcongr
    have h2 : (n+u)^3 - n^3 ≤ 3 * (n+u)^2 * u := by
      have : 0 ≤ u^2 * (3*n + 2*u) := by positivity
      linarith
    exact h2.trans (by gcongr)
  · have h1 : (n+u)^3 ≤ n^3 := by gcongr; linarith
    have h2 : 0 ≤ 3 * L^2 * |u| := by positivity
    linarith

/-- A quotient of (5.2'). -/
theorem quot_move {y x D m : ℝ} (hD : 0 < D) (hm : D ≤ m) :
    (y + x)^2 / m ≤ 2*y^2/D + 2*x^2/D := by
  calc (y+x)^2/m ≤ (y+x)^2/D := by gcongr
    _ ≤ (2*y^2 + 2*x^2)/D := by gcongr; linarith [sq_nonneg (y - x)]
    _ = _ := by ring

/-- The inequality behind (5.3). s, s' and n, n' are the slopes and the lengths of the outer bins,
d and v the distance and the rise from p to q, u and y those from p to t. R is penalty and tax. -/
theorem peak_core {s s' n n' u y v d τ ρ Y V R : ℝ} (hρ : 0 < ρ) (hn : ρ ≤ n)
    (hnY : n ≤ Y) (hn' : ρ ≤ n') (hnY' : n' ≤ Y) (hs : |s| ≤ Y) (hs' : |s'| ≤ Y)
    (hτs : τ ≤ s' - s) (hd : 0 ≤ d) (hd' : d ≤ ρ/4) (hu : |u| ≤ ρ/4) (hV : 0 ≤ V)
    (hv : |v| ≤ V*d) (hy : 0 ≤ y) (hy' : y ≤ τ*ρ/16)
    (h : (s*n)^2/n + (s'*n')^2/n' + (n^3 + n'^3)/12 ≤ (s*n + y)^2/(n+u) +
      (s'*n' + (v-y))^2/(n' + (d-u)) + ((n+u)^3 + (n' + (d-u))^3)/12 + R) :
    τ*y ≤ (2*Y*V + 4*Y^2 + 2*(V+Y)^2) * (d + |u|) + R := by
  have hY : 0 < Y := by linarith
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hE : 0 ≤ |u| := abs_nonneg u
  set E := d + |u| with hEd
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ ρ/2 := by linarith
  have hdu : |d - u| ≤ E := by
    have := abs_sub d u
    rwa [abs_of_nonneg hd] at this
  have hs2 : s^2 ≤ Y^2 := by rw [← sq_abs s]; gcongr
  have hs2' : s'^2 ≤ Y^2 := by rw [← sq_abs s']; gcongr
  rw [chord_move (by linarith), chord_move (by linarith)] at h
  -- the first quotient
  have q1 : (y - s*u)^2/(n+u) ≤ τ*y/4 + Y^2*E := by
    have h1 := quot_move (y := y) (x := -(s*u)) (D := ρ/2) (m := n+u) (by linarith) (by linarith)
    have h2 : 2*y^2/(ρ/2) ≤ τ*y/4 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hy' hy
      linarith
    have h3 : 2*(-(s*u))^2/(ρ/2) ≤ Y^2*E := by
      rw [div_le_iff₀ (by linarith), neg_sq, mul_pow, ← sq_abs u]
      calc 2*(s^2*|u|^2) = 2*(s^2*(|u| * |u|)) := by ring
        _ ≤ 2*(Y^2*(E*(ρ/4))) := by gcongr; linarith
        _ = _ := by ring
    rw [sub_eq_add_neg]; linarith
  -- the second quotient
  have q2 : (v - y - s'*(d-u))^2/(n' + (d-u)) ≤ τ*y/4 + 2*(V+Y)^2*E := by
    have hx : |v - s'*(d-u)| ≤ (V+Y)*E := by
      calc |v - s'*(d-u)| ≤ |v| + |s'*(d-u)| := abs_sub _ _
        _ ≤ V*d + Y*E := by rw [abs_mul]; gcongr
        _ ≤ V*E + Y*E := by gcongr; linarith
        _ = _ := by ring
    have hx2 : (v - s'*(d-u))^2 ≤ (V+Y)^2*(E*(ρ/2)) := by
      rw [← sq_abs]
      calc |v - s'*(d-u)|^2 ≤ ((V+Y)*E)^2 := by gcongr
        _ = (V+Y)^2*(E*E) := by ring
        _ ≤ _ := by gcongr
    have h1 := quot_move (y := -y) (x := v - s'*(d-u)) (D := ρ/2) (m := n' + (d-u))
      (by linarith) (by linarith)
    have h2 : 2*(-y)^2/(ρ/2) ≤ τ*y/4 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hy' hy
      linarith
    have h3 : 2*(v - s'*(d-u))^2/(ρ/2) ≤ 2*(V+Y)^2*E := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [show v - y - s'*(d-u) = -y + (v - s'*(d-u)) by ring]; linarith
  -- the cubes
  have c1 : (n+u)^3 - n^3 ≤ 5*Y^2*E := by
    calc (n+u)^3 - n^3 ≤ 3*(5/4*Y)^2*|u| :=
          cube_move (by linarith) (by linarith) (by linarith)
      _ ≤ 5*Y^2*|u| := by have : 0 ≤ Y^2*|u| := by positivity
                          linarith
      _ ≤ _ := by gcongr; linarith
  have c2 : (n' + (d-u))^3 - n'^3 ≤ 7*Y^2*E := by
    calc (n' + (d-u))^3 - n'^3 ≤ 3*(3/2*Y)^2*|d-u| :=
          cube_move (by linarith) (by linarith) (by linarith)
      _ ≤ 7*Y^2*|d-u| := by have : 0 ≤ Y^2*|d-u| := by positivity
                            linarith
      _ ≤ _ := by gcongr
  -- the linear terms
  have l1 : s'*v ≤ Y*V*E := by
    calc s'*v ≤ |s'| * |v| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ Y*(V*d) := by gcongr
      _ ≤ Y*(V*E) := by gcongr; linarith
      _ = _ := by ring
  have l2 : -(s^2*u) ≤ Y^2*E := by
    calc -(s^2*u) = s^2*(-u) := by ring
      _ ≤ s^2*|u| := by gcongr; exact neg_le_abs u
      _ ≤ Y^2*E := by gcongr; linarith
  have l3 : -(s'^2*(d-u)) ≤ Y^2*E := by
    calc -(s'^2*(d-u)) = s'^2*(-(d-u)) := by ring
      _ ≤ s'^2*|d-u| := by gcongr; exact neg_le_abs _
      _ ≤ Y^2*E := by gcongr
  have l4 : τ*y ≤ (s'-s)*y := by gcongr
  have l5 : 0 ≤ τ*y := by
    rcases le_or_gt 0 τ with h | h
    · positivity
    · have : 0 ≤ τ*ρ/16 := hy.trans hy'
      nlinarith
  linarith

/-- The inequality behind (5.4). The chord of length n and slope s belongs to the run, m is its
first bin. The chord of length N and slope s' is the long bin. -/
theorem run_core {s s' n m N u y h τ ρ Y Z R : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hZ : |s| ≤ Z)
    (hs' : |s'| ≤ Y) (hκ : 3/4*τ ≤ s' - s) (hm : 0 ≤ m) (hh : 0 < h) (hhn : h ≤ n)
    (hnm : n ≤ m + h) (hu : 2*|u| ≤ h) (hy : 0 ≤ y) (hyh : 32*y ≤ τ*h)
    (hhu : h ≤ 2*|u| + 32*y/τ) (hmh : m + 2*h ≤ τ/16) (hyρ : y ≤ τ*ρ/64) (hN : ρ ≤ N) (hNY : N ≤ Y)
    (huρ : |u| ≤ ρ/4)
    (H : (s*n)^2/n + (s'*N)^2/N + (m^3 + N^3)/12 ≤ (s*n + y)^2/(n+u) +
      (s'*N + -y)^2/(N + -u) + ((n+u)^3 + (N + -u)^3)/12 + R) :
    τ*y ≤ (3*Z^2 + 3*Y^2 + τ^2) * |u| + R := by
  have hY : 0 < Y := by linarith
  have hn : 0 < n := by linarith
  obtain ⟨u1, u2⟩ := abs_le.1 (le_refl |u|)
  have hE : 0 ≤ |u| := abs_nonneg u
  have hs2 : s^2 ≤ Z^2 := by rw [← sq_abs s]; gcongr
  have hs2' : s'^2 ≤ Y^2 := by rw [← sq_abs s']; gcongr
  rw [chord_move (by linarith), chord_move (by linarith)] at H
  have q1 : (y - s*u)^2/(n+u) ≤ τ*y/8 + 2*Z^2*|u| := by
    have h1 := quot_move (y := y) (x := -(s*u)) (D := n/2) (m := n+u) (by linarith) (by linarith)
    have h2 : 2*y^2/(n/2) ≤ τ*y/8 := by
      rw [div_le_iff₀ (by linarith)]
      have h3 : 32*y ≤ τ*n := hyh.trans (by gcongr)
      have := mul_le_mul_of_nonneg_left h3 hy
      linarith
    have h3 : 2*(-(s*u))^2/(n/2) ≤ 2*Z^2*|u| := by
      rw [div_le_iff₀ (by linarith), neg_sq, mul_pow, ← sq_abs u]
      calc 2*(s^2*|u|^2) = 2*(s^2*(|u| * |u|)) := by ring
        _ ≤ 2*(Z^2*(|u| * (n/2))) := by gcongr; linarith
        _ = _ := by ring
    rw [sub_eq_add_neg]; linarith
  have q2 : (-y - s'*(-u))^2/(N + -u) ≤ τ*y/16 + Y^2*|u| := by
    have h1 := quot_move (y := -y) (x := s'*u) (D := ρ*(3/4)) (m := N + -u) (by linarith)
      (by linarith)
    have h2 : 2*(-y)^2/(ρ*(3/4)) ≤ τ*y/16 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hyρ hy
      have : 0 ≤ τ*ρ*y := by positivity
      linarith
    have h3 : 2*(s'*u)^2/(ρ*(3/4)) ≤ Y^2*|u| := by
      rw [div_le_iff₀ (by linarith), mul_pow, ← sq_abs u]
      calc 2*(s'^2*|u|^2) = 2*(s'^2*(|u| * |u|)) := by ring
        _ ≤ 2*(Y^2*(|u| * (ρ/4))) := by gcongr
        _ ≤ _ := by have : 0 ≤ Y^2*|u| * ρ := by positivity
                    linarith
    rw [show -y - s'*(-u) = -y + s'*u by ring]; linarith
  have c1 : (n+u)^3 - m^3 ≤ 12*(τ*y/16 + τ^2*|u|) := by
    have h1 : (n+u)^3 ≤ (m + 2*h)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 := cube_move (n := m) (u := 2*h) (L := m + 2*h) hm (by linarith)
      (by rw [abs_of_pos (by linarith)])
    rw [abs_of_pos (show 0 < 2*h by linarith)] at h2
    have h3 : 3*(m+2*h)^2*(2*h) ≤ 3*(τ/16)^2*(2*(2*|u| + 32*y/τ)) := by gcongr
    have h4 : 3*(τ/16)^2*(2*(2*|u| + 32*y/τ)) = 3/64*τ^2*|u| + 3/4*(τ*y) := by field_simp; ring
    have : 0 ≤ τ^2*|u| := by positivity
    linarith
  have c2 : (N + -u)^3 - N^3 ≤ 12*(Y^2*|u|) := by
    have h1 := cube_move (n := N) (u := -u) (L := 5/4*Y) (by linarith) (by linarith)
      (by rw [abs_neg]; linarith)
    rw [abs_neg] at h1
    have : 0 ≤ Y^2*|u| := by positivity
    linarith
  have l2 : -(s^2*u) ≤ Z^2*|u| := by
    calc -(s^2*u) = s^2*(-u) := by ring
      _ ≤ s^2*|u| := by gcongr; linarith
      _ ≤ _ := by gcongr
  have l3 : s'^2*u ≤ Y^2*|u| :=
    (mul_le_mul_of_nonneg_left u2 (sq_nonneg _)).trans (by gcongr)
  have l4 : 3/4*τ*y ≤ (s'-s)*y := by gcongr
  have l5 : 0 ≤ τ*y := by positivity
  linarith

/-- `run_core` with h = max(2|u|, 32y/τ). s₀ is the slope of the bin of the run at p. -/
theorem run_num {s s₀ s' n m N u y D τ ρ Y R : ℝ} (hτ : 0 < τ) (hD : 0 < D) (hDτ : D ≤ τ/32)
    (hDρ : D ≤ ρ) (hs₀ : |s₀| ≤ Y) (hs' : |s'| ≤ Y) (hκ : τ ≤ s' - s₀) (hs : |s - s₀| ≤ 3*n)
    (hm : 0 ≤ m) (hm' : m ≤ τ/32) (hhn : max (2*|u|) (32*y/τ) ≤ n)
    (hnm : n ≤ m + max (2*|u|) (32*y/τ)) (hu : 4*|u| ≤ D) (hy : 0 < y) (hyD : y ≤ τ*D/64)
    (hN : ρ ≤ N) (hNY : N ≤ Y)
    (H : (s*n)^2/n + (s'*N)^2/N + (m^3 + N^3)/12 ≤ (s*n + y)^2/(n+u) +
      (s'*N + -y)^2/(N + -u) + ((n+u)^3 + (N + -u)^3)/12 + R) :
    τ*y ≤ (3*(Y+τ)^2 + 3*Y^2 + τ^2) * |u| + R := by
  set h := max (2*|u|) (32*y/τ) with hh
  have h1 : 0 < 32*y/τ := by positivity
  have h2 : 2*|u| ≤ h := le_max_left _ _
  have h3 : 32*y/τ ≤ h := le_max_right _ _
  have h4 : 32*y ≤ τ*h := by rw [div_le_iff₀ hτ] at h3; linarith
  have h5 : h ≤ 2*|u| + 32*y/τ := max_le (by linarith) (by linarith [abs_nonneg u])
  have h6 : h ≤ D/2 := by
    refine max_le (by linarith) ?_
    rw [div_le_iff₀ hτ]; linarith
  have h7 : |s| ≤ Y + τ := by
    have := abs_add_le (s - s₀) s₀
    rw [sub_add_cancel] at this
    linarith
  have h8 := (abs_le.1 hs).2
  have h9 : τ*D ≤ τ*ρ := by gcongr
  exact run_core hτ (hD.trans_le hDρ) h7 hs' (by linarith) hm (h1.trans_le h3) hhn hnm h2 hy.le h4
    h5 (by linarith) (by linarith) hN hNY (by linarith) H

/-! ### Small steps -/

/-- If the path at a coarse point is at most C only when it is at most B, and two steps are smaller
than the gap, then the path is at most B at all coarse points near p. -/
theorem walk_gap {δ s B C w : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hs : 0 ≤ s) (hC : B + 2*s ≤ C)
    (hw : w ≤ 1) {g : ℕ → ℝ} {p : ℕ} (hc : Calm δ s g p)
    (H : ∀ t : ℕ, Even t → δ * |(t:ℝ) - p| ≤ w → √δ * (psum g t - psum g p) ≤ C →
      √δ * (psum g t - psum g p) ≤ B) (t : ℕ) (ht : Even t) (htw : δ * |(t:ℝ) - p| ≤ w) :
    √δ * (psum g t - psum g p) ≤ B := by
  have hr : 0 ≤ √δ := Real.sqrt_nonneg δ
  have step (k : ℕ) (hk : δ * |(k:ℝ) - p| ≤ 1) : |√δ * g k| ≤ s := by
    rw [abs_mul, abs_of_nonneg hr]; exact hc k hk
  have key : ∀ n t : ℕ, (t = p + n ∨ t + n = p) → δ * n ≤ w →
      √δ * (psum g t - psum g p) ≤ B + s ∧ (Even t → √δ * (psum g t - psum g p) ≤ B) := by
    intro n
    induction n with
    | zero =>
      intro t ht _
      obtain rfl : t = p := by omega
      rw [sub_self, mul_zero]; exact ⟨by linarith, fun _ => hB⟩
    | succ n ih =>
      intro t ht hn
      push_cast at hn
      -- the neighbour of t on the side of p
      obtain ⟨t', ht', hpar, hst⟩ : ∃ t', (t' = p + n ∨ t' + n = p) ∧ (Even t ∨ Even t') ∧
          √δ * (psum g t - psum g p) ≤ √δ * (psum g t' - psum g p) + s := by
        rcases ht with rfl | ht
        · refine ⟨p + n, .inl rfl, ?_, ?_⟩
          · rcases Nat.even_or_odd (p+n) with h | h
            · exact .inr h
            · exact .inl h.add_one
          · have h1 := step (p+n) (by
              push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg n)]; linarith)
            rw [← add_assoc, psum_succ]
            linarith [(abs_le.1 h1).2]
        · refine ⟨t+1, .inr (by omega), ?_, ?_⟩
          · rcases Nat.even_or_odd t with h | h
            · exact .inl h
            · exact .inr h.add_one
          · have h1 := step t (by
              rw [← ht]; push_cast
              rw [show (t:ℝ) - (t + (n+1)) = -(n+1) by ring, abs_neg,
                abs_of_nonneg (by positivity)]
              linarith)
            rw [psum_succ]
            linarith [(abs_le.1 h1).1]
      obtain ⟨h1, h2⟩ := ih t' ht' (by linarith)
      have h3 (h : Even t) : √δ * (psum g t - psum g p) ≤ B := by
        refine H t h ?_ (by linarith)
        have : |(t:ℝ) - p| = n + 1 := by
          rcases ht with rfl | rfl
          · push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
          · push_cast
            rw [show (t:ℝ) - (t + (n+1)) = -(n+1) by ring, abs_neg, abs_of_nonneg (by positivity)]
        rw [this]; exact hn
      refine ⟨?_, h3⟩
      rcases hpar with h | h
      · linarith [h3 h]
      · linarith [h2 h]
  rcases le_total p t with h | h
  · refine (key (t-p) t (.inl (by omega)) ?_).2 ht
    rw [Nat.cast_sub h]; exact (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le).trans htw
  · refine (key (p-t) t (.inr (by omega)) ?_).2 ht
    rw [Nat.cast_sub h]; rw [abs_sub_comm] at htw
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le).trans htw

/-- The range θ for `walk_bound`. -/
theorem exists_range {K c x : ℝ} (hK : 0 < K) (hc : 0 < c) (hx : 0 < x) :
    ∃ θ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ x ∧ K*(3*θ) ≤ c/4 := by
  refine ⟨min (min 1 x) (c/(12*K)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  have h := min_le_right (min 1 x) (c/(12*K))
  rw [le_div_iff₀ (by positivity)] at h; linarith

/-- A bound that holds below the height c holds without this condition. -/
theorem walk_bound {δ K c θ d : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hc : 0 < c) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hθc : K*(3*θ) ≤ c/4) (hd : d ≤ θ) (hr : √δ ≤ θ) {g : ℕ → ℝ}
    {p : ℕ} (hcalm : Calm δ (c/4) g p)
    (key : ∀ t : ℕ, Even t → δ * |(t:ℝ) - p| ≤ θ → √δ * (psum g t - psum g p) ≤ c →
      √δ * (psum g t - psum g p) ≤ K * (d + √δ + δ * |(t:ℝ) - p|))
    (t : ℕ) (ht : Even t) (htw : δ * |(t:ℝ) - p| ≤ θ) :
    √δ * (psum g t - psum g p) ≤ K * (d + √δ + δ * |(t:ℝ) - p|) := by
  refine key t ht htw ((walk_gap (B := K*(3*θ)) (C := c) hδ (by positivity) (by positivity)
    (by linarith) hθ1 hcalm (fun t ht htw hy => (key t ht htw hy).trans ?_) t ht htw).trans
    (by linarith))
  gcongr; linarith

end OracleCount.PhiFinite
