import Greedy.GrownReads

/-!
# When the best cut is never close to an end

`Tame` bounds the noise of all bins at once: the squared noise of a long bin is at most C Δ times its
width, and the score of a short bin is at most C n Δ. If f has a slope everywhere, the middle of a
bin of width L gains of order n L^3. So for L^3 much larger than Δ no best cut lies close to an end
(`tame_cut`). Stopping at width about Δ^(1/3) then leaves bins of this width (`even_tree`).
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {X : List ℝ} {l c r d : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ} {b B K : ℝ} {T P : Tree X}

/-- Bounds for the noise of all bins of width at least w. Bins below θ are short. -/
structure Tame (f : ℝ → ℝ) (s : Cut X → Cut X → ℝ) (w θ C Δ : ℝ) : Prop where
  C1 : 1 ≤ C
  Δ0 : 0 < Δ
  θ0 : 0 < θ
  θΔ : θ ≤ C*Δ
  wθ : w ≤ θ
  long : ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → θ ≤ r.x-l.x → err f l r^2 ≤ C*Δ*(r.x-l.x)
  short : ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → w ≤ r.x-l.x → r.x-l.x < θ → l.x < r.x →
    s l r ≤ X.length*(C*Δ) ∧ mass l r ≤ C*Δ

/-- Long bins have bounded heights. -/
theorem Tame.height {w θ C Δ : ℝ} (h : Tame f s w θ C Δ) (hS : Shape f b B K) (h0 : 0 ≤ l.x)
    (h1 : r.x ≤ 1) (hlr : l.x < r.x) (h2 : θ ≤ r.x-l.x) (h3 : C*Δ ≤ (b/2)^2*(r.x-l.x)) :
    b/2 ≤ GreedyStuck.height l r ∧ GreedyStuck.height l r ≤ B+1 := by
  have hb := hS.pos
  have hw := sub_pos.mpr hlr
  have := hS.height_near h0 hlr h1 (δ := b/2) (by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (h.long l r h0 h1 h2).trans ?_
    calc C*Δ*(r.x-l.x) ≤ (b/2)^2*(r.x-l.x)*(r.x-l.x) := by gcongr
      _ = _ := by ring)
  exact ⟨by linarith [this.1], by linarith [this.2, hS.le_one]⟩

/-- On a slope the middle cut has a signal of order L^3. -/
theorem middle_bend (hf : Continuous f) {κ : ℝ} (hs : SlopeOn f 0 1 κ) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1)
    (hlr : l.x < r.x) (hd : d.x = (l.x+r.x)/2) :
    κ*((r.x-l.x)/2)^3 ≤ |bend f l d r| := by
  set h := (r.x-l.x)/2 with hh
  have hh0 : 0 < h := by have := sub_pos.mpr hlr; positivity
  have hκ := hs.pos
  have e0 : d.x = l.x+h := by rw [hd, hh]; ring
  have e0' : r.x = l.x+h+h := by rw [hh]; ring
  have e1 : prim f r.x - prim f d.x = ∫ t in l.x..d.x, f (t+h) := by
    rw [prim_sub hf, intervalIntegral.integral_comp_add_right, e0, ← e0']
  have e2 : prim f d.x - prim f l.x = ∫ t in l.x..d.x, f t := prim_sub hf _ _
  have c1 : Continuous fun t => f (t+h) := hf.comp (by fun_prop)
  have e3 : bend f l d r = -(h*∫ t in l.x..d.x, (f (t+h) - f t)) := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      ← e1, ← e2]
    unfold bend
    rw [show r.x-d.x = h by linarith, show d.x-l.x = h by linarith]; ring
  have hle : l.x ≤ d.x := by linarith
  rw [e3, abs_neg, abs_mul, abs_of_pos hh0]
  have key : κ*h*h ≤ |∫ t in l.x..d.x, (f (t+h) - f t)| := by
    have hlen : d.x-l.x = h := by linarith
    rcases hs.slope with hs | hs
    · have := intervalIntegral.integral_mono_on (μ := volume) hle
        (intervalIntegrable_const (c := κ*h)) ((c1.sub hf).intervalIntegrable _ _)
        fun t ht => by have := hs t (t+h) (h0.trans ht.1) (by linarith) (by linarith [ht.2])
                       change κ*h ≤ f (t+h) - f t; linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_abs_self _)); ring
    · have := intervalIntegral.integral_mono_on (μ := volume) hle
        ((c1.sub hf).intervalIntegrable _ _) (intervalIntegrable_const (c := -(κ*h)))
        fun t ht => by have := hs t (t+h) (h0.trans ht.1) (by linarith) (by linarith [ht.2])
                       change f (t+h) - f t ≤ -(κ*h); linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      refine le_trans ?_ (neg_le_abs _)
      refine le_trans (le_of_eq ?_) (neg_le_neg this); ring
  calc _ = h*(κ*h*h) := by ring
    _ ≤ _ := by gcongr

theorem noise_two (h : Inside l c r) {D : ℝ} (h1 : err f l c^2 ≤ D*(c.x-l.x))
    (h2 : err f c r^2 ≤ D*(r.x-c.x)) : noiseSq f l c r ≤ 2*D := by
  have a1 := sub_pos.mpr h.1
  have a2 := sub_pos.mpr h.2
  have b1 : err f l c^2/(c.x-l.x) ≤ D := by rwa [div_le_iff₀ a1]
  have b2 : err f c r^2/(r.x-c.x) ≤ D := by rwa [div_le_iff₀ a2]
  have b3 : 0 ≤ err f l r^2/(r.x-l.x) := div_nonneg (sq_nonneg _) (by linarith)
  unfold noiseSq; linarith

/-- The gain of the middle cut, if the noise is small. -/
theorem mid_gain {κ D : ℝ} (hS : Shape f b B K) (hs : SlopeOn f 0 1 κ) (hX : X ≠ [])
    (hsc : s = lsScore ∨ s = logScore) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hlr : l.x < r.x)
    (hd : d.x = (l.x+r.x)/2) (k1 : GreedyStuck.height l d ≤ B+1)
    (k2 : GreedyStuck.height d r ≤ B+1) (hN : noiseSq f l d r ≤ 2*D)
    (h4 : 128*D ≤ κ^2*(r.x-l.x)^3) :
    X.length*(κ^2/(128*(B+1))*(r.x-l.x)^3) ≤ scoreGain s l d r := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  have hB := hS.one_le
  have hw := sub_pos.mpr hlr
  have i1 : l.x < d.x := by linarith
  have i2 : d.x < r.x := by linarith
  have w1 : d.x-l.x = (r.x-l.x)/2 := by linarith
  have w2 : r.x-d.x = (r.x-l.x)/2 := by linarith
  have hb := middle_bend hS.cont hs h0 h1 hlr hd
  -- the least squares gain
  have hq : κ^2/64*(r.x-l.x)^3 ≤ quad l d r := by
    have e : quad l d r = ((err f l d*(r.x-d.x) - err f d r*(d.x-l.x)) + bend f l d r)^2/
        ((d.x-l.x)*(r.x-d.x)*(r.x-l.x)) := by
      rw [quad_eq ⟨i1, i2⟩]; congr 2; unfold err bend; ring
    rw [noiseSq_eq ⟨i1, i2⟩] at hN
    rw [e]
    set N := err f l d*(r.x-d.x) - err f d r*(d.x-l.x)
    set H := bend f l d r
    have hP : (d.x-l.x)*(r.x-d.x)*(r.x-l.x) = (r.x-l.x)^3/4 := by rw [w1, w2]; ring
    rw [hP] at hN ⊢
    set L := r.x-l.x
    have hP0 : 0 < L^3/4 := by positivity
    rw [div_le_iff₀ hP0] at hN
    rw [le_div_iff₀ hP0]
    have hH : κ^2*L^6/64 ≤ H^2 := by
      have hκ := hs.pos
      have := pow_le_pow_left₀ (by positivity) hb 2
      rw [sq_abs] at this
      refine le_trans (le_of_eq ?_) this; ring
    have h5 : 128*D*L^3 ≤ κ^2*L^3*L^3 := by gcongr
    nlinarith [sq_nonneg (2*N+H)]
  have a1 := score_drop (T := .node d .leaf .leaf) (P := .leaf) hX hsc (M := B+1) (by linarith)
    (.stop _) (l := l) (r := r) ⟨⟨i1, k1⟩, ⟨i2, k2⟩⟩
  simp only [Tree.sum] at a1
  have a2 : X.length*(κ^2/64*(r.x-l.x)^3) ≤ 2*(B+1)*scoreGain s l d r := by
    refine le_trans ?_ a1
    exact mul_le_mul_of_nonneg_left hq hn.le
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*(B+1) by linarith)
  refine le_trans (le_of_eq ?_) a2
  field_simp; ring

/-- The gain of the middle cut, for tame noise. -/
theorem middle_gain {w θ C Δ κ : ℝ} (h : Tame f s w θ C Δ) (hS : Shape f b B K)
    (hs : SlopeOn f 0 1 κ) (hX : X ≠ []) (hsc : s = lsScore ∨ s = logScore) (h0 : 0 ≤ l.x)
    (h1 : r.x ≤ 1) (hlr : l.x < r.x) (hd : d.x = (l.x+r.x)/2) (h2 : 2*θ ≤ r.x-l.x)
    (h3 : 2*(C*Δ) ≤ (b/2)^2*(r.x-l.x)) (h4 : 128*(C*Δ) ≤ κ^2*(r.x-l.x)^3) :
    X.length*(κ^2/(128*(B+1))*(r.x-l.x)^3) ≤ scoreGain s l d r := by
  have i1 : l.x < d.x := by linarith
  have i2 : d.x < r.x := by linarith
  have w1 : d.x-l.x = (r.x-l.x)/2 := by linarith
  have w2 : r.x-d.x = (r.x-l.x)/2 := by linarith
  exact mid_gain hS hs hX hsc h0 h1 hlr hd
    (h.height hS h0 (i2.le.trans h1) i1 (by linarith) (by rw [w1]; linarith)).2
    (h.height hS (h0.trans i1.le) h1 i2 (by linarith) (by rw [w2]; linarith)).2
    (noise_two (f := f) ⟨i1, i2⟩ (h.long l d h0 (i2.le.trans h1) (by linarith))
      (h.long d r (h0.trans i1.le) h1 (by linarith))) h4

/-- Taking a piece of mass m and width v off a bin raises its score by little. -/
theorem rest_score (hX : X ≠ []) (hsc : s = lsScore ∨ s = logScore) (hlr : l.x < r.x)
    {a a' : Cut X} (haa : a.x < a'.x) {m v η M : ℝ} (hm : mass l r = mass a a' + m)
    (hv : r.x-l.x = a'.x-a.x+v) (hm0 : 0 ≤ m) (hv0 : 0 ≤ v) (hη : 0 < η)
    (h1 : η ≤ height a a') (hM : height a a' ≤ M) (hM1 : 1 ≤ M) :
    s a a' - s l r ≤ X.length*(2*M^2*v + 2/η*m) := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  set p := height a a' with hp
  have hp0 : 0 < p := hη.trans_le h1
  have e1 := height_mul haa
  rcases hsc with rfl | rfl
  · rw [lsScore_sq hX haa, lsScore_sq hX hlr, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    have a1 := sq_line hlr p
    have a2 : sq a a' = p^2*(a'.x-a.x) := rfl
    have a3 : p^2*v ≤ M^2*v := by gcongr
    have a4 : 0 ≤ M^2*v := by positivity
    have a5 : 0 ≤ 2/η*m := by positivity
    have a6 : 0 ≤ p*m := by positivity
    rw [hm, hv, ← e1] at a1
    rw [a2]
    nlinarith
  · rw [logScore_mass hX, logScore_mass hX, ← mul_sub]
    have a1 := log_line hlr hp0
    have a2 : -Real.log p ≤ 1/η-1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
      rw [Real.log_inv] at this
      have h3 : p⁻¹ ≤ 1/η := by rw [one_div]; exact inv_anti₀ hη h1
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hm0
    have a4 : p*v ≤ M^2*v := by
      have : p ≤ M^2 := hM.trans (le_self_pow₀ hM1 (by norm_num))
      gcongr
    rw [hm, hv] at a1
    have key : mass a a'*Real.log p - mass l r*Real.log (height l r) ≤ M^2*v + 1/η*m := by
      rw [hm]; linarith
    calc _ ≤ 2*X.length*(M^2*v + 1/η*m) := by gcongr
      _ = _ := by ring

/-- **The best cut of a long bin leaves a share β of the width on both sides.** -/
theorem tame_cut {w θ C Δ κ : ℝ} (h : Tame f s w θ C Δ) (hS : Shape f b B K)
    (hs : SlopeOn f 0 1 κ) (hX : X ≠ []) (hsc : s = lsScore ∨ s = logScore) (h0 : 0 ≤ l.x)
    (h1 : r.x ≤ 1) (hlr : l.x < r.x) (hb : Best (realRule w) (scoreGain s) l c r) {β g : ℝ}
    (hβ1 : β ≤ 1/2) (h2 : 2*θ ≤ r.x-l.x)
    (h3 : 2*(C*Δ) ≤ (b/2)^2*(r.x-l.x)) (h4 : 128*(C*Δ) ≤ κ^2*(r.x-l.x)^3)
    (hg : g = κ^2/(128*(B+1))) (h5 : 8*K^2/b*β ≤ g/4)
    (h6 : (1 + 2*(B+1)^2*C + 4/b + 16/b)*(C*Δ) ≤ g/4*(r.x-l.x)^3) :
    β*(r.x-l.x) ≤ c.x-l.x ∧ β*(r.x-l.x) ≤ r.x-c.x := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  have hbp := hS.pos
  have hB := hS.one_le
  have hκ := hs.pos
  have hC := h.C1
  have hΔ := h.Δ0
  have hL := sub_pos.mpr hlr
  have hg0 : 0 < g := by rw [hg]; positivity
  have hCΔ : 0 < C*Δ := by positivity
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hb.1
  have hmid := middle_gain (d := cutAt X ((l.x+r.x)/2)) h hS hs hX hsc h0 h1 hlr rfl h2 h3 h4
  have hwθ := h.wθ
  have hbest := hmid.trans (hb.2 _ ⟨⟨by change _ < (l.x+r.x)/2; linarith,
    by change (l.x+r.x)/2 < _; linarith⟩, by change _ ≤ (l.x+r.x)/2-_; linarith,
    by change _ ≤ _-(l.x+r.x)/2; linarith⟩)
  rw [← hg] at hbest
  set L := r.x-l.x with hLdef
  have t1 : 0 ≤ 2*(B+1)^2*C*(C*Δ) := by positivity
  have t2 : 0 ≤ 4/b*(C*Δ) := by positivity
  have t3 : 0 ≤ 16/b*(C*Δ) := by positivity
  have hgL : 0 < g*L^3 := by positivity
  -- a short piece m, v and the rest a, a'
  have small (a a' : Cut X) (haa : a.x < a'.x) (a0 : 0 ≤ a.x) (a1 : a'.x ≤ 1) {m v σ : ℝ}
      (hm : mass l r = mass a a' + m) (hv : L = a'.x-a.x+v) (hm0 : 0 ≤ m) (hv0 : 0 ≤ v)
      (hvθ : v ≤ θ) (hmC : m ≤ C*Δ) (hσ : σ ≤ X.length*(C*Δ))
      (hsum : scoreGain s l c r = σ + s a a' - s l r) : False := by
    have hlong : L/2 ≤ a'.x-a.x := by linarith
    have hh := h.height hS a0 a1 haa (by linarith) (by
      refine le_trans (by linarith : C*Δ ≤ (b/2)^2*(L/2)) (by gcongr))
    have h7 := rest_score hX hsc hlr haa hm hv hm0 hv0 (η := b/2) (M := B+1) (by positivity)
      hh.1 hh.2 (by linarith)
    have h8 : 2*(B+1)^2*v + 2/(b/2)*m ≤ (2*(B+1)^2*C + 4/b)*(C*Δ) := by
      have e : 2/(b/2) = 4/b := by field_simp; norm_num
      rw [e, add_mul]
      have h9 : v ≤ C*(C*Δ) := (hvθ.trans h.θΔ).trans (le_mul_of_one_le_left hCΔ.le hC)
      refine add_le_add ?_ (by gcongr)
      calc _ ≤ 2*(B+1)^2*(C*(C*Δ)) := by gcongr
        _ = _ := by ring
    have h9 := mul_le_mul_of_nonneg_left h8 hn.le
    have h10 : X.length*(g*L^3) ≤ X.length*(C*Δ + (2*(B+1)^2*C + 4/b)*(C*Δ)) := by
      rw [hsum] at hbest; linarith
    have h11 := le_of_mul_le_mul_left h10 hn
    linarith
  -- a cut close to an end, with two long parts
  have large (h7 : θ ≤ c.x-l.x) (h8 : θ ≤ r.x-c.x)
      (h9 : (c.x-l.x)*(r.x-c.x) ≤ β*L*L) : False := by
    have hN := noise_two (f := f) ⟨c1, c2⟩ (h.long l c h0 (c2.le.trans h1) h7)
      (h.long c r (h0.trans c1.le) h1 h8)
    have hh := h.height hS h0 h1 hlr (by linarith) (by linarith)
    have k1 := gain_le_quad hX hsc ⟨c1, c2⟩ (η := b/2) (by positivity) (by linarith [hS.le_one])
      hh.1
    have k2 := (quad_noise ⟨c1, c2⟩ (hS.bend_le h0 h1 ⟨c1, c2⟩)).1
    have k3 := le_of_mul_le_mul_left (hbest.trans k1) hn
    have k4 : K^2*((c.x-l.x)*(r.x-c.x)*(r.x-l.x)) ≤ K^2*(β*L*L*L) := by gcongr
    have k5 : quad l c r ≤ 4*(C*Δ) + 2*(K^2*(β*L*L*L)) := by linarith
    have k6 : 2/(b/2)*quad l c r ≤ 4/b*(4*(C*Δ) + 2*(K^2*(β*L*L*L))) := by
      have e : 2/(b/2) = 4/b := by field_simp; norm_num
      rw [e]; gcongr
    have k7 : 4/b*(4*(C*Δ) + 2*(K^2*(β*L*L*L))) = 16/b*(C*Δ) + 8*K^2/b*β*L^3 := by ring
    have k8 : 8*K^2/b*β*L^3 ≤ g/4*L^3 := by gcongr
    linarith
  have hβL : β*L ≤ L/2 := by nlinarith
  constructor
  · by_contra hneg
    have hneg := not_le.mp hneg
    rcases lt_or_ge (c.x-l.x) θ with h7 | h7
    · obtain ⟨p1, p2⟩ := h.short l c h0 (c2.le.trans h1) c3 h7 c1
      exact small c r c2 (h0.trans c1.le) h1 (by rw [mass_add l c r]; ring) (by rw [hLdef]; ring)
        (mass_nonneg c1) (sub_pos.mpr c1).le h7.le p2 p1 (by unfold scoreGain; ring)
    · exact large h7 (by linarith) (mul_le_mul hneg.le (by linarith) (sub_pos.mpr c2).le
        (by linarith [sub_pos.mpr c1]))
  · by_contra hneg
    have hneg := not_le.mp hneg
    rcases lt_or_ge (r.x-c.x) θ with h7 | h7
    · obtain ⟨p1, p2⟩ := h.short c r (h0.trans c1.le) h1 c4 h7 c2
      exact small l c c1 h0 (c2.le.trans h1) (mass_add l c r) (by rw [hLdef]; ring)
        (mass_nonneg c2) (sub_pos.mpr c2).le h7.le p2 p1 (by unfold scoreGain; ring)
    · exact large (by linarith) h7 (by
        rw [mul_comm]
        exact mul_le_mul hneg.le (by linarith) (sub_pos.mpr c1).le (by linarith [sub_pos.mpr c2]))

/-- If the cuts of bins longer than ρ leave a share β, stopping at width ρ gives bins of width
between βρ and ρ. -/
theorem even_tree {A : Rule X} {gain : Cut X → Cut X → Cut X → ℝ} {β ρ : ℝ} (hβ : 0 ≤ β)
    (hA : ∀ l c r, A l c r → Inside l c r)
    (hcut : ∀ l c r : Cut X, 0 ≤ l.x → r.x ≤ 1 → ρ < r.x-l.x → Best A gain l c r →
      β*(r.x-l.x) ≤ c.x-l.x ∧ β*(r.x-l.x) ≤ r.x-c.x)
    (hfull : ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → ρ < r.x-l.x → ∃ c, A l c r)
    (hT : Grown A gain l T r) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hw : β*ρ ≤ r.x-l.x) :
    ∃ P, Prunes P T ∧ Leaves (fun l r => β*ρ ≤ r.x-l.x ∧ r.x-l.x ≤ ρ) l P r := by
  induction hT with
  | @leaf l r hn =>
    refine ⟨.leaf, .stop _, hw, ?_⟩
    by_contra hlt
    obtain ⟨c, hc⟩ := hfull l r h0 h1 (not_le.mp hlt)
    exact hn c hc
  | @node l c r L R hb hL hR ihL ihR =>
    by_cases hs : r.x-l.x ≤ ρ
    · exact ⟨.leaf, .stop _, hw, hs⟩
    · obtain ⟨b1, b2⟩ := hcut l c r h0 h1 (not_le.mp hs) hb
      obtain ⟨c1, c2⟩ := hA _ _ _ hb.1
      have b3 : β*ρ ≤ β*(r.x-l.x) := mul_le_mul_of_nonneg_left (not_le.mp hs).le hβ
      obtain ⟨P, p1, p2⟩ := ihL h0 (c2.le.trans h1) (b3.trans b1)
      obtain ⟨Q, q1, q2⟩ := ihR (h0.trans c1.le) h1 (b3.trans b2)
      exact ⟨.node c P Q, .keep c p1 q1, p2, q2⟩

end GrownTree
