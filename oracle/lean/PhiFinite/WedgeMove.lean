module

public import PhiFinite.WedgeLine

/-! # The knot in the window moves to another height

9.6(a) of `oracle/notes/phi-law-finite.md`. The outer knots stay, and the knot in the window goes to
the highest even point or to the highest point.

* `high_attained`, `even_attained`: the heights of the window as rises over a.
* `slope_near`: the slopes from the place p and from the place a.
* `mild_near`: a mild knot gives outer knots for its window.
* `mild_line`, `outer_line`: from the chain to the line, and from a line to a chain.
* `move_cost`: the cost after the move, with any set that is changed in the window only.
* `move_even`, `move_fine`: the two moves of the note. -/

open Set
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y : ℝ} {g : ℕ → ℝ} {i j p t a N M : ℕ}

/-! ### The heights of the window -/

theorem steps_psum (a : ℕ) (g : ℕ → ℝ) (l : ℕ) :
    psum (stepsFrom a g) l = psum g (a+l) - psum g a := by
  rw [psum_add]; exact (add_sub_cancel_left _ _).symm

theorem rise_le_high (h1 : a ≤ t) (h2 : t < a + N) : psum g t - psum g a ≤ high a N g := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [← steps_psum]; exact le_top (by omega)

theorem rise_le_even (h1 : a ≤ t) (h2 : t < a + N) (ha : Even a) (ht : Even t) :
    psum g t - psum g a ≤ highEven a N g := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [← steps_psum]
  exact le_topPar (by omega) (Nat.even_iff.1 ((Nat.even_add.1 ht).1 ha))

theorem high_attained (hN : 0 < N) (a : ℕ) (g : ℕ → ℝ) :
    ∃ t, a ≤ t ∧ t < a + N ∧ psum g t - psum g a = high a N g := by
  rcases top_cases 0 (stepsFrom a g) (N-1) with h | ⟨l, hl, h⟩
  · exact ⟨a, le_rfl, by omega, by rw [high, h, sub_self]⟩
  · exact ⟨a+l, by omega, by omega, by rw [high, h, steps_psum]⟩

theorem even_attained (hN : 0 < N) (ha : Even a) (g : ℕ → ℝ) :
    ∃ t, a ≤ t ∧ t < a + N ∧ Even t ∧ psum g t - psum g a = highEven a N g := by
  by_contra! h
  have h0 := lt_of_le_of_ne (rise_le_even (g := g) le_rfl (by omega : a < a + N) ha ha)
    (h a le_rfl (by omega) ha)
  rw [sub_self] at h0
  have h2 : topPar 0 0 (stepsFrom a g) (N-1) < highEven a N g := by
    refine (Finset.fold_max_lt _).mpr ⟨h0, fun l hl => ?_⟩
    rw [Finset.mem_filter, Finset.mem_range] at hl
    have h1 : Even (a+l) := ha.add (Nat.even_iff.2 hl.2)
    rw [steps_psum]
    exact lt_of_le_of_ne (rise_le_even (by omega) (by omega) ha h1)
      (h (a+l) (by omega) (by omega) h1)
  exact h2.false

theorem gap_eq (a N : ℕ) (g : ℕ → ℝ) : gap a N g = high a N g - highEven a N g := rfl

theorem high_floor (a N : ℕ) (g : ℕ → ℝ) : 0 ≤ high a N g := floor_le_top _ _ _

theorem even_floor (a N : ℕ) (g : ℕ → ℝ) : 0 ≤ highEven a N g := floor_le_topPar _ _ _ _

theorem even_le_high (a N : ℕ) (g : ℕ → ℝ) : highEven a N g ≤ high a N g := topPar_le_top _ _ _ _

/-! ### From the place p to the place a -/

/-- Two slopes to the same outer point. -/
theorem slope_near {ρ Y L D Z σ σ' : ℝ} (hρ : 0 < ρ) (hL : ρ/2 ≤ L + D) (hσ : |σ| ≤ Y)
    (h : σ' * (L+D) = σ * L + Z) : |σ' - σ| ≤ 2/ρ * (|Z| + Y*|D|) := by
  have h1 : 0 < L + D := by linarith
  have h2 : (σ' - σ) * (L+D) = Z - σ*D := by linarith
  have h3 : |σ' - σ| * (L+D) ≤ |Z| + Y*|D| := by
    calc |σ' - σ| * (L+D) = |Z - σ*D| := by rw [← h2, abs_mul, abs_of_pos h1]
      _ ≤ |Z| + |σ*D| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; gcongr
  calc |σ' - σ| = 2/ρ * (|σ' - σ| * (ρ/2)) := by field_simp
    _ ≤ 2/ρ * (|σ' - σ| * (L+D)) := by gcongr
    _ ≤ _ := by gcongr

/-- A mild knot near a: the outer knots at the place a, and the change of the kink. -/
theorem mild_near {P : Finset ℕ} (hδ : 0 < δ) (hρ : 0 < ρ) (h : Mild δ ρ Y P a N g i p j)
    (hNρ : δ*N ≤ ρ/2) (hjM : j ≤ M)
    (hD : δ*|(p:ℝ)-a| ≤ ρ/4) (hZ : √δ*|psum g p - psum g a| ≤ ρ/4*Y) :
    Outer δ ρ Y a N M g i j ∧ |kink δ g i a j - kink δ g i p j| ≤
      4/ρ * (√δ*|psum g p - psum g a| + Y*(δ*|(p:ℝ)-a|)) := by
  obtain ⟨n1, n2, hap, hpN, h1, h2, h3, h4, h5, -⟩ := h
  have hip := n1.2.2.1
  have hpj := n2.2.2.1
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hsub {x y : ℕ} (hxy : δ*((x:ℝ)) < δ*(y:ℝ)) : x < y := by
    exact_mod_cast lt_of_mul_lt_mul_left hxy hδ.le
  have hap' : δ*(a:ℝ) < δ*p := by gcongr
  have hpN' : δ*(p:ℝ) < δ*(a:ℝ) + δ*N := by
    rw [← mul_add]; gcongr; exact_mod_cast hpN
  have hY : 0 < Y := by
    have : δ*((j:ℝ)-i) = δ*((p:ℝ)-i) + δ*((j:ℝ)-p) := by ring
    linarith
  have hia : i < a := hsub (by linarith)
  have hNj : a + N < j := hsub (by push_cast; linarith)
  have haj : a < j := by omega
  have hD1 : |δ*((p:ℝ)-a)| = δ*|(p:ℝ)-a| := by rw [abs_mul, abs_of_pos hδ]
  have hZ1 : |√δ*(psum g p - psum g a)| = √δ*|psum g p - psum g a| := by
    rw [abs_mul, abs_of_pos hs]
  have hσ {x : ℝ} (hx : |x| ≤ Y*√δ) : |x/√δ| ≤ Y := by
    rw [abs_div, abs_of_pos hs]; exact (div_le_iff₀ hs).2 hx
  have q1 := slope_near (L := δ*((p:ℝ)-i)) (D := -(δ*((p:ℝ)-a)))
    (Z := -(√δ*(psum g p - psum g a))) (σ' := MeshExcess.slope g i a/√δ) hρ (by linarith) (hσ h4)
    (by
      have e1 := slope_rise hδ g hip
      have e2 := slope_rise hδ g hia
      linear_combination e1 - e2)
  have q2 := slope_near (L := δ*((j:ℝ)-p)) (D := δ*((p:ℝ)-a))
    (Z := √δ*(psum g p - psum g a)) (σ' := MeshExcess.slope g a j/√δ) hρ (by linarith) (hσ h5)
    (by
      have e1 := slope_rise hδ g hpj
      have e2 := slope_rise hδ g haj
      linear_combination e1 - e2)
  rw [abs_neg, abs_neg, hD1, hZ1] at q1
  rw [hD1, hZ1] at q2
  have q3 : 2/ρ*(√δ*|psum g p - psum g a| + Y*(δ*|(p:ℝ)-a|)) ≤ Y := by
    calc _ ≤ 2/ρ*(ρ/4*Y + Y*(ρ/4)) := by gcongr
      _ = Y := by field_simp; norm_num
  have hsl {x y : ℝ} (hx : |x/√δ - y/√δ| ≤ Y) (hy : |y| ≤ Y*√δ) : |x| ≤ 2*Y*√δ := by
    have h6 : |x/√δ| ≤ 2*Y := by
      have := abs_sub_abs_le_abs_sub (x/√δ) (y/√δ)
      linarith [hσ hy]
    rw [abs_div, abs_of_pos hs] at h6
    exact (div_le_iff₀ hs).1 h6
  refine ⟨⟨hia, hNj.le, hjM, by linarith, by linarith, by linarith, by linarith,
    hsl (q1.trans q3) h4, hsl (q2.trans q3) h5⟩, ?_⟩
  have e3 : kink δ g i a j - kink δ g i p j =
      (MeshExcess.slope g a j/√δ - MeshExcess.slope g p j/√δ) -
      (MeshExcess.slope g i a/√δ - MeshExcess.slope g i p/√δ) := by rw [kink, kink]; ring
  rw [e3]
  refine (abs_sub _ _).trans ((add_le_add q2 q1).trans (le_of_eq ?_))
  ring

/-! ### The costs -/

theorem line_sub (δ e : ℝ) (S : Set ℕ) (a M : ℕ) (g : ℕ → ℝ) (i j : ℕ) (x y : ℝ) :
    lineCost δ e S a M g i j x = lineCost δ e S a M g i j y +
      2 * √δ * kink δ g i a j * (y - x) := by
  unfold lineCost; ring

theorem Outer.arms {δ ρ Y : ℝ} (hN : 0 < N) (h : Outer δ ρ Y a N M g i j) :
    Arms δ (ρ/2) (2*Y) g i a j := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := h
  exact ⟨o1, by omega, o4, o5, o6, o7, o8, o9⟩

/-- A mild knot costs its line. -/
theorem mild_line : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε → 0 < N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M a : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ → δ ≤ δ₀ →
      Quiet δ Y a g → Mild δ ρ Y (chain δ e S M g) a N g i p j →
        Outer δ ρ Y a N M g i j ∧
        lineCost δ e S a M g i j (psum g p - psum g a) ≤ cost δ e S M g + ε * √δ ∧
        |kink δ g i a j - kink δ g i p j| ≤ ε ∧ ∀ t, a ≤ t → t < a + N →
          2 * √δ * (kink δ g i a j - kink δ g i p j) * (psum g p - psum g t) ≤ ε * √δ := by
  intro e ρ Y ε N he he1 hρ hY hε hN
  set K := 2 * sideK (ρ/2) (2*Y) with hK
  have hK0 : 0 < K := mul_pos two_pos (sideK_pos (by positivity) (by positivity))
  set A := K + 32/ρ*(1+Y) with hA
  have hA0 : 0 < A := by positivity
  set x := min 1 (min (ρ/4) (min ((ρ/4*Y)^2) (min (ε/A) (min ((ε/(8/ρ*(1+Y)))^2)
    (ε/(8/ρ*(1+Y))))))) with hx
  have hx0 : 0 < x := by positivity
  have x1 : x ≤ 1 := min_le_left _ _
  have x2 : x ≤ ρ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have x3 : x ≤ (ρ/4*Y)^2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have x4 : x ≤ ε/A := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have x5 : x ≤ (ε/(8/ρ*(1+Y)))^2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have x6 : x ≤ ε/(8/ρ*(1+Y)) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨δ₁, h1, H1⟩ := window_err 1 Y x N one_pos hY hx0 hN
  refine ⟨min 1 δ₁, by positivity, fun δ M a S g i p j hδ hδ0 hg hm => ?_⟩
  have hδ1 : δ ≤ 1 := hδ0.trans (min_le_left _ _)
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hs1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
  have hsq (r : ℝ) : (√δ*|r|)^2 = δ*r^2 := by rw [mul_pow, Real.sq_sqrt hδ.le, sq_abs]
  -- the squares and the places in the window
  have E (t : ℕ) (h1 : a ≤ t) (h2 : t ≤ a + N) :
      (√δ*|psum g t - psum g a|)^2 + δ*|(t:ℝ)-a| ≤ x*√δ ∧ δ*|(t:ℝ)-a| ≤ x := by
    have := H1 δ a t g hδ (hδ0.trans (min_le_right _ _)) hg h1 h2
    rwa [one_mul, ← hsq] at this
  have Z0 (t : ℕ) : 0 ≤ √δ*|psum g t - psum g a| := by positivity
  have D0 (t : ℕ) : 0 ≤ δ*|(t:ℝ)-a| := by positivity
  have hxs : x*√δ ≤ x := mul_le_of_le_one_right hx0.le hs1
  have Z2 (t : ℕ) (h1 : a ≤ t) (h2 : t ≤ a + N) : (√δ*|psum g t - psum g a|)^2 ≤ x := by
    linarith [(E t h1 h2).1, D0 t]
  have Z1 (t : ℕ) (h1 : a ≤ t) (h2 : t ≤ a + N) : √δ*|psum g t - psum g a| ≤ 1 :=
    (sq_le_one_iff₀ (Z0 t)).1 ((Z2 t h1 h2).trans x1)
  have hap := hm.2.2.1.le
  have hpN := hm.2.2.2.1.le
  have hNρ : δ*N ≤ ρ/2 := by
    have h3 := (E (a+N) (Nat.le_add_right _ _) le_rfl).2
    rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg N)] at h3
    linarith
  obtain ⟨hO, hk⟩ := mild_near hδ hρ hm hNρ (pts_le hm.2.1.2.1) ((E p hap hpN).2.trans x2)
    ((sq_le_sq₀ (Z0 p) (by positivity)).1 ((Z2 p hap hpN).trans x3))
  set Zp := √δ*|psum g p - psum g a| with hZp
  set Dp := δ*|(p:ℝ)-a| with hDp
  have Ep := E p hap hpN
  have hZp0 : 0 ≤ Zp := Z0 p
  have hDp0 : 0 ≤ Dp := D0 p
  have hZp1 : Zp ≤ 1 := Z1 p hap hpN
  have hZY : Zp + Y*Dp ≤ (1+Y)*(Zp+Dp) := by nlinarith [mul_nonneg hY.le hZp0]
  refine ⟨hO, ?_, ?_, fun t hat htN => ?_⟩
  · have h3 := (abs_le.1 (via_line (t := p) (by positivity) hδ hδ1 he he1 S M (hO.arms hN)
      hm.1.2.2.1 hm.2.1.2.2.1 (by linarith [Ep.2]))).1
    have h4 := via_le_cost hm.1 hm.2.1
    have h5 := wall_nonneg (S := S) (M := M) hδ he g p
    have hij : (0:ℝ) < (j:ℝ) - i := len_pos (hm.1.2.2.1.trans hm.2.1.2.2.1)
    have h6 : 0 ≤ √e * (δ*√δ) * ((j:ℝ) - i) * flagF g p :=
      mul_nonneg (by positivity) (flagF_nonneg g p)
    have h7 : K * (Zp^2 + Dp) ≤ ε*√δ := by
      calc _ ≤ A * (x*√δ) := by
            have : K ≤ A := by rw [hA]; linarith [show 0 < 32/ρ*(1+Y) by positivity]
            exact mul_le_mul this Ep.1 (by positivity) hA0.le
        _ ≤ A * (ε/A*√δ) := by gcongr
        _ = ε*√δ := by field_simp
    rw [hZp, hsq] at h7
    linarith
  · have h3 : Zp ≤ ε/(8/ρ*(1+Y)) :=
      (sq_le_sq₀ hZp0 (by positivity)).1 ((Z2 p hap hpN).trans x5)
    have h4 : Dp ≤ ε/(8/ρ*(1+Y)) := Ep.2.trans x6
    calc _ ≤ 4/ρ*((1+Y)*(Zp+Dp)) := hk.trans (by gcongr)
      _ ≤ 4/ρ*((1+Y)*(ε/(8/ρ*(1+Y)) + ε/(8/ρ*(1+Y)))) := by gcongr
      _ = ε := by field_simp; ring
  · have Et := E t hat htN.le
    set Zt := √δ*|psum g t - psum g a| with hZt
    set Dt := δ*|(t:ℝ)-a|
    have hZt0 : 0 ≤ Zt := Z0 t
    have hDt0 : 0 ≤ Dt := D0 t
    have hZt1 : Zt ≤ 1 := Z1 t hat htN.le
    have h3 : |√δ * (psum g p - psum g t)| ≤ Zp + Zt := by
      rw [abs_mul, abs_of_pos hs, hZp, hZt, ← mul_add]
      gcongr
      calc _ = |(psum g p - psum g a) - (psum g t - psum g a)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h4 : (Zp+Dp)*(Zp+Zt) ≤ 2*((Zp^2+Dp) + (Zt^2+Dt)) := by
      nlinarith [sq_nonneg (Zp-Zt), mul_nonneg hDp0 (sub_nonneg.2 hZp1),
        mul_nonneg hDp0 (sub_nonneg.2 hZt1), sq_nonneg Zt]
    calc 2 * √δ * (kink δ g i a j - kink δ g i p j) * (psum g p - psum g t)
        = 2 * ((kink δ g i a j - kink δ g i p j) * (√δ * (psum g p - psum g t))) := by ring
      _ ≤ 2 * (|kink δ g i a j - kink δ g i p j| * |√δ * (psum g p - psum g t)|) := by
          rw [← abs_mul]; gcongr; exact le_abs_self _
      _ ≤ 2 * (4/ρ*((1+Y)*(Zp+Dp)) * (Zp+Zt)) := by
          gcongr; exact hk.trans (by gcongr)
      _ = 8/ρ*(1+Y) * ((Zp+Dp)*(Zp+Zt)) := by ring
      _ ≤ 8/ρ*(1+Y) * (2*((Zp^2+Dp) + (Zt^2+Dt))) := by gcongr
      _ ≤ 8/ρ*(1+Y) * (2*(x*√δ + x*√δ)) := by gcongr; exacts [Ep.1, Et.1]
      _ = 32/ρ*(1+Y) * (x*√δ) := by ring
      _ ≤ A * (ε/A*√δ) := by gcongr; rw [hA]; linarith
      _ = ε*√δ := by field_simp

/-- A chain with a knot in the window costs at most the line and the tax. -/
theorem outer_line : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε → 0 < N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M a : ℕ) (S S' : Set ℕ) (g : ℕ → ℝ) (i t j : ℕ), 0 < δ →
      δ ≤ δ₀ → Quiet δ Y a g → Outer δ ρ Y a N M g i j → a ≤ t → t < a + N → t ∉ S' →
      (∀ k, k < a ∨ a + N ≤ k → (k ∈ S' ↔ k ∈ S)) →
        cost δ e S' M g ≤ lineCost δ e S a M g i j (psum g t - psum g a) +
          √δ * (√e * (δ * ((j:ℝ) - i)) + ε) := by
  intro e ρ Y ε N he he1 hρ hY hε hN
  have hK := sideK_pos (r := ρ/2) (R := 2*Y) (by positivity) (by positivity)
  obtain ⟨δ₁, h1, H1⟩ := window_err (2 * sideK (ρ/2) (2*Y)) Y ε N (by positivity) hY hε hN
  obtain ⟨δ₂, h2, H2⟩ := window_err (2 * sideK (ρ/2) (2*Y)) Y (ρ/2/2) N (by positivity) hY
    (by positivity) hN
  refine ⟨min 1 (min δ₁ δ₂), by positivity,
    fun δ M a S S' g i t j hδ hδ0 hg hO hat htN htS hSS => ?_⟩
  have hδ1 : δ ≤ 1 := hδ0.trans (min_le_left _ _)
  have a1 := H1 δ a t g hδ (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))) hg hat htN.le
  have a2 := H2 δ a t g hδ (hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))) hg hat htN.le
  have o1 := hO.1
  have o2 := hO.2.1
  have a3 := (abs_le.1 (via_line (t := t) (by positivity) hδ hδ1 he he1 S M (hO.arms hN) (by omega)
    (by omega) a2.2)).2
  have a4 := cost_le_via (δ := δ) (e := e) (g := g) (i := i) (p := t) (j := j) (S := S) (S' := S')
    (by omega) (by omega) hO.2.2.1 htS
    fun k hk => hSS k (by omega)
  have hij : (0:ℝ) < (j:ℝ) - i := len_pos (by omega)
  have a5 : √e * (δ*√δ) * ((j:ℝ) - i) * flagF g t ≤ √e * (δ*√δ) * ((j:ℝ) - i) * 1 := by
    gcongr; exact flagF_le_one g t
  have e1 : √δ * (√e * (δ * ((j:ℝ) - i)) + ε) = √e * (δ*√δ) * ((j:ℝ) - i) * 1 + ε * √δ := by ring
  rw [e1]
  linarith [a1.1]

/-- **The move.** -/
theorem move_cost : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε → 0 < N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M a : ℕ) (S S' : Set ℕ) (g : ℕ → ℝ) (i p j t : ℕ), 0 < δ →
      δ ≤ δ₀ → Quiet δ Y a g → Mild δ ρ Y (chain δ e S M g) a N g i p j →
      a ≤ t → t < a + N → t ∉ S' → (∀ k, k < a ∨ a + N ≤ k → (k ∈ S' ↔ k ∈ S)) →
        cost δ e S' M g ≤ cost δ e S M g + √δ * (2 * kink δ g i p j * (psum g p - psum g t) +
          √e * (δ * ((j:ℝ) - i)) + ε) := by
  intro e ρ Y ε N he he1 hρ hY hε hN
  obtain ⟨δ₁, h1, H1⟩ := mild_line e ρ Y (ε/3) N he he1 hρ hY (by positivity) hN
  obtain ⟨δ₂, h2, H2⟩ := outer_line e ρ Y (ε/3) N he he1 hρ hY (by positivity) hN
  refine ⟨min δ₁ δ₂, by positivity, fun δ M a S S' g i p j t hδ hδ0 hg hm hat htN htS hSS => ?_⟩
  obtain ⟨b1, b2, -, b4⟩ := H1 δ M a S g i p j hδ (hδ0.trans (min_le_left _ _)) hg hm
  have b5 := H2 δ M a S S' g i t j hδ (hδ0.trans (min_le_right _ _)) hg b1 hat htN htS hSS
  rw [line_sub δ e S a M g i j _ (psum g p - psum g a)] at b5
  have b6 := b4 t hat htN
  linarith

theorem win_out {c : ℕ} (hN : 0 < N) (S : Set ℕ) (k : ℕ) (hk : k < c*N ∨ c*N + N ≤ k) :
    k ∈ S ∪ win N c ↔ k ∈ S := by
  refine ⟨fun h => h.resolve_right fun h1 => ?_, fun h => .inl h⟩
  have h2 := (Nat.div_eq_iff hN).1 h1.2
  omega

/-- **From above.** The window c is fine. The knot p moves to the highest even point. -/
theorem move_even : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε → 0 < N →
    Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ →
      δ ≤ δ₀ → Even M → (c+1)*N ≤ M → (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g →
      Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
        cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
          √δ * (2 * kink δ g i p j * gap (c*N) N g + √e * (δ * ((j:ℝ) - i)) + ε) := by
  intro e ρ Y ε N he he1 hρ hY hε hN hNe
  obtain ⟨δ₀, h0, H⟩ := move_cost e ρ Y ε N he he1 hρ hY hε hN
  refine ⟨δ₀, h0, fun δ M c S g i p j hδ hδ0 _ _ hS hg hm => ?_⟩
  obtain ⟨t, h1, h2, h3, h4⟩ := even_attained hN (hNe.mul_left c) g
  have h5 := H δ M (c*N) S (S ∪ win N c) g i p j t hδ hδ0 hg hm h1 h2
    (fun h => Nat.not_even_iff_odd.2 (h.elim (hS t) fun h => h.1) h3) (win_out hN S)
  have hk := hm.2.2.2.2.2.2.2.2.2
  have h6 := rise_le_high (g := g) hm.2.2.1.le hm.2.2.2.1
  have h7 : psum g p - psum g t ≤ gap (c*N) N g := by rw [gap_eq]; linarith
  refine h5.trans ?_
  gcongr

/-- **From below.** The window c is coarse. The knot p moves to the highest point. -/
theorem move_fine : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε → 0 < N →
    Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ →
      δ ≤ δ₀ → Even M → (c+1)*N ≤ M → (∀ k ∈ S, Odd k ∧ k / N ≠ c) → Quiet δ Y (c*N) g →
      Mild δ ρ Y (chain δ e (S ∪ win N c) M g) (c*N) N g i p j →
        cost δ e S M g + √δ * (2 * kink δ g i p j * gap (c*N) N g -
          √e * (δ * ((j:ℝ) - i)) - ε) ≤ cost δ e (S ∪ win N c) M g := by
  intro e ρ Y ε N he he1 hρ hY hε hN hNe
  obtain ⟨δ₀, h0, H⟩ := move_cost e ρ Y ε N he he1 hρ hY hε hN
  refine ⟨δ₀, h0, fun δ M c S g i p j hδ hδ0 hM _ hS hg hm => ?_⟩
  obtain ⟨t, h1, h2, h4⟩ := high_attained hN (c*N) g
  have hdiv {k : ℕ} (h1 : c*N ≤ k) (h2 : k < c*N + N) : k / N = c :=
    (Nat.div_eq_iff hN).2 ⟨h1, by omega⟩
  have h5 := H δ M (c*N) (S ∪ win N c) S g i p j t hδ hδ0 hg hm h1 h2
    (fun h => (hS t h).2 (hdiv h1 h2)) fun k hk => (win_out hN S k hk).symm
  have hk := hm.2.2.2.2.2.2.2.2.2
  have hodd : ∀ k ∈ S ∪ win N c, Odd k := fun k hk => hk.elim (fun h => (hS k h).1) fun h => h.1
  have hp : Even p := by
    by_contra h
    exact wall_avoid hδ he hodd hM g p hm.1.2.1
      (.inr ⟨Nat.not_even_iff_odd.1 h, hdiv hm.2.2.1.le hm.2.2.2.1⟩)
  have h6 := rise_le_even (g := g) hm.2.2.1.le hm.2.2.2.1 (hNe.mul_left c) hp
  have h7 : gap (c*N) N g ≤ psum g t - psum g p := by rw [gap_eq]; linarith
  have h8 : √δ * (2 * kink δ g i p j * gap (c*N) N g) ≤
      √δ * (2 * kink δ g i p j * (psum g t - psum g p)) := by gcongr
  linarith

end OracleCount.PhiFinite
