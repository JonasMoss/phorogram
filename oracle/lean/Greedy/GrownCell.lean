import Greedy.GrownCalm

/-!
# The cell of a cut with a cheap neighbour is bad

`calm_cell` translates the peak and the calm next to a best cut from the noise of the cuts into the
counts at the grid points, which is what `BadCell` is about.
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {X : List ℝ} {A : Rule X} {l c r d e : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ}
  {b B K : ℝ} {τ : ℕ → ℝ}

theorem Shape.exists_place (h : Shape f b B K) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    ∃ y ∈ Icc (0:ℝ) 1, n * prim f y = i := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : ContinuousOn (prim f) (Icc 0 1) :=
    (intervalIntegral.continuous_primitive (fun a b => h.cont.intervalIntegrable a b) 0).continuousOn
  have h0 : prim f 0 = 0 := prim_zero
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc zero_le_one hc
    (show (i:ℝ)/n ∈ Icc (prim f 0) (prim f 1) by
      rw [h0, h.total]; exact ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hi)⟩)
  exact ⟨y, hy, by rw [e]; field_simp⟩

/-- The distance of two places against the mass between them. -/
theorem Shape.dist (h : Shape f b B K) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    b*|y-x| ≤ |prim f y - prim f x| ∧ |prim f y - prim f x| ≤ B*|y-x| ∧
      (prim f x ≤ prim f y → x ≤ y) := by
  have one {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      b*|y-x| ≤ |prim f y - prim f x| ∧ |prim f y - prim f x| ≤ B*|y-x| := by
    have a1 := h.prim_low hx hxy hy
    have a2 := h.prim_high hx hxy hy
    have a3 := mul_nonneg h.pos.le (sub_nonneg.mpr hxy)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (a3.trans a1)]
    exact ⟨a1, a2⟩
  have o3 : prim f x ≤ prim f y → x ≤ y := fun h' => by
    by_contra hn
    have := h.prim_low hy.1 (not_le.mp hn).le hx.2
    nlinarith [mul_pos h.pos (sub_pos.mpr (not_le.mp hn))]
  rcases le_total x y with hle | hle
  · exact ⟨(one hx.1 hle hy.2).1, (one hx.1 hle hy.2).2, o3⟩
  · have := one hy.1 hle hx.2
    rw [abs_sub_comm x y, abs_sub_comm (prim f x)] at this
    exact ⟨this.1, this.2, o3⟩

/-- Next to each grid point there is an allowed cut, and its noise is read off the counts. -/
theorem read_err (h : Shape f b B K) (hR : Reads f X τ) {n t : ℕ} (hn : X.length = n)
    (hn0 : 0 < n) {h₀ γ E C : ℝ} (hA : Rich A h₀ γ) (hc : c.x ∈ Icc (0:ℝ) 1) {k : ℕ}
    (k1 : (k:ℝ)*t ≤ n*prim f c.x) (k2 : n*prim f c.x < ((k:ℝ)+1)*t) (k3 : (k+1)*t ≤ n)
    (hmod : ∀ i ≤ t, |τ (k*t+i) - τ (k*t)| ≤ E) (hγ : n*B*γ ≤ C) {i : ℕ} (hi : i ≤ n) :
    ∃ y ∈ Icc (0:ℝ) 1, n*prim f y = i ∧ ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → h₀ ≤ y-l.x →
      h₀ ≤ r.x-y → ∃ d, A l d r ∧ |d.x-y| ≤ γ ∧ (d.x ∈ Icc (0:ℝ) 1 →
        |n*err f c d - (τ i - τ (k*t))| ≤ E+3+C) := by
  subst hn
  have hn' : (0:ℝ) < X.length := by exact_mod_cast hn0
  obtain ⟨y, hy, ey⟩ := h.exists_place hn0 hi
  refine ⟨y, hy, ey, fun l r h0 h1 g1 g2 => ?_⟩
  obtain ⟨d, hd, hk, hdy⟩ := hA l r y h0 h1 g1 g2
  refine ⟨d, hd, hdy, fun hdm => ?_⟩
  have a1 := hR.low (cutAt X y) i hi hy.1 hy.2 ey.ge
  have a2 := hR.high (cutAt X y) i hi hy.1 hy.2 ey.le
  rw [← hk] at a1 a2
  have a3 : |X.length*prim f d.x - i| ≤ C := by
    rw [← ey, ← mul_sub, abs_mul, abs_of_pos hn']
    calc _ ≤ X.length*(B*|d.x-y|) := by gcongr; exact (h.dist hy hdm).2.1
      _ ≤ X.length*(B*γ) := by have := h.one_le; gcongr
      _ = X.length*B*γ := by ring
      _ ≤ _ := hγ
  have hF0 : 0 ≤ X.length*prim f c.x := le_trans (by positivity) k1
  set i₀ := ⌊X.length*prim f c.x⌋₊
  have b1 : (i₀:ℝ) ≤ X.length*prim f c.x := Nat.floor_le hF0
  have b2 : X.length*prim f c.x < (i₀:ℝ)+1 := Nat.lt_floor_add_one _
  have b3 : k*t ≤ i₀ := Nat.le_floor (by push_cast; exact k1)
  have b4 : i₀ < (k+1)*t := (Nat.floor_lt hF0).mpr (by push_cast; exact k2)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le b3
  have b5 : u + 1 ≤ t := by rw [add_mul, one_mul] at b4; omega
  have c1 := hR.low c i₀ (b4.le.trans k3) hc.1 hc.2 b1
  have c2 := hR.high c (i₀+1) (by omega) hc.1 hc.2 (by push_cast; exact b2.le)
  have m1 := abs_le.mp (hmod u (by omega))
  have m2 := abs_le.mp (hmod (u+1) b5)
  rw [← hu] at m1
  rw [← add_assoc, ← hu] at m2
  push_cast at c2
  have e : X.length*err f c d = ((d.k:ℝ) - X.length*prim f d.x) - (c.k - X.length*prim f c.x) := by
    unfold err mass; field_simp; ring
  rw [e]
  rw [abs_le] at a3 ⊢
  constructor <;> linarith [a3.1, a3.2, m1.1, m1.2, m2.1, m2.2]

/-- What is known about the part next to c: all allowed cuts away from its ends have little noise. -/
def QuietPart (f : ℝ → ℝ) (A : Rule X) (a q D : ℝ) (l r : Cut X) : Prop :=
  |err f l r| ≤ D*(r.x-l.x) ∧ ∀ d, A l d r → a ≤ d.x-l.x → a ≤ r.x-d.x → noiseSq f l d r ≤ q

set_option maxHeartbeats 800000 in
/-- **A peak with a quiet part next to it sits in a bad cell.** -/
theorem calm_cell (h : Shape f b B K) (hR : Reads f X τ) {n t : ℕ} (hn : X.length = n)
    {M γ h₀ W D q C : ℝ} (z : Sizes n t M b B γ h₀ W D q C) (hA : Rich A h₀ γ)
    (hin : ∀ l c r, A l c r → Inside l c r) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1)
    (hcl : W ≤ c.x-l.x) (hcr : W ≤ r.x-c.x)
    (hpk : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ d, A l d r → σ*err f c d ≤ D*|d.x-c.x|)
    (hq : QuietPart f A (h₀/2) q D l c ∨ QuietPart f A (h₀/2) q D c r) :
    BadCell n t (steps M) (first M) (blocks M) ((C+9)*√(Real.log M)) (4*√(Real.log M)) (slope M)
      (calm (C+5) M) τ ⌊n*prim f c.x/t⌋₊ := by
  have hbp := h.pos
  have hB := h.one_le
  have hn0 := z.n0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have ht' : (0:ℝ) < t := by exact_mod_cast z.t0
  have hrt : 0 < √(t:ℝ) := Real.sqrt_pos.mpr ht'
  have hrt1 : 1 ≤ √(t:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast z.t0)
  have hrr : √(t:ℝ)*√t = t := Real.mul_self_sqrt ht'.le
  have hL1 : 1 ≤ √(Real.log M) := Real.one_le_sqrt.mpr z.log
  have hC := z.C0
  have hD := z.D0
  have hh₀ : 0 ≤ h₀ := by linarith [z.gam, z.half]
  have hWh : h₀ ≤ W := by
    by_contra hneg
    have := mul_pos (mul_pos hn' hbp) (sub_pos.mpr (not_le.mp hneg))
    have := z.far
    have : 0 ≤ ((steps M:ℝ)+1)*t := by positivity
    linarith
  have hcm : c.x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hnbW : 0 ≤ n*b*W := mul_nonneg (by positivity) (hh₀.trans hWh)
  have hF1 : n*b*W ≤ n*prim f c.x := by
    have := h.prim_low le_rfl hcm.1 hcm.2
    rw [prim_zero, sub_zero, sub_zero] at this
    calc n*b*W ≤ n*b*c.x := by gcongr; linarith
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hF2 : n*b*W ≤ n - n*prim f c.x := by
    have := h.prim_low hcm.1 hcm.2 le_rfl
    rw [h.total] at this
    calc n*b*W ≤ n*b*(1-c.x) := by gcongr; linarith
      _ = n*(b*(1-c.x)) := by ring
      _ ≤ n*(1-prim f c.x) := by gcongr
      _ = _ := by ring
  have hnbh : 0 ≤ n*b*h₀ := by positivity
  have hfar := z.far
  rw [mul_sub] at hfar
  set N := steps M
  set k := ⌊n*prim f c.x/t⌋₊ with hk
  have k1 : (k:ℝ)*t ≤ n*prim f c.x := by
    rw [← le_div_iff₀ ht']
    exact Nat.floor_le (div_nonneg (hnbW.trans hF1) ht'.le)
  have k2 : n*prim f c.x < ((k:ℝ)+1)*t := by
    rw [← div_lt_iff₀ ht']; exact Nat.lt_floor_add_one _
  have hNk : N ≤ k := by
    have : ((N:ℝ)+1)*t < ((k:ℝ)+1)*t := by linarith
    have := lt_of_mul_lt_mul_right this ht'.le
    have : (N:ℝ) < k := by linarith
    exact_mod_cast this.le
  have hkn : (k+N+1)*t ≤ n := by
    have : (((k+N+1)*t : ℕ):ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  refine ⟨hNk, hkn, ?_⟩
  by_cases hmod : ∃ i ≤ t, 4*√(Real.log M)*√t < |τ (k*t+i) - τ (k*t)|
  · exact .inl hmod
  right
  push Not at hmod
  have hk3 : (k+1)*t ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hkn
  -- the grid point number k ± j
  have place (i j : ℕ) (hj : j ≤ N) (hi : i ≤ n) (hij : |(i:ℝ)-k*t| = j*t) :
      ∃ y ∈ Icc (0:ℝ) 1, n*prim f y = i ∧ (n*b)*|y-c.x| ≤ ((j:ℝ)+1)*t ∧ |y-c.x| ≤ W-h₀ ∧
        ((j:ℝ)-1)*t ≤ n*B*|y-c.x| ∧ ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → h₀ ≤ y-l.x → h₀ ≤ r.x-y →
          ∃ d, A l d r ∧ |d.x-y| ≤ γ ∧
            |n*err f c d - (τ i - τ (k*t))| ≤ 4*√(Real.log M)*√t+3+C*√t := by
    obtain ⟨y, hy, ey, hy2⟩ := read_err h hR hn hn0 hA hcm k1 k2 hk3 hmod z.fine hi
    obtain ⟨d1, d2, -⟩ := h.dist hcm hy
    have e1 : n*|prim f y - prim f c.x| = |(i:ℝ) - n*prim f c.x| := by
      rw [← ey, ← mul_sub, abs_mul, abs_of_pos hn']
    have e2 : |(i:ℝ) - n*prim f c.x| ≤ (j+1)*t := by
      have := abs_sub_le (i:ℝ) (k*t) (n*prim f c.x)
      have h3 : |(k:ℝ)*t - n*prim f c.x| ≤ t := by rw [abs_le]; constructor <;> linarith
      linarith
    have e3 : ((j:ℝ)-1)*t ≤ |(i:ℝ) - n*prim f c.x| := by
      have := abs_sub_le (i:ℝ) (n*prim f c.x) (k*t)
      have h3 : |n*prim f c.x - (k:ℝ)*t| ≤ t := by rw [abs_le]; constructor <;> linarith
      linarith
    have p1 : (n*b)*|y-c.x| ≤ ((j:ℝ)+1)*t := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left d1 hn'.le).trans (e1.le.trans e2)
    refine ⟨y, hy, ey, p1, ?_, ?_, fun l r a0 a1 a2 a3 => ?_⟩
    · have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
      refine le_of_mul_le_mul_left ?_ (mul_pos hn' hbp)
      calc _ ≤ ((j:ℝ)+1)*t := p1
        _ ≤ ((N:ℝ)+1)*t := by gcongr
        _ ≤ _ := z.far
    · rw [mul_assoc]
      exact e3.trans (e1.ge.trans (mul_le_mul_of_nonneg_left d2 hn'.le))
    · obtain ⟨d, hd, b1, b2⟩ := hy2 l r a0 a1 a2 a3
      obtain ⟨b3, b4⟩ := hin _ _ _ hd
      exact ⟨d, hd, b1, b2 ⟨a0.trans b3.le, b4.le.trans a1⟩⟩
  have slack : n*γ*b ≤ t := by
    refine le_trans ?_ z.fine'
    have := z.gam
    calc n*γ*b ≤ n*γ*B := by gcongr; linarith [h.le_one]
      _ = _ := by ring
  -- distance of the cut at a grid point
  have near {y x : ℝ} {j : ℕ} (hj : (n*b)*|y-c.x| ≤ ((j:ℝ)+1)*t) (hx : |x-y| ≤ γ) :
      n*|x-c.x| * b ≤ ((j:ℝ)+2)*t := by
    have a1 : |x-c.x| ≤ |x-y| + |y-c.x| := abs_sub_le _ _ _
    calc n*|x-c.x| * b ≤ n*(γ+|y-c.x|)*b := by gcongr; linarith
      _ = n*γ*b + n*b*|y-c.x| := by ring
      _ ≤ _ := by linarith
  obtain ⟨σ, hσ, hpk⟩ := hpk
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hsl0 : 0 ≤ slope M := Real.sqrt_nonneg _
  have hsl1 : slope M ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one z.M0]; linarith [Real.log_le_sub_one_of_pos z.M0]
  -- one side of the peak
  have peak (i j : ℕ) (hj : j ≤ N) (hi : i ≤ n) (hij : |(i:ℝ)-k*t| = j*t) :
      σ*(τ i - τ (k*t))/√t ≤ (C+9)*√(Real.log M) + slope M*j := by
    obtain ⟨y, hy, -, p1, p2, -, p3⟩ := place i j hj hi hij
    have p2' := abs_le.mp p2
    obtain ⟨d, hd, d1, d2⟩ := p3 l r h0 h1 (by linarith) (by linarith)
    have a1 := mul_le_mul_of_nonneg_left (hpk d hd) hn'.le
    have a2 : n*(D*|d.x-c.x|) ≤ ((j:ℝ)+2)*√t*slope M := by
      refine le_of_mul_le_mul_right ?_ hbp
      calc n*(D*|d.x-c.x|)*b = D*(n*|d.x-c.x| * b) := by ring
        _ ≤ D*(((j:ℝ)+2)*t) := mul_le_mul_of_nonneg_left (near p1 d1) hD
        _ = ((j:ℝ)+2)*(D*t) := by ring
        _ ≤ ((j:ℝ)+2)*(b*√t*slope M) :=
          mul_le_mul_of_nonneg_left z.slope (by positivity)
        _ = _ := by ring
    have a3 : σ*(τ i - τ (k*t)) ≤ σ*(n*err f c d) + (4*√(Real.log M)*√t+3+C*√t) := by
      have : |σ*(n*err f c d - (τ i - τ (k*t)))| ≤ 4*√(Real.log M)*√t+3+C*√t := by
        rw [abs_mul, hσ1, one_mul]; exact d2
      have := (abs_le.mp this).1
      linarith
    rw [div_le_iff₀ hrt]
    have a4 : 3 ≤ 3*√(Real.log M)*√(t:ℝ) := by
      linarith [one_le_mul_of_one_le_of_one_le hL1 hrt1]
    have a5 : C*√(t:ℝ) ≤ C*√(Real.log M)*√(t:ℝ) := by
      have := mul_le_mul_of_nonneg_left hL1 hC
      rw [mul_one] at this
      gcongr
    have a6 : 2*√(t:ℝ)*slope M ≤ 2*√(Real.log M)*√(t:ℝ) := by
      calc _ ≤ 2*√(t:ℝ)*√(Real.log M) := by gcongr; linarith
        _ = _ := by ring
    linarith
  -- calmness on one side
  have calmness (J₁ J₂ : Cut X) (hJ : QuietPart f A (h₀/2) q D J₁ J₂) (g0 : 0 ≤ J₁.x)
      (g1 : J₂.x ≤ 1) (i j : ℕ) (hj : j ≤ N) (hfj : first M ≤ j) (hi : i ≤ n)
      (hij : |(i:ℝ)-k*t| = j*t) (hends : J₁ = c ∧ W ≤ J₂.x-c.x ∧ (k:ℝ)*t+t ≤ i ∨
        J₂ = c ∧ W ≤ c.x-J₁.x ∧ (i:ℝ) ≤ k*t) :
      |σ*(τ i - τ (k*t))/√t| ≤ calm (C+5) M*√(j:ℝ) := by
    obtain ⟨y, hy, ey, p1, p2, p4, p3⟩ := place i j hj hi hij
    have p2' := abs_le.mp p2
    have hfj' : (first M:ℝ) ≤ j := by exact_mod_cast hfj
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
    have p5 : h₀ ≤ |y-c.x| := by
      refine le_of_mul_le_mul_left ?_ (show 0 < n*B by positivity)
      calc n*B*h₀ ≤ ((first M:ℝ)-1)*t := z.start
        _ ≤ ((j:ℝ)-1)*t := by gcongr
        _ ≤ _ := p4
    have j1 : (1:ℝ) ≤ j := by
      have := z.first
      linarith [z.log]
    have hjt : 0 < (j:ℝ)*t := by positivity
    -- the noise of a cut near y
    have fin (d : Cut X) (d1 : |d.x-y| ≤ γ) (hE : |err f c d| ≤ √(q*|d.x-c.x|) + D*|d.x-c.x|)
        (d2 : |n*err f c d - (τ i - τ (k*t))| ≤ 4*√(Real.log M)*√t+3+C*√t) :
        |σ*(τ i - τ (k*t))/√t| ≤ calm (C+5) M*√(j:ℝ) := by
      have a1 : n*|d.x-c.x| * b ≤ 3*(j*t) := (near p1 d1).trans (by nlinarith)
      set R := √((j:ℝ)*t)
      have hR0 : 0 < R := Real.sqrt_pos.mpr hjt
      have hR2 : R^2 = j*t := Real.sq_sqrt hjt.le
      have hRe : R = √(j:ℝ)*√t := Real.sqrt_mul (by positivity) _
      have hll : 0 ≤ Real.log (Real.log M) := Real.log_nonneg z.log
      have a2 : n*√(q*|d.x-c.x|) ≤ √(Real.log (Real.log M))/8*R := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg z.q0 (abs_nonneg _)), div_pow,
          Real.sq_sqrt hll, hR2]
        refine le_of_mul_le_mul_right ?_ hbp
        calc (n:ℝ)^2*(q*|d.x-c.x|)*b = n*q*(n*|d.x-c.x| * b) := by ring
          _ ≤ n*q*(3*(j*t)) :=
            mul_le_mul_of_nonneg_left a1 (mul_nonneg hn'.le z.q0)
          _ = 192*n*q*(j*t/64) := by ring
          _ ≤ b*Real.log (Real.log M)*(j*t/64) :=
            mul_le_mul_of_nonneg_right z.quiet (by positivity)
          _ = _ := by ring
      have a3 : n*(D*|d.x-c.x|) ≤ R := by
        refine le_of_mul_le_mul_right ?_ hbp
        calc n*(D*|d.x-c.x|)*b = D*(n*|d.x-c.x| * b) := by ring
          _ ≤ D*(3*(j*t)) := mul_le_mul_of_nonneg_left a1 hD
          _ = 3*D*R*R := by rw [← hR2]; ring
          _ ≤ b*R := by
            gcongr
            refine le_of_sq_le_sq ?_ hbp.le
            calc (3*D*R)^2 = 9*D^2*(j*t) := by rw [mul_pow, hR2]; ring
              _ ≤ 9*D^2*(N*t) := by gcongr
              _ ≤ _ := z.drift
          _ = _ := by ring
      have hsj : 1 ≤ √(j:ℝ) := Real.one_le_sqrt.mpr j1
      have a4 : √(t:ℝ) ≤ R := by rw [hRe]; exact le_mul_of_one_le_left hrt.le hsj
      have a5 : 4*√(Real.log M) ≤ √(j:ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (by linarith [z.log])]
        linarith [z.first]
      have a6 : 4*√(Real.log M)*√t ≤ R := by rw [hRe]; gcongr
      rw [abs_div, abs_mul, hσ1, one_mul, abs_of_pos hrt, div_le_iff₀ hrt, mul_assoc, ← hRe]
      have b1 := mul_le_mul_of_nonneg_left hE hn'.le
      have b2 : |τ i - τ (k*t)| ≤ |n*err f c d| + (4*√(Real.log M)*√t+3+C*√t) := by
        have := abs_sub_abs_le_abs_sub (τ i - τ (k*t)) (n*err f c d)
        rw [abs_sub_comm (τ i - τ (k*t)) (n*err f c d)] at this
        linarith
      rw [abs_mul, abs_of_pos hn'] at b2
      have b3 : C*√(t:ℝ) ≤ C*R := by gcongr
      unfold calm
      linarith
    rcases hends with ⟨rfl, g2, g3⟩ | ⟨rfl, g2, g3⟩
    · have hyc : J₁.x ≤ y := (h.dist hcm hy).2.2 (le_of_mul_le_mul_left
        (by rw [ey]; linarith) hn')
      rw [abs_of_nonneg (sub_nonneg.mpr hyc)] at p5
      obtain ⟨d, hd, d1, d2⟩ := p3 J₁ J₂ g0 g1 p5 (by linarith)
      have d1' := abs_le.mp d1
      have hi' := hin _ _ _ hd
      refine fin d d1 ?_ d2
      rw [abs_of_pos (sub_pos.mpr hi'.1)]
      exact (calm_ends hi' (hJ.2 d hd (by linarith [z.half]) (by linarith [z.half])) hJ.1).1
    · have hyc : y ≤ J₂.x := (h.dist hy hcm).2.2 (le_of_mul_le_mul_left
        (by rw [ey]; linarith) hn')
      rw [abs_of_nonpos (sub_nonpos.mpr hyc), neg_sub] at p5
      obtain ⟨d, hd, d1, d2⟩ := p3 J₁ J₂ g0 g1 (by linarith) p5
      have d1' := abs_le.mp d1
      have hi' := hin _ _ _ hd
      refine fin d d1 ?_ d2
      rw [abs_sub_comm d.x, abs_of_pos (sub_pos.mpr hi'.2)]
      have e1 : err f J₂ d = -err f d J₂ := by unfold err mass; ring
      rw [e1, abs_neg]
      exact (calm_ends hi' (hJ.2 d hd (by linarith [z.half]) (by linarith [z.half])) hJ.1).2
  have right (j : ℕ) : |(((k+j)*t : ℕ):ℝ) - k*t| = j*t := by
    push_cast; rw [show ((k:ℝ)+j)*t - k*t = j*t by ring, abs_of_nonneg (by positivity)]
  have left (j : ℕ) (hj : j ≤ N) : |(((k-j)*t : ℕ):ℝ) - k*t| = j*t := by
    push_cast [Nat.cast_sub (hj.trans hNk)]
    rw [show ((k:ℝ)-j)*t - k*t = -(j*t) by ring, abs_neg, abs_of_nonneg (by positivity)]
  have right' (j : ℕ) (hj : j ≤ N) : (k+j)*t ≤ n :=
    (Nat.mul_le_mul_right _ (by omega)).trans hkn
  have left' (j : ℕ) : (k-j)*t ≤ n := (Nat.mul_le_mul_right _ (by omega)).trans hkn
  have jN {i : ℕ} (hi : i ≤ blocks M) : first M*4^i ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)).trans z.fit
  have jf (i : ℕ) : first M ≤ first M*4^i := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨σ, hσ, fun j _ hj => peak _ j hj (left' j) (left j hj),
    fun j _ hj => peak _ j hj (right' j hj) (right j), hq.imp (fun hq i hi => ?_) fun hq i hi => ?_⟩
  · refine calmness l c hq h0 hcm.2 _ _ (jN hi) (jf i) (left' _) (left _ (jN hi))
      (.inr ⟨rfl, hcl, ?_⟩)
    have : (k - first M*4^i)*t ≤ k*t := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact_mod_cast this
  · refine calmness c r hq hcm.1 h1 _ _ (jN hi) (jf i) (right' _ (jN hi)) (right _)
      (.inl ⟨rfl, hcr, ?_⟩)
    have hj1 : 1 ≤ first M*4^i := by
      have a1 := z.first
      have a2 : (1:ℝ) ≤ first M := by linarith [z.log]
      have : 1 ≤ first M := by exact_mod_cast a2
      exact this.trans (jf i)
    have : k*t + t ≤ (k + first M*4^i)*t := by nlinarith
    exact_mod_cast this

end GrownTree
