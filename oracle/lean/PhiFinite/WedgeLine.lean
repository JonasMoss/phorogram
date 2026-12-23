module

public import PhiFinite.FirmPath
public import PhiFinite.KinkExchange

/-! # The line of two outer knots

The base of 9.5 and 9.6 in `oracle/notes/phi-law-finite.md`. A chain with the neighbours i, t, j
costs as much as the line of i and j at the height of t over the place a, and the tax of t. The
error is at most K(δX² + δ|t-a|) with a K that depends on the lengths and the slopes only.

* `via_line`: the general form, for t in the window or outside.
* `line_cost`: the error is at most ε√δ for t in the window of a quiet path.
* `cost_le_via`, `via_le_cost`: `viaCost` against the least cost. -/

open Set
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {g : ℕ → ℝ} {i j t a M : ℕ}

/-- Two bins at a with lengths between r and R and slopes at most R. -/
def Arms (δ r R : ℝ) (g : ℕ → ℝ) (i a j : ℕ) : Prop :=
  i < a ∧ a < j ∧ r ≤ δ*((a:ℝ)-i) ∧ δ*((a:ℝ)-i) ≤ R ∧ r ≤ δ*((j:ℝ)-a) ∧ δ*((j:ℝ)-a) ≤ R ∧
    |MeshExcess.slope g i a| ≤ R*√δ ∧ |MeshExcess.slope g a j| ≤ R*√δ

/-! ### One bin whose end is moved -/

/-- The constant of one side. -/
def sideK (r R : ℝ) : ℝ := 2/r*(2 + R^3 + R^2*r) + R^2 + 2/r^2 + 1

theorem sideK_pos {r R : ℝ} (hr : 0 < r) (hR : 0 < R) : 0 < sideK r R := by
  unfold sideK; positivity

/-- The end of a bin of length L and slope σ moves by D and by the height Z. -/
theorem side_move {r R L D Z σ c τ f : ℝ} (hr : 0 < r) (h1 : r ≤ L) (h2 : L ≤ R)
    (hD : |D| ≤ r/2) (hσ : |σ| ≤ R) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    |((σ*L+Z)^2/(L+D) + (L+D)^3/12 + c/(L+D) + τ*(L+D)*f) -
      ((σ*L)^2/L + L^3/12 + c/L + τ*L*f + 2*σ*Z)| ≤ sideK r R * (Z^2 + |D|) := by
  have hL : 0 < L := hr.trans_le h1
  have hR : 0 < R := hL.trans_le h2
  have hD' := abs_le.1 hD
  have hLD : r/2 ≤ L+D := by linarith
  have hLD0 : 0 < L+D := by linarith
  have hD0 := abs_nonneg D
  have hσ2 : σ^2 ≤ R^2 := sq_le_sq' (abs_le.1 hσ).1 (abs_le.1 hσ).2
  have hDD : D^2 ≤ r/2*|D| := by rw [← sq_abs, sq]; gcongr
  have a1 : |(σ*L+Z)^2/(L+D) - (σ*L)^2/L - 2*σ*Z| ≤ 2/r*(2 + R^3 + R^2*r) * (Z^2 + |D|) := by
    have e1 : (σ*L+Z)^2/(L+D) - (σ*L)^2/L - 2*σ*Z = (Z^2 - σ^2*(L*D) - 2*(σ*D)*Z)/(L+D) := by
      field_simp; ring
    have e2 : |Z^2 - σ^2*(L*D) - 2*(σ*D)*Z| ≤ (2 + R^3 + R^2*r) * (Z^2 + |D|) := by
      have b1 : |σ^2*(L*D)| ≤ R^3*|D| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_pos hL]
        calc σ^2*(L*|D|) ≤ R^2*(R*|D|) := by gcongr
          _ = R^3*|D| := by ring
      have b2 : |2*(σ*D)*Z| ≤ Z^2 + σ^2*D^2 := by
        rw [abs_le]; constructor
        · nlinarith [sq_nonneg (σ*D+Z)]
        · nlinarith [sq_nonneg (σ*D-Z)]
      have b3 : σ^2*D^2 ≤ R^2*(r/2*|D|) := by gcongr
      have b4 : 0 ≤ R^3*Z^2 + R^2*r*Z^2 + 2*|D| + R^2*r*|D|/2 := by positivity
      have b5 := abs_le.1 b1
      have b6 := abs_le.1 b2
      have b7 := sq_nonneg Z
      rw [abs_le]; constructor <;> nlinarith
    rw [e1, abs_div, abs_of_pos hLD0, div_le_iff₀ hLD0]
    calc _ ≤ (2 + R^3 + R^2*r) * (Z^2 + |D|) := e2
      _ = 2/r*(2 + R^3 + R^2*r) * (Z^2 + |D|) * (r/2) := by field_simp
      _ ≤ _ := by gcongr
  have a2 : |(L+D)^3/12 - L^3/12| ≤ R^2 * |D| := by
    have e1 : (L+D)^3/12 - L^3/12 = ((L+D)^2 + (L+D)*L + L^2)/12 * D := by ring
    have h3 : L+D ≤ 2*R := by linarith
    rw [e1, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ hD0
    have : (L+D)^2 ≤ (2*R)^2 := by gcongr
    have : (L+D)*L ≤ 2*R*R := by gcongr
    have : L^2 ≤ R^2 := by gcongr
    nlinarith
  have a3 : |c/(L+D) - c/L| ≤ 2/r^2 * |D| := by
    have e1 : c/(L+D) - c/L = -(c*D/((L+D)*L)) := by field_simp; ring
    rw [e1, abs_neg, abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos (mul_pos hLD0 hL),
      div_le_iff₀ (mul_pos hLD0 hL)]
    calc c * |D| ≤ 1 * |D| := by gcongr
      _ = 2/r^2 * |D| * (r/2*r) := by field_simp
      _ ≤ _ := by gcongr
  have a4 : |τ*(L+D)*f - τ*L*f| ≤ 1*|D| := by
    have e1 : τ*(L+D)*f - τ*L*f = τ*f*D := by ring
    rw [e1, abs_mul, abs_of_nonneg (mul_nonneg hτ hf)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hD0
  have a5 : 0 ≤ (R^2 + 2/r^2 + 1) * Z^2 := by positivity
  have e0 : sideK r R * (Z^2 + |D|) = 2/r*(2 + R^3 + R^2*r) * (Z^2 + |D|) + R^2*|D| +
      2/r^2*|D| + 1*|D| + (R^2 + 2/r^2 + 1) * Z^2 := by unfold sideK; ring
  rw [e0]
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-! ### The line -/

theorem half_real (hδ : 0 < δ) (he : 0 < e) (g : ℕ → ℝ) (h : i < j) (f : ℝ) :
    halfCost δ e g i j f = (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) +
      (δ * ((j:ℝ) - i))^3 / 12 + e * δ / (δ * ((j:ℝ) - i)) + √(e * δ) * (δ * ((j:ℝ) - i)) * f := by
  have := len_pos h
  have h1 : e * δ / (δ * ((j:ℝ) - i)) = e / ((j:ℝ) - i) := by field_simp
  rw [halfCost, base_real hδ g h, Real.sqrt_mul he.le, h1]
  ring

/-- The increment of a bin from its slope. -/
theorem slope_rise (hδ : 0 < δ) (g : ℕ → ℝ) (h : i < j) : √δ * (psum g j - psum g i) =
    MeshExcess.slope g i j / √δ * (δ * ((j:ℝ) - i)) := by
  have h1 := len_pos h
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have h2 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  rw [MeshExcess.slope]
  field_simp
  rw [sq, h2]; ring

/-- **The line.** -/
theorem via_line {r R : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (S : Set ℕ) (M : ℕ) (h : Arms δ r R g i a j) (hit : i < t) (htj : t < j)
    (hta : δ*|(t:ℝ)-a| ≤ r/2) :
    |viaCost δ e S M g i t j - (lineCost δ e S a M g i j (psum g t - psum g a) +
      √e * (δ*√δ) * ((j:ℝ) - i) * flagF g t + wall δ e S M g t)| ≤
      2 * sideK r R * (δ * (psum g t - psum g a)^2 + δ*|(t:ℝ)-a|) := by
  obtain ⟨hia, haj, h1, h2, h3, h4, h5, h6⟩ := h
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have h7 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hD : |δ*((t:ℝ)-a)| = δ*|(t:ℝ)-a| := by rw [abs_mul, abs_of_pos hδ]
  have hZ : (√δ*(psum g t - psum g a))^2 = δ * (psum g t - psum g a)^2 := by
    rw [mul_pow, sq, h7]
  have hσ {x : ℝ} (hx : |x| ≤ R*√δ) : |x/√δ| ≤ R := by
    rw [abs_div, abs_of_pos hs]; exact (div_le_iff₀ hs).2 hx
  have hc : e*δ ≤ 1 := by nlinarith
  have hτ : √(e*δ) ≤ 1 := Real.sqrt_le_one.2 hc
  have b1 := side_move (Z := √δ*(psum g t - psum g a)) (D := δ*((t:ℝ)-a)) hr h1 h2
    (hD.trans_le hta) (hσ h5) (by positivity) hc (Real.sqrt_nonneg _) hτ (flagF_nonneg g i)
    (flagF_le_one g i)
  have b2 := side_move (Z := -(√δ*(psum g t - psum g a))) (D := -(δ*((t:ℝ)-a))) hr h3 h4
    (by rw [abs_neg]; exact hD.trans_le hta) (hσ h6) (by positivity) hc (Real.sqrt_nonneg _) hτ
    (flagF_nonneg g j) (flagF_le_one g j)
  rw [abs_neg, neg_sq] at b2
  rw [hD, hZ, ← slope_rise hδ g hia] at b1
  rw [hD, hZ, ← slope_rise hδ g haj] at b2
  have e1 : √δ*(psum g a - psum g i) + √δ*(psum g t - psum g a) = √δ*(psum g t - psum g i) := by
    ring
  have e2 : √δ*(psum g j - psum g a) + -(√δ*(psum g t - psum g a)) =
      √δ*(psum g j - psum g t) := by ring
  have e3 : δ*((a:ℝ)-i) + δ*((t:ℝ)-a) = δ*((t:ℝ)-i) := by ring
  have e4 : δ*((j:ℝ)-a) + -(δ*((t:ℝ)-a)) = δ*((j:ℝ)-t) := by ring
  rw [e1, e3] at b1
  rw [e2, e4] at b2
  have e5 : 2 * √δ * kink δ g i a j * (psum g t - psum g a) =
      2 * (MeshExcess.slope g a j/√δ) * (√δ*(psum g t - psum g a)) -
      2 * (MeshExcess.slope g i a/√δ) * (√δ*(psum g t - psum g a)) := by rw [kink]; ring
  have e6 : √e * (δ*√δ) = √(e*δ) * δ := by rw [Real.sqrt_mul he.le]; ring
  rw [viaCost, lineCost]
  dsimp only
  rw [fin_real hδ he _ g hit, fin_real hδ he _ g htj, half_real hδ he g hia,
    half_real hδ he g haj, e5, e6]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-! ### Against the least cost -/

/-- A chain with the neighbours i, p, j for a set that agrees with S outside of them. -/
theorem cost_le_via {S S' : Set ℕ} {p : ℕ} (hip : i < p) (hpj : p < j) (hjM : j ≤ M) (hp : p ∉ S')
    (hS : ∀ k, k ≤ i ∨ j ≤ k → (k ∈ S' ↔ k ∈ S)) :
    cost δ e S' M g ≤ viaCost δ e S M g i p j - wall δ e S M g p := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjM
  have hw (k : ℕ) (hk : k ≤ i ∨ j ≤ k) : wall δ e S' (j+m) g k = wall δ e S (j+m) g k := by
    simp only [wall, hS k hk]
  have hp0 : wall δ e S' (j+m) g p = 0 := ite_eq_right hp
  have hc (k l : ℕ) (h : l ≤ i ∨ j ≤ l) : finCost δ e (wall δ e S' (j+m) g) g k l =
      finCost δ e (wall δ e S (j+m) g) g k l := by rw [finCost, finCost, hw l h]
  have h1 := opt_add (finCost δ e (wall δ e S' (j+m) g) g) j m
  have h2 := opt_le (finCost δ e (wall δ e S' (j+m) g) g) hpj
  have h3 := opt_le (finCost δ e (wall δ e S' (j+m) g) g) hip
  have h4 : opt (finCost δ e (wall δ e S' (j+m) g) g) i =
      opt (finCost δ e (wall δ e S (j+m) g) g) i :=
    OracleCount.PhiFinite.opt_congr fun k l _ hl => hc k l (.inl hl)
  have h5 : opt (fun k l => finCost δ e (wall δ e S' (j+m) g) g (j+k) (j+l)) m =
      opt (fun k l => finCost δ e (wall δ e S (j+m) g) g (j+k) (j+l)) m :=
    OracleCount.PhiFinite.opt_congr fun k l _ _ => hc _ _ (.inr (Nat.le_add_right j l))
  have h6 : finCost δ e (wall δ e S' (j+m) g) g i p =
      finCost δ e (wall δ e S (j+m) g) g i p - wall δ e S (j+m) g p := by
    rw [finCost, finCost, hp0]; ring
  rw [hc p j (.inr le_rfl)] at h2
  rw [cost, viaCost, Nat.add_sub_cancel_left]
  linarith

/-- The rest of a chain is a chain. -/
theorem rest_le {c : ℕ → ℕ → ℝ} {m : ℕ} (hj : j ∈ pts c m) :
    opt (fun k l => c (j+k) (j+l)) (m-j) ≤ opt c m - opt c j := by
  induction m using chain_ind c with
  | h0 =>
    rw [pts_zero, Finset.mem_singleton] at hj
    subst hj; simp [opt_zero]
  | hs m hm ih =>
    by_cases hjm : j = m
    · subst hjm; simp [opt_zero]
    · rw [pts_pos c hm, Finset.mem_insert] at hj
      have hj' := hj.resolve_left hjm
      have h1 := ih hj'
      have h2 := pts_le hj'
      have h3 := prev_lt c hm
      have h4 := opt_prev c hm
      have h5 := opt_le (fun k l => c (j+k) (j+l)) (show prev c m - j < m - j by omega)
      rw [show j + (prev c m - j) = prev c m by omega, show j + (m - j) = m by omega] at h5
      linarith

/-- The optimal chain has the cost of its neighbours i, p, j. -/
theorem via_le_cost {S : Set ℕ} {p : ℕ} (h1 : Next (chain δ e S M g) i p)
    (h2 : Next (chain δ e S M g) p j) : viaCost δ e S M g i p j ≤ cost δ e S M g := by
  have h3 := next_opt h1
  have h4 := next_opt h2
  have h5 := rest_le h2.2.1
  rw [viaCost, cost]
  dsimp only
  linarith

/-! ### In the window -/

/-- The rise from a to a point of the window, with N cells. -/
theorem quiet_rise {Y : ℝ} {N : ℕ} (hδ : 0 < δ) (hY : 0 ≤ Y) (hN : δ*N ≤ 1) (hg : Quiet δ Y a g)
    (h1 : a ≤ t) (h2 : t ≤ a + N) : |psum g t - psum g a| ≤ N * δ^(-(1/16) : ℝ) := by
  rw [psum_sub g h1]
  have h3 : (0:ℝ) ≤ δ^(-(1/16) : ℝ) := Real.rpow_nonneg hδ.le _
  calc _ ≤ ∑ l ∈ Finset.Ico a t, |g l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.Ico a t, δ^(-(1/16) : ℝ) := by
        refine Finset.sum_le_sum fun l hl => hg l ?_
        rw [Finset.mem_Ico] at hl
        have h4 : (a:ℝ) ≤ l := Nat.cast_le.2 hl.1
        have h5 : (l:ℝ) ≤ a + N := by exact_mod_cast hl.2.le.trans h2
        rw [abs_of_nonneg (by linarith)]
        have : δ*((l:ℝ)-a) ≤ δ*N := by gcongr; linarith
        linarith
    _ = (t - a : ℕ) * δ^(-(1/16) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        omega

/-- The error of the line in the window is small. -/
theorem window_err (K Y ε : ℝ) (N : ℕ) (hK : 0 < K) (hY : 0 < Y) (hε : 0 < ε) (hN : 0 < N) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (a t : ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Quiet δ Y a g →
      a ≤ t → t ≤ a + N →
        K * (δ * (psum g t - psum g a)^2 + δ*|(t:ℝ)-a|) ≤ ε * √δ ∧ δ*|(t:ℝ)-a| ≤ ε := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  set A : ℝ := K*(N^2 + N) with hA
  have hA0 : 0 < A := by positivity
  set x : ℝ := min (ε/A) (min 1 (min (1/N) (ε/N))) with hx
  have hx0 : 0 < x := by positivity
  refine ⟨min 1 (x^4), by positivity, fun δ a t g hδ hδ0 hg h1 h2 => ?_⟩
  have hδ1 : δ ≤ 1 := hδ0.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδx : δ ≤ x^4 := hδ0.trans (min_le_right _ _)
  have hδx1 : δ ≤ x := hδx.trans (pow_le_of_le_one hx0.le hx1 (by norm_num))
  have hq : δ^(1/4 : ℝ) ≤ x := by
    calc _ ≤ (x^4)^(1/4 : ℝ) := Real.rpow_le_rpow hδ.le hδx (by norm_num)
      _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h3 : |(t:ℝ)-a| ≤ N := by
    have h4 : (a:ℝ) ≤ t := Nat.cast_le.2 h1
    have h5 : (t:ℝ) ≤ a + N := by exact_mod_cast h2
    rw [abs_of_nonneg (by linarith)]; linarith
  have hxN : x ≤ 1/N := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxε : x ≤ ε/N := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hxA : x ≤ ε/A := min_le_left _ _
  have hNδ : δ*N ≤ 1 := by
    calc δ*N ≤ 1/N*N := by gcongr; exact hδx1.trans hxN
      _ = 1 := by field_simp
  refine ⟨?_, ?_⟩
  · have h6 := quiet_rise hδ hY.le hNδ hg h1 h2
    have e1 : √δ = δ^(1/2 : ℝ) := Real.sqrt_eq_rpow δ
    have h7 : (psum g t - psum g a)^2 ≤ N^2 * δ^(-(1/8) : ℝ) := by
      rw [← sq_abs]
      calc _ ≤ (N * δ^(-(1/16) : ℝ))^2 := by gcongr
        _ = _ := by rw [mul_pow, ← Real.rpow_natCast (δ^_), ← Real.rpow_mul hδ.le]; norm_num
    have h8 : δ * δ^(-(1/8) : ℝ) ≤ δ^(1/4 : ℝ) * √δ := by
      have : δ * δ^(-(1/8) : ℝ) = δ^(7/8 : ℝ) := by
        nth_rw 1 [← Real.rpow_one δ]; rw [← Real.rpow_add hδ]; norm_num
      rw [this, e1, ← Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
    have h9 : δ ≤ δ^(1/4 : ℝ) * √δ := by
      rw [e1, ← Real.rpow_add hδ]
      nth_rw 1 [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
    calc K * (δ * (psum g t - psum g a)^2 + δ*|(t:ℝ)-a|)
        ≤ K * (δ * (N^2 * δ^(-(1/8) : ℝ)) + δ*N) := by gcongr
      _ = K * (N^2 * (δ * δ^(-(1/8) : ℝ)) + N*δ) := by ring
      _ ≤ K * (N^2 * (δ^(1/4 : ℝ) * √δ) + N*(δ^(1/4 : ℝ) * √δ)) := by gcongr
      _ = A * δ^(1/4 : ℝ) * √δ := by rw [hA]; ring
      _ ≤ A * (ε/A) * √δ := by gcongr; exact hq.trans hxA
      _ = ε * √δ := by field_simp
  · calc δ*|(t:ℝ)-a| ≤ ε/N*N := by gcongr; exact hδx1.trans hxε
      _ = ε := by field_simp

/-- **The line in the window.** -/
theorem line_cost : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 1 ≤ Y → 0 < ε → 0 < N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M a : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ → δ ≤ δ₀ →
      Quiet δ Y a g → Outer δ ρ Y a N M g i j → a ≤ p → p < a + N →
        |viaCost δ e S M g i p j - (lineCost δ e S a M g i j (psum g p - psum g a) +
          √e * (δ*√δ) * ((j:ℝ) - i) * flagF g p + wall δ e S M g p)| ≤ ε * √δ := by
  intro e ρ Y ε N he he1 hρ hY hε hN
  have hY0 : 0 < Y := by linarith
  have hK := sideK_pos (r := ρ/2) (R := 2*Y) (by positivity) (by positivity)
  obtain ⟨δ₁, h1, H1⟩ := window_err (2 * sideK (ρ/2) (2*Y)) Y ε N (by positivity) hY0 hε hN
  obtain ⟨δ₂, h2, H2⟩ := window_err (2 * sideK (ρ/2) (2*Y)) Y (ρ/2/2) N (by positivity) hY0
    (by positivity) hN
  refine ⟨min 1 (min δ₁ δ₂), by positivity, fun δ M a S g i p j hδ hδ0 hg hO hap hpN => ?_⟩
  have hδ1 : δ ≤ 1 := hδ0.trans (min_le_left _ _)
  have a1 := H1 δ a p g hδ (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))) hg hap hpN.le
  have a2 := H2 δ a p g hδ (hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))) hg hap hpN.le
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hO
  exact (via_line (by positivity) hδ hδ1 he he1 S M
    ⟨o1, by omega, o4, o5, o6, o7, o8, o9⟩ (by omega) (by omega) a2.2).trans a1.1

end OracleCount.PhiFinite
