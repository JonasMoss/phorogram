module

public import PhiFinite.FirmMove
public import PhiFinite.WedgeLine

/-! # Firm windows

Section 9.6(d) of `oracle/notes/phi-law-finite.md`.

* `even_point`: the highest even point of a window.
* `firm_line`, `best_line`: the least line at the height of this point is far below the cost of all
  chains without a knot in the window, and its kink is above every u at which the window is firm.
* `firm_core`: the chain of this line.
* `firm_chain`: the claim `FirmChain`.
* `firm_apart`: two firm windows are not close to each other. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y h u : ℝ} {S : Set ℕ} {a i j p N M : ℕ} {g : ℕ → ℝ}

/-! ### The highest even point and the lines -/

theorem psum_from (a : ℕ) (g : ℕ → ℝ) (t : ℕ) :
    psum (stepsFrom a g) t = psum g (a+t) - psum g a := by
  induction t with
  | zero => simp [psum_zero]
  | succ t ih => rw [psum_succ, ih, ← add_assoc, psum_succ, stepsFrom]; ring

theorem even_point (a N : ℕ) (g : ℕ → ℝ) :
    ∃ t ≤ N-1, Even t ∧ highEven a N g = psum g (a+t) - psum g a := by
  obtain ⟨t, ht, hmax⟩ := ((Finset.range (N-1+1)).filter fun j => j % 2 = 0).exists_max_image
    (psum (stepsFrom a g)) ⟨0, by simp⟩
  rw [Finset.mem_filter, Finset.mem_range] at ht
  refine ⟨t, by omega, Nat.even_iff.2 ht.2, ?_⟩
  rw [← psum_from]
  refine le_antisymm (topPar_le_iff.2 ⟨?_, fun j hj h2 => hmax j ?_⟩) (le_topPar (by omega) ht.2)
  · have := hmax 0 (by simp)
    rwa [psum_zero] at this
  · rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h2⟩

theorem line_shift (δ e : ℝ) (S : Set ℕ) (a M : ℕ) (g : ℕ → ℝ) (i j : ℕ) (x y : ℝ) :
    lineCost δ e S a M g i j y = lineCost δ e S a M g i j x - 2*√δ*kink δ g i a j*(y-x) := by
  simp only [lineCost]; ring

/-- A line that is good for one u at which the window is firm. -/
theorem firm_line (hδ : 0 < δ) (hh : 0 ≤ h) (hu : 0 ≤ u) (hX : highEven a N g ≤ 1/δ)
    (hf : Firm δ e ρ Y h S a N M u g) : ∃ i j, Menu δ ρ Y a N M g i j ∧ u < kink δ g i a j ∧
      lineCost δ e S a M g i j (highEven a N g) ≤
        cost δ e (S ∪ Ioo a (a+N)) M g - 2*√δ*(u*h) ∧
      ∀ i' j', Menu δ ρ Y a N M g i' j' → kink δ g i' a j' ≤ u →
        lineCost δ e S a M g i j (highEven a N g) <
          lineCost δ e S a M g i' j' (highEven a N g) := by
  have hr := Real.sqrt_pos.2 hδ
  obtain ⟨x, hx, hxX⟩ := exists_lt_of_csInf_lt ⟨1/δ, Or.inl rfl⟩ (lt_sub_iff_add_lt.2 hf)
  rcases hx with rfl | ⟨-, i, j, h1, h2, h3, h4⟩
  · linarith
  · have hd : h < highEven a N g - x := by linarith
    refine ⟨i, j, h1, h2, ?_, fun i' j' h5 h6 => ?_⟩
    · rw [line_shift δ e S a M g i j x]
      have : u*h ≤ kink δ g i a j*(highEven a N g - x) :=
        mul_le_mul h2.le hd.le hh (hu.trans h2.le)
      nlinarith
    · rw [line_shift δ e S a M g i j x, line_shift δ e S a M g i' j' x]
      have h7 := h4 i' j' h5 h6
      have : kink δ g i' a j'*(highEven a N g - x) < kink δ g i a j*(highEven a N g - x) :=
        mul_lt_mul_of_pos_right (h6.trans_lt h2) (hh.trans_lt hd)
      nlinarith

/-- The least line serves for all u at once. -/
theorem best_line (hδ : 0 < δ) (hh : 0 ≤ h) (hX : highEven a N g ≤ 1/δ) (hu : 0 ≤ u)
    (hf : Firm δ e ρ Y h S a N M u g) : ∃ i j, Menu δ ρ Y a N M g i j ∧
      ∀ v, 0 ≤ v → Firm δ e ρ Y h S a N M v g → v < kink δ g i a j ∧
        lineCost δ e S a M g i j (highEven a N g) ≤
          cost δ e (S ∪ Ioo a (a+N)) M g - 2*√δ*(v*h) := by
  classical
  obtain ⟨i₀, j₀, h0, -⟩ := firm_line hδ hh hu hX hf
  have hin : ∀ i j, Menu δ ρ Y a N M g i j →
      (i, j) ∈ (Finset.range (M+1) ×ˢ Finset.range (M+1)).filter
        fun y => Menu δ ρ Y a N M g y.1 y.2 := fun i j hm => by
    have h1 := hm.1
    have h2 := hm.2.1
    have h3 := hm.2.2.1
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨by simp only; omega, by simp only; omega⟩, hm⟩
  obtain ⟨⟨i, j⟩, hm, hmin⟩ := ((Finset.range (M+1) ×ˢ Finset.range (M+1)).filter
    fun y => Menu δ ρ Y a N M g y.1 y.2).exists_min_image
    (fun y => lineCost δ e S a M g y.1 y.2 (highEven a N g)) ⟨_, hin _ _ h0⟩
  have hm' := (Finset.mem_filter.1 hm).2
  refine ⟨i, j, hm', fun v hv hfv => ?_⟩
  obtain ⟨i₁, j₁, k1, k2, k3, k4⟩ := firm_line hδ hh hv hX hfv
  have k5 := hmin _ (hin _ _ k1)
  refine ⟨?_, k5.trans k3⟩
  by_contra hc
  exact absurd (k4 i j hm' (not_lt.1 hc)) (not_lt.2 k5)

theorem Menu.outer (hm : Menu δ ρ Y a N M g i j) : Outer δ ρ Y a N M g i j :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hm
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem chainCost_nonneg (hδ : 0 < δ) (he : 0 < e) (g : ℕ → ℝ) (Q : Finset ℕ) :
    0 ≤ chainCost δ e g Q := by
  classical
  unfold chainCost
  exact Finset.sum_nonneg fun y hy =>
    finCost_nonneg (b := 0) hδ he le_rfl g (Finset.mem_filter.1 hy).2.2.2.1

/-- One bin from 0 to M. -/
theorem cost_le_one {S : Set ℕ} (hM : 0 < M) (h1 : M ∉ S) :
    cost δ e S M g ≤ finCost δ e 0 g 0 M := by
  have h := opt_le (finCost δ e (wall δ e S M g) g) hM
  rw [opt_zero, zero_add, finCost_site, wall_zero δ e M g h1, add_zero] at h
  exact h

/-! ### The chain of a firm window -/

/-- The chain of the least line. Its cost is below that of all chains without a knot in the
window. -/
theorem firm_core : ∀ e ρ s U Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < s → 1 ≤ Y →
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h σ' : ℝ) (N : ℕ), h₀ ≤ h → 0 < σ' → 0 < N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M a : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → Even a → a + N ≤ M →
      (∀ k ∈ S, Odd k) → Quiet δ Y a g → (∃ u ∈ Ioo s U, Firm δ e ρ Y h S a N M u g) →
        δ * N ≤ ρ/4 ∧ ∃ (Q : Finset ℕ) (i p j : ℕ), Part Q M ∧ (∀ k ∈ Q, k ∉ S) ∧ Next Q i p ∧
          Next Q p j ∧ a < p ∧ p < a + N ∧ a + N ≤ j ∧ ρ/2 ≤ δ * ((a:ℝ) - i) ∧
          ρ/2 ≤ δ * ((j:ℝ) - a) ∧ ρ/4 ≤ δ * ((j:ℝ) - p) ∧
          chainCost δ e g Q < cost δ e (S ∪ Ioo a (a+N)) M g ∧
          ∀ v ∈ Ioo s U, Firm δ e ρ Y h S a N M v g → v ≤ kink δ g i p j + σ' := by
  intro e ρ s U Y he he1 hρ hs hY
  have hw := Real.sqrt_pos.2 he
  have hY0 : 0 < Y := by linarith
  refine ⟨max 1 ((4*Y*√e+1)/s), le_max_left _ _, fun h σ' N hh hσ' hN => ?_⟩
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hh2 : 4*Y*√e+1 ≤ s*h := by
    have := (le_max_right _ _).trans hh
    rw [div_le_iff₀ hs] at this
    linarith
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨δ₁, a1, H1⟩ := line_cost e ρ Y 1 N he he1 hρ hY one_pos hN
  obtain ⟨δ₂, a2, H2⟩ := kink_move ρ Y σ' N hρ hY hσ' hN
  obtain ⟨δ₃, a3, a31, H3⟩ := tiny (min (1/N) (ρ/(4*N))) (lt_min (by positivity) (by positivity))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min a1 (lt_min a2 a3), ?_⟩
  intro δ M a S g hδ hδ' hM ha haM hS hq ⟨u, hu, hf⟩
  have hδ1 := hδ'.trans (min_le_left _ _)
  have hδ2 := (hδ'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ3 := (hδ'.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ4 := hδ3.trans a31
  have ht := H3 δ hδ hδ3
  have hθ := calm_one hδ hδ4
  have hr := Real.sqrt_pos.2 hδ
  have hrδ : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
  have hr1 : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ4
  have hδr : δ ≤ √δ := by nlinarith
  have hθ2 : calm δ ≤ calm δ^2 := by nlinarith
  have hsm : δ * calm δ ≤ √δ * calm δ^2 := by gcongr
  have hδc : δ ≤ δ * calm δ := le_mul_of_one_le_right hδ.le hθ
  have t1 := ht.trans (min_le_left _ _)
  have t2 := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ hN'] at t1
  rw [le_div_iff₀ (by positivity)] at t2
  have b1 : δ * calm δ * N ≤ 1 := (mul_le_mul_of_nonneg_right hsm hN'.le).trans t1
  have b2 : δ * N ≤ ρ/4 := by
    have : δ * N ≤ √δ * calm δ^2 * N := mul_le_mul_of_nonneg_right (hδc.trans hsm) hN'.le
    linarith
  have b3 : δ * N ≤ 1 := (mul_le_mul_of_nonneg_right hδc hN'.le).trans b1
  refine ⟨b2, ?_⟩
  obtain ⟨t, htN, hte, hX⟩ := even_point a N g
  have hX1 : highEven a N g ≤ 1/δ := by
    have ht' : (t:ℝ) ≤ N := by exact_mod_cast (by omega : t ≤ N)
    have h1 : δ * ((a:ℝ) - a) ≤ 2*Y+1 := by rw [sub_self, mul_zero]; linarith
    have h2 : δ * (((a+t : ℕ):ℝ) - a) ≤ 2*Y+1 := by
      have : δ * t ≤ δ * N := by gcongr
      push_cast
      rw [add_sub_cancel_left]
      linarith
    have h3 := quiet_psum hq hδ (Nat.le_add_right a t) h1 h2
    push_cast at h3
    rw [add_sub_cancel_left] at h3
    rw [hX, le_div_iff₀ hδ]
    calc _ ≤ calm δ * t * δ := by gcongr; exact (le_abs_self _).trans h3
      _ ≤ calm δ * N * δ := by gcongr
      _ = δ * calm δ * N := by ring
      _ ≤ 1 := b1
  obtain ⟨i, j, hm, hbest⟩ := best_line hδ (by linarith) hX1 (hs.le.trans hu.1.le) hf
  have hO := hm.outer
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -⟩ := hO
  -- the height is positive
  have hl0 : 0 ≤ lev δ e ρ Y S a N M u g := by
    refine Real.sInf_nonneg ?_
    rintro x (rfl | hx)
    · positivity
    · exact hx.1
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h1
    · rw [add_zero, sub_self] at hX
      have : lev δ e ρ Y S a N M u g + h < highEven a N g := hf
      linarith
    · exact h1
  have hap : a < a+t := by omega
  have hpN : a+t < a+N := by omega
  obtain ⟨hpj, k1, k2⟩ := H2 δ M a g i (a+t) j hδ hδ2 hq hm.outer hap.le hpN
  have k3 := (abs_le.1 (H1 δ M a S g i (a+t) j hδ hδ1 hq hm.outer hap.le hpN)).2
  rw [wall_zero δ e M g (fun hk => Nat.not_even_iff_odd.2 (hS _ hk) (ha.add hte)), ← hX] at k3
  have k4 := (hbest u (hs.le.trans hu.1.le) hf).2
  have tax : √e * (δ*√δ) * ((j:ℝ) - i) * flagF g (a+t) ≤ √δ*(4*Y*√e) := by
    have h1 : δ*((j:ℝ) - i) ≤ 4*Y := by linarith
    have h2 : (0:ℝ) < (j:ℝ) - i := len_pos (by omega)
    calc _ ≤ √e * (δ*√δ) * ((j:ℝ) - i) * 1 := by gcongr; exact flagF_le_one _ _
      _ = √e*√δ*(δ*((j:ℝ) - i)) := by ring
      _ ≤ √e*√δ*(4*Y) := by gcongr
      _ = _ := by ring
  have low : viaCost δ e S M g i (a+t) j < cost δ e (S ∪ Ioo a (a+N)) M g := by
    have h1 : s*h ≤ u*h := mul_le_mul_of_nonneg_right hu.1.le (by linarith)
    have h2 : √δ*(4*Y*√e+1) ≤ √δ*(u*h) := mul_le_mul_of_nonneg_left (hh2.trans h1) hr.le
    have h3 : 0 < √δ*(u*h) := by
      have : 0 < u*h := mul_pos (hs.trans hu.1) (by linarith)
      positivity
    linarith
  obtain ⟨Q, q1, q2, q3, q4⟩ := via_chain hδ he hS g (show i < a+t by omega) hpj o3
  have hw0 := wall_nonneg (S := S) (M := M) hδ he g
  have q5 : 0 ≤ ∑ k ∈ Q, wall δ e S M g k := Finset.sum_nonneg fun k _ => hw0 k
  have hSM : ∀ k ∈ S ∪ Ioo a (a+N), k ≠ M := by
    rintro k (hk | ⟨h1, h2⟩)
    · rintro rfl; exact Nat.not_even_iff_odd.2 (hS k hk) hM
    · omega
  have q6 := cost_le_one (δ := δ) (e := e) (g := g) (show 0 < M by omega)
    fun h0 => hSM M h0 rfl
  refine ⟨Q, i, a+t, j, q1, fun k hk hkS => ?_, q2, q3, hap, hpN, o2, o4, o6, k1, by linarith,
    fun v hv hfv => ?_⟩
  · have h1 : wall δ e S M g k = 1 + finCost δ e 0 g 0 M := by unfold wall; exact ite_eq_left hkS
    have h2 := Finset.single_le_sum (f := wall δ e S M g) (fun k _ => hw0 k) hk
    have h3 := chainCost_nonneg hδ he g Q
    linarith
  · have h1 := (hbest v (hs.le.trans hv.1.le) hfv).1
    have h2 := (abs_le.1 k2).1
    linarith

/-- **9.6(d), one window.** -/
theorem firm_chain : ∀ e ρ s U Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < s → 1 ≤ Y →
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h γ σ' : ℝ) (N : ℕ), h₀ ≤ h → 0 < γ → 0 < σ' → 0 < N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M a : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M →
      Even a → a + N ≤ M → (∀ k ∈ S, Odd k) → Quiet δ Y a g →
        FirmChain δ e ρ s U Y h γ σ' S a N M g := by
  intro e ρ s U Y he he1 hρ hs hY
  obtain ⟨h₀, hh, H⟩ := firm_core e ρ s U Y he he1 hρ hs hY
  refine ⟨h₀, hh, fun h γ σ' N h1 hγ hσ' hN => ?_⟩
  obtain ⟨δ₁, a1, H1⟩ := H h σ' N h1 hσ' hN
  obtain ⟨δ₂, a2, H2⟩ := end_cost e Y γ N he he1 hY hγ hN
  refine ⟨min δ₁ δ₂, lt_min a1 a2, fun δ M a S g hδ hδ' hM ha haM hS hq hf => ?_⟩
  obtain ⟨-, Q, i, p, j, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ :=
    H1 δ M a S g hδ (hδ'.trans (min_le_left _ _)) hM ha haM hS hq hf
  have hP := chain_part δ e S (show 0 < M by omega) g
  have hPS : ∀ k ∈ chain δ e S M g, k ∉ S := wall_avoid hδ he hS hM g
  have knot : ∃ p ∈ chain δ e S M g, a < p ∧ p < a + N := by
    by_contra hc
    push Not at hc
    have h2 := cost_le_chain (δ := δ) (e := e) (S := S ∪ Ioo a (a+N)) g hP fun k hk => by
      rintro (h3 | ⟨h3, h4⟩)
      · exact hPS k hk h3
      · exact absurd h4 (not_lt.2 (hc k hk h3))
    rw [chain_cost hδ he hS hM g] at h2
    linarith [cost_le_chain (δ := δ) (e := e) g q1 q2]
  refine ⟨knot, fun hY' => ?_⟩
  obtain ⟨p', hp, p1, p2⟩ := knot
  obtain ⟨i', -, n1⟩ := exists_left hp hP.1 (by omega)
  obtain ⟨j', -, n2⟩ := exists_right hp hP.2.1 (by omega)
  have h2 := (H2 δ M a S g i' p' j' hδ (hδ'.trans (min_le_right _ _)) hM ha hS hq n1 n2 p1 p2
    (hY' i' p' j' n1 n2 p1 p2)).2.2
  refine ⟨Q, q1, q2, by linarith, i, p, j, q3, q4, q5, q6, ?_, q10, q12⟩
  have h3 : δ * ((a:ℝ) - i) ≤ δ * ((p:ℝ) - i) := by
    have : (a:ℝ) ≤ p := by exact_mod_cast q5.le
    gcongr
  linarith

/-- **Firm windows are separated.** The nearly optimal chain of each of two close windows would
have no knot in the other one. -/
theorem firm_apart : ∀ e ρ s U Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y →
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h : ℝ) (N : ℕ), h₀ ≤ h → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M c c' : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (u v : ℝ), 0 < δ → δ ≤ δ₀ → Even M → c < c' →
      (c'+1)*N ≤ M → (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g → Quiet δ Y (c'*N) g → u ∈ Ioo s U →
      v ∈ Ioo s U → Firm δ e ρ Y h S (c*N) N M u g → Firm δ e ρ Y h S (c'*N) N M v g →
        ρ/4 ≤ δ * ((c':ℝ)*N - c*N) := by
  intro e ρ s U Y he he1 hρ _ hs _ hY
  obtain ⟨h₀, hh, H⟩ := firm_core e ρ s U Y he he1 hρ hs hY
  refine ⟨h₀, hh, fun h N h1 hN hN2 => ?_⟩
  obtain ⟨δ₁, a1, H1⟩ := H h 1 N h1 one_pos hN
  refine ⟨δ₁, a1, fun δ M c c' S g u v hδ hδ1 hM hcc hcM hS hq hq' hu hv hf hf' => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = c*N := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = c'*N := ⟨_, rfl⟩
  have haa : a + N ≤ a' := by rw [ha, ha', ← Nat.succ_mul]; exact Nat.mul_le_mul_right N hcc
  have haM : a' + N ≤ M := by rw [ha', ← Nat.succ_mul]; exact hcM
  have r1 : (c:ℝ)*N = a := by rw [ha]; push_cast; ring
  have r2 : (c':ℝ)*N = a' := by rw [ha']; push_cast; ring
  rw [← ha] at hq hf
  rw [← ha'] at hq' hf'
  rw [r1, r2]
  obtain ⟨b1, Q, i, p, j, q1, q2, q3, q4, q5, q6, q7, q8, q9, -, q11, -⟩ :=
    H1 δ M a S g hδ hδ1 hM (ha ▸ hN2.mul_left c) (by omega) hS hq ⟨u, hu, hf⟩
  obtain ⟨-, Q', i', p', j', q1', q2', q3', q4', q5', q6', q7', q8', q9', -, q11', -⟩ :=
    H1 δ M a' S g hδ hδ1 hM (ha' ▸ hN2.mul_left c') haM hS hq' ⟨v, hv, hf'⟩
  by_contra hc
  push Not at hc
  have x1 : a' + N ≤ j := by
    have h2 : δ * (((a'+N : ℕ):ℝ) - a) < δ * ((j:ℝ) - a) := by
      push_cast
      calc _ = δ*((a':ℝ) - a) + δ*N := by ring
        _ < ρ/4 + ρ/4 := by linarith
        _ ≤ _ := by linarith
    have h3 := lt_of_mul_lt_mul_left h2 hδ.le
    have : ((a'+N : ℕ):ℝ) < j := by linarith
    exact_mod_cast this.le
  have x2 : i' ≤ a := by
    have h2 : δ * ((a':ℝ) - a) < δ * ((a':ℝ) - i') := by linarith
    have h3 := lt_of_mul_lt_mul_left h2 hδ.le
    have : (i':ℝ) < a := by linarith
    exact_mod_cast this.le
  have y1 := cost_le_chain (δ := δ) (e := e) (S := S ∪ Ioo a' (a'+N)) g q1 fun k hk => by
    rintro (h3 | ⟨h3, h4⟩)
    · exact q2 k hk h3
    · have := q4.2.2.2 k hk; omega
  have y2 := cost_le_chain (δ := δ) (e := e) (S := S ∪ Ioo a (a+N)) g q1' fun k hk => by
    rintro (h3 | ⟨h3, h4⟩)
    · exact q2' k hk h3
    · have := q3'.2.2.2 k hk; omega
  linarith

end OracleCount.PhiFinite
