module

public import PhiFinite.WedgeMove
public import PhiFinite.FirmMain

/-! # The level and the kink of a mild knot

9.6(b) of `oracle/notes/phi-law-finite.md`, the claim `LevelKnot`.

* `lev_le`: a height at which a line with a large kink is the least one is above the level.
* `lev_near`: there are such heights just above the level. The least one is not needed.
* `high_small`: a quiet path does not reach 1/δ.
* `level_knot`: the claim. The knot p of the chain is itself an allowed place for the other lines,
  so they are compared at the height of p, or at the highest even point if this is higher. -/

open Set
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y u x : ℝ} {S S' : Set ℕ} {g : ℕ → ℝ} {i j a N M : ℕ}

/-! ### The level -/

/-- At the height x the line of i, j is the least one, and its kink is above u. -/
def AtLevel (δ e ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) (u : ℝ) (g : ℕ → ℝ) (x : ℝ) (i j : ℕ) : Prop :=
  Menu δ ρ Y a N M g i j ∧ u < kink δ g i a j ∧
    lineCost δ e S a M g i j x ≤ cost δ e (S ∪ Ioo a (a+N)) M g ∧
    ∀ i' j', Menu δ ρ Y a N M g i' j' → kink δ g i' a j' ≤ u →
      lineCost δ e S a M g i j x ≤ lineCost δ e S a M g i' j' x

theorem lev_le (hδ : 0 < δ) (hx : 0 ≤ x) (h : AtLevel δ e ρ Y S a N M u g x i j) :
    lev δ e ρ Y S a N M u g ≤ x := by
  refine csInf_le ⟨0, ?_⟩ (.inr ⟨hx, i, j, h⟩)
  rintro y (rfl | ⟨hy, -⟩)
  · positivity
  · exact hy

theorem lev_near {y : ℝ} (h : lev δ e ρ Y S a N M u g < y) (hy : y ≤ 1/δ) :
    ∃ x, 0 ≤ x ∧ x < y ∧ ∃ i j, AtLevel δ e ρ Y S a N M u g x i j := by
  unfold lev at h
  obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt (Set.singleton_nonempty _).inl h
  rcases hx with rfl | ⟨h0, i, j, h1⟩
  · exact absurd hxy (not_lt.2 hy)
  · exact ⟨x, h0, hxy, i, j, h1⟩

/-- A quiet path does not reach the height 1/δ in the window. -/
theorem high_small (Y H : ℝ) (N : ℕ) (hY : 0 < Y) (hN : 0 < N) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (a : ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Quiet δ Y a g → high a N g + H ≤ 1/δ := by
  obtain ⟨δ₁, h1, H1⟩ := window_err 1 Y 1 N one_pos hY one_pos hN
  refine ⟨min δ₁ (min (1/4) (1/(2*(|H|+1)))), by positivity, fun δ a g hδ hδ0 hg => ?_⟩
  obtain ⟨t, h2, h3, h4⟩ := high_attained hN a g
  have h5 := (H1 δ a t g hδ (hδ0.trans (min_le_left _ _)) hg h2 h3.le).1
  have d1 : δ ≤ 1/4 := hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d2 : δ ≤ 1/(2*(|H|+1)) := hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : √δ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h6 : 0 ≤ δ*|(t:ℝ)-a| := by positivity
  have h7 : (δ * high a N g)^2 ≤ (1/2)^2 := by
    rw [h4] at h5
    have h8 : δ * high a N g^2 ≤ 1 := by linarith
    calc _ = δ * (δ * high a N g^2) := by ring
      _ ≤ 1/4 * 1 := by gcongr
      _ = _ := by norm_num
  have h8 : δ * high a N g ≤ 1/2 := by nlinarith [abs_le_of_sq_le_sq h7 (by norm_num)]
  have h9 : δ * H ≤ 1/2 := by
    calc δ * H ≤ δ * (|H|+1) := by gcongr; linarith [le_abs_self H]
      _ ≤ 1/(2*(|H|+1)) * (|H|+1) := by gcongr
      _ = 1/2 := by field_simp
  rw [le_div_iff₀ hδ]; linarith

/-- More forbidden points cost more. -/
theorem cost_subset (hδ : 0 < δ) (he : 0 < e) (hSS : S ⊆ S') (M : ℕ) (g : ℕ → ℝ) :
    cost δ e S M g ≤ cost δ e S' M g := by
  refine opt_mono fun k l _ _ => ?_
  have h : wall δ e S M g l ≤ wall δ e S' M g l := by
    by_cases hl : l ∈ S
    · rw [wall, wall, ite_eq_left hl, ite_eq_left (hSS hl)]
    · rw [wall, ite_eq_right hl]; exact wall_nonneg hδ he g l
  rw [finCost, finCost]; linarith

theorem Outer.menu (h : Outer δ ρ Y a N M g i j) (hk : 0 < kink δ g i a j) :
    Menu δ ρ Y a N M g i j := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := h
  exact ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, hk⟩

theorem Outer.len (h : Outer δ ρ Y a N M g i j) : δ * ((j:ℝ) - i) ≤ 4*Y := by
  obtain ⟨-, -, -, -, o5, -, o7, -⟩ := h
  have : δ * ((j:ℝ) - i) = δ*((a:ℝ)-i) + δ*((j:ℝ)-a) := by ring
  linarith

/-! ### The claim -/

theorem level_knot : ∀ e ρ s U Y x : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y →
    0 < x → x < 1 → ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h : ℝ) (N : ℕ), h₀ ≤ h → 0 < N → Even N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M →
      (c+1)*N ≤ M → (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g →
        LevelKnot δ e ρ s U Y h x S (c*N) N M g := by
  intro e ρ s U Y x he he1 hρ _ hs _ hY1 hx hx1
  have hY : 0 < Y := by linarith
  have hxs : 0 < x*s := mul_pos hx hs
  have hE : 0 ≤ √e*(4*Y) := by positivity
  refine ⟨(2*(√e*(4*Y)) + 5)/(x*s) + 1, le_add_of_nonneg_left (by positivity),
    fun h N hh hN hNe => ?_⟩
  have hh1 : 2*(√e*(4*Y)) + 5 ≤ x*s*h := by
    have : (2*(√e*(4*Y)) + 5)/(x*s) ≤ h := by linarith
    rw [div_le_iff₀ hxs] at this; linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  set ε := min 1 (x*s/2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ x*s/2 := min_le_right _ _
  have hxs1 : x*s ≤ s := mul_le_of_le_one_left hs.le hx1.le
  obtain ⟨δ₁, d1, H1⟩ := mild_line e ρ Y ε N he he1 hρ hY hε0 hN
  obtain ⟨δ₂, d2, H2⟩ := outer_line e ρ Y ε N he he1 hρ hY hε0 hN
  obtain ⟨δ₃, d3, H3⟩ := high_small Y 0 N hY hN
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun δ M c S g hδ hδ0 hM _ hS hg i p j hm u hu => ?_⟩
  set a := c*N with ha
  have hae : Even a := hNe.mul_left c
  obtain ⟨m1, m2, m3, m4⟩ := H1 δ M a S g i p j hδ (hδ0.trans (min_le_left _ _)) hg hm
  replace H3 := H3 δ a g hδ (hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))) hg
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hap := hm.2.2.1.le
  have hpN := hm.2.2.2.1
  have hκ : 0 < kink δ g i p j := hm.2.2.2.2.2.2.2.2.2
  have hpS : p ∉ S := wall_avoid hδ he hS hM g p hm.1.2.1
  have hXh := rise_le_high (g := g) hap hpN
  have m3' := abs_le.1 m3
  have hSI : cost δ e S M g ≤ cost δ e (S ∪ Ioo a (a+N)) M g :=
    cost_subset hδ he subset_union_left M g
  -- every line is above the least cost at an allowed place
  have L {i' j' t : ℕ} (hO : Outer δ ρ Y a N M g i' j') (h1 : a ≤ t) (h2 : t < a + N) (h3 : t ∉ S) :
      cost δ e S M g ≤ lineCost δ e S a M g i' j' (psum g t - psum g a) +
        √δ * (√e*(4*Y) + ε) := by
    refine (H2 δ M a S S g i' t j' hδ (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))) hg
      hO h1 h2 h3 fun _ _ => Iff.rfl).trans ?_
    have := hO.len
    gcongr
  refine ⟨fun hux => ?_, fun hfirm => ?_⟩
  · -- the line of p is the least one at the height M + h
    have hu1 : x*s ≤ kink δ g i p j - u := by
      have : s < kink δ g i p j := by nlinarith [hu.1]
      nlinarith
    have hku : u + x*s/2 ≤ kink δ g i a j := by linarith
    have hka : 0 < kink δ g i a j := by linarith [hu.1]
    refine lev_le hδ (add_nonneg (high_floor a N g) hh0.le)
      (i := i) (j := j) ⟨m1.menu hka, by linarith, ?_, fun i' j' hm' hk' => ?_⟩
    · rw [line_sub δ e S a M g i j _ (psum g p - psum g a)]
      have h1 : (x*s/2) * h ≤ kink δ g i a j * (high a N g + h - (psum g p - psum g a)) := by
        have : x*s/2 ≤ kink δ g i a j := by linarith [hu.1]
        refine mul_le_mul this (by linarith) hh0.le hka.le
      have h2 : ε * √δ ≤ √δ * (2 * (kink δ g i a j *
          (high a N g + h - (psum g p - psum g a)))) := by
        rw [mul_comm]; gcongr; linarith
      linarith
    · rw [line_sub δ e S a M g i j _ (psum g p - psum g a),
        line_sub δ e S a M g i' j' _ (psum g p - psum g a)]
      have h1 := L hm'.outer hap hpN hpS
      have h2 : (x*s/2) * h ≤ (kink δ g i a j - kink δ g i' a j') *
          (high a N g + h - (psum g p - psum g a)) :=
        mul_le_mul (by linarith) (by linarith) hh0.le (by linarith)
      have h3 : √δ * (√e*(4*Y) + 2*ε) ≤ √δ * (2 * ((kink δ g i a j - kink δ g i' a j') *
          (high a N g + h - (psum g p - psum g a)))) := by
        gcongr; linarith
      linarith
  · by_contra! hlt
    -- a line with a larger kink below the highest even point
    obtain ⟨y, hy0, hyh, i', j', g1, g2, g3, g4⟩ := lev_near (y := highEven a N g - h)
      (by rw [Firm] at hfirm; linarith) (by linarith [even_le_high a N g])
    obtain ⟨t₀, t1, t2, t3, t4⟩ := even_attained hN hae g
    obtain ⟨t, r1, r2, r3, r4, r5⟩ : ∃ t, a ≤ t ∧ t < a + N ∧ t ∉ S ∧
        highEven a N g ≤ psum g t - psum g a ∧
        psum g p - psum g a ≤ psum g t - psum g a := by
      rcases le_total (psum g p - psum g a) (highEven a N g) with h1 | h1
      · exact ⟨t₀, t1, t2, fun h => Nat.not_even_iff_odd.2 (hS _ h) t3, t4.ge, t4 ▸ h1⟩
      · exact ⟨p, hap, hpN, hpS, h1, le_rfl⟩
    set X := psum g t - psum g a with hX
    have h1 := L g1.outer r1 r2 r3
    rw [line_sub δ e S a M g i' j' _ y] at h1
    have hyX : h ≤ X - y := by linarith
    by_cases hka : 0 < kink δ g i a j
    · have h2 := g4 i j (m1.menu hka) (by nlinarith [hu.1])
      rw [line_sub δ e S a M g i j y (psum g p - psum g a)] at h2
      have h3 : (x*s/2) * h ≤ (kink δ g i' a j' - kink δ g i a j) * (X - y) := by
        refine mul_le_mul ?_ hyX hh0.le ?_ <;> nlinarith [hu.1]
      have h4 : √δ * (√e*(4*Y) + 2*ε) < √δ * (2 * ((kink δ g i' a j' - kink δ g i a j) *
          (X - y))) := by
        gcongr; linarith
      have h5 : 0 ≤ √δ * (2 * (kink δ g i a j * (X - (psum g p - psum g a)))) := by
        have : 0 ≤ X - (psum g p - psum g a) := by linarith
        positivity
      linarith
    · -- the line of p is not in the menu: its knot goes to a
      have haS : a ∉ S ∪ Ioo a (a+N) := by
        rintro (h | h)
        · exact Nat.not_even_iff_odd.2 (hS _ h) hae
        · exact lt_irrefl _ h.1
      have h2 := H2 δ M a S (S ∪ Ioo a (a+N)) g i a j hδ
        (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))) hg m1 le_rfl (by omega) haS
        fun k hk => ⟨fun h => h.resolve_right fun h => by
          have := h.1; have := h.2; omega, fun h => .inl h⟩
      rw [sub_self, line_sub δ e S a M g i j 0 (psum g p - psum g a)] at h2
      have h3 : √δ * (√e * (δ * ((j:ℝ) - i)) + ε) ≤ √δ * (√e*(4*Y) + ε) := by
        have := m1.len
        gcongr
      have h4 : 2 * √δ * kink δ g i a j * (psum g p - psum g a - 0) ≤ ε*√δ := by
        rw [sub_zero]
        rcases le_total 0 (psum g p - psum g a) with h5 | h5
        · refine le_trans ?_ (show 0 ≤ ε*√δ by positivity)
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hka)) h5
        · have h6 := m4 a le_rfl (by omega)
          have h7 : 2 * √δ * kink δ g i p j * (psum g p - psum g a) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) h5
          linarith
      have h5 : (x*s) * h ≤ kink δ g i' a j' * (X - y) := by
        refine mul_le_mul ?_ hyX hh0.le ?_ <;> linarith [hu.1]
      have h6 : √δ * (2*(√e*(4*Y)) + 4*ε) < √δ * (2 * (kink δ g i' a j' * (X - y))) := by
        gcongr; linarith
      linarith

end OracleCount.PhiFinite
