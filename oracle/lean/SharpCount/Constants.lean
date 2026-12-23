module

public import SharpCount.Block
public import SharpCount.WindowProb

/-! # Choice of the constants in the rigidity lemma

`window_constants` fixes, in this order, the growth constant Y, the window length K, the tolerance s
for the interpolations, the cell length r, the number 2n of cells, the slope tolerance ρ, the shift
t and the excess tolerance x. None of them depends on the block length. `pin_constants` then fixes,
for a given flatness γ, the number N of candidates and the length L of their neighbourhoods. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- Failure of a window that starts at y, between the random ends P and Q. -/
def BadWin (δ t ρ Y σ : ℝ) (m y H n : ℕ) (P Q : (ℕ → ℝ) → ℕ) : Set (ℕ → ℝ) :=
  {g | ¬ Window δ (path δ g) m y H n Y σ} ∪
    ⋃ k ∈ Finset.range (2*n), {g | t*ρ < second δ (path δ g) t (y+k*H) H (P g) (Q g)}

/-- All constants that concern a single window. -/
theorem window_constants {a ϑ τ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) (hτ : 0 < τ) :
    ∃ (Y K s σ r ρ t x κ : ℝ) (n : ℕ), 0 ≤ Y ∧ 2 ≤ K ∧ 0 ≤ s ∧ 0 < r ∧ r ≤ 1 ∧ 0 < ρ ∧
      2*n^2*ρ ≤ 1 ∧ 0 < t ∧ 0 < x ∧ x ≤ 1 ∧ 2*x ≤ t*ρ ∧ 0 ≤ κ ∧ κ ≤ τ*K ∧
      (3*K) * ((s + √(4*x*(3*K) + 4*s^2))/a^2) + 288*(1+Y)/a ≤ κ ∧
      ∀ (δ : ℝ) (H : ℕ), 0 < δ → δ ≤ 1 → 0 < H → r/2 ≤ H*δ → H*δ ≤ r →
        K ≤ 2*n*(H*δ) ∧ 2*n*(H*δ) ≤ 3*K ∧ σ + 4*n*ρ + 6*√(H*δ*energyBound Y (3*K)) ≤ s ∧
        ∀ (y m : ℕ) (P Q : (ℕ → ℝ) → ℕ), Measurable P → Measurable Q → (∀ g, P g ≤ y) →
          (∀ g, y+2*n*H ≤ Q g) → (∀ g, Q g ≤ m) →
          (∀ k < 2*n, ∀ g θ, P (shift θ (Finset.Ico (y+k*H) (y+k*H+H)) g) = P g) →
          (∀ k < 2*n, ∀ g θ, Q (shift θ (Finset.Ico (y+k*H) (y+k*H+H)) g) = Q g) →
          gaussLaw.real (BadWin δ t ρ Y σ m y H n P Q) ≤ 2*ϑ := by
  obtain ⟨Y, hY1, K₁, hK₁, hW⟩ := window_prob hϑ
  obtain ⟨C, hC, hsec⟩ := second_mean
  have hY : 0 ≤ Y := by linarith
  set K := K₁ + 576*(1+Y)/(a*τ) with hKdef
  have hK1 : K₁ ≤ K := le_add_of_nonneg_right (by positivity)
  have hK2 : 2 ≤ K := hK₁.trans hK1
  have hK0 : 0 < K := by linarith
  have hKτ : 288*(1+Y)/a ≤ τ/2*K := by
    have h1 : τ/2*(576*(1+Y)/(a*τ)) = 288*(1+Y)/a := by field_simp; ring
    have h2 : 0 ≤ τ/2*K₁ := by positivity
    have h3 : τ/2*K = τ/2*K₁ + 288*(1+Y)/a := by rw [hKdef, mul_add, h1]
    linarith
  set s := a^2*τ/24 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨r₀, hr₀, hprob⟩ := hW K hK1 (s/3) (by positivity)
  set E := energyBound Y (3*K)
  have hE : 0 ≤ E := energyBound_nonneg hY (by positivity)
  set r := min (min r₀ 1) (s^2/(324*(E+1))) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr2 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hrE : 6*√(r*E) ≤ s/3 := by
    have h1 : r*(324*(E+1)) ≤ s^2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : √(r*E) ≤ s/18 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith
  set n := ⌈K/r⌉₊ with hn
  have hn1 : K ≤ n*r := (div_le_iff₀ hr0).1 (Nat.le_ceil _)
  have hn2 : n*r ≤ K + r := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ K/r by positivity)).le
    calc (n:ℝ)*r ≤ (K/r+1)*r := by gcongr
      _ = _ := by field_simp
  have hn0 : 0 < n := Nat.ceil_pos.2 (by positivity)
  have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
  set ρ : ℝ := min (1/(2*(n:ℝ)^2)) (s/(12*n)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 2*n^2*ρ ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left (1/(2*(n:ℝ)^2)) (s/(12*n)))
    linarith
  have hρ2 : 4*n*ρ ≤ s/3 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1/(2*(n:ℝ)^2)) (s/(12*n)))
    linarith
  set t := min 1 (ϑ*ρ/(2*n*C)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : 2*n*(C*t^2/(t*ρ)) ≤ ϑ := by
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (ϑ*ρ/(2*n*C)))
    have h2 : 2*n*(C*t^2/(t*ρ)) = t*(2*n*C)/ρ := by field_simp
    rw [h2, div_le_iff₀ hρ0]; exact h1
  set x := min (min 1 (t*ρ/2)) (5*s^2/(12*K)) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hx2 : x ≤ t*ρ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hx3 : √(4*x*(3*K) + 4*s^2) ≤ 3*s := by
    have h1 : x*(12*K) ≤ 5*s^2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  refine ⟨Y, K, s, s/3, r, ρ, t, x, τ*K, n, hY, hK2, hs0.le, hr0, hr1, hρ0, hρ1, ht0, hx0, hx1,
    by linarith, by positivity, le_rfl, ?_, fun δ H hδ hδ1 hH hH1 hH2 => ?_⟩
  · have h1 : (s + √(4*x*(3*K) + 4*s^2))/a^2 ≤ τ/6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 4*s = τ/6*a^2 := by rw [hs]; ring
      linarith
    calc _ ≤ 3*K*(τ/6) + τ/2*K := by gcongr
      _ = _ := by ring
  · have hHδ : 0 < H*δ := by positivity
    have k1 : K ≤ 2*n*(H*δ) := by
      have : (n:ℝ)*(r/2) ≤ n*(H*δ) := by gcongr
      linarith
    have k2 : 2*n*(H*δ) ≤ 3*K := by
      have : (n:ℝ)*(H*δ) ≤ n*r := by gcongr
      linarith
    refine ⟨k1, k2, ?_, fun y m P Q hP hQ hPy hQy hQm hPs hQs => ?_⟩
    · have : √(H*δ*E) ≤ √(r*E) := by gcongr
      linarith
    · have w1 := hprob δ H n y m hδ hδ1 hH (hH2.trans hr2) k1 k2
      have w2 : gaussLaw.real (⋃ k ∈ Finset.range (2*n),
          {g | t*ρ < second δ (path δ g) t (y+k*H) H (P g) (Q g)}) ≤ ϑ := by
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        have h3 : ∀ k ∈ Finset.range (2*n), gaussLaw.real
            {g | t*ρ < second δ (path δ g) t (y+k*H) H (P g) (Q g)} ≤ C*t^2/(t*ρ) := by
          intro k hk
          rw [Finset.mem_range] at hk
          have h4 : y+k*H+H ≤ y+2*n*H := by
            have : k*H+H = (k+1)*H := by ring
            rw [add_assoc, this]; gcongr; omega
          obtain ⟨i1, i2⟩ := hsec δ t (y+k*H) H m hδ hδ1 hH (hH2.trans hr1) ht0 ht1 P Q hP hQ
            (fun g => (hPy g).trans (Nat.le_add_right _ _)) (fun g => h4.trans (hQy g)) hQm
            (hPs k hk) (hQs k hk)
          exact markov (fun g => second_nonneg hδ ((hPy g).trans (Nat.le_add_right _ _))
            (h4.trans (hQy g)) t) i1 (by positivity) i2
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; exact ht2
      unfold BadWin
      linarith [measureReal_union_le (μ := gaussLaw) {g | ¬ Window δ (path δ g) m y H n Y (s/3)}
        (⋃ k ∈ Finset.range (2*n), {g | t*ρ < second δ (path δ g) t (y+k*H) H (P g) (Q g)})]

/-! ### Closed blocks -/

/-- A row of candidates contains a flat point, and the path grows slowly around all of them. -/
def Closed (δ γ : ℝ) (m Λ N b : ℕ) : Set (ℕ → ℝ) :=
  {g | (∃ k < N, g ∈ FlatAt δ γ Λ (cand b Λ k)) ∧
    ∀ k < N, Grow δ (path δ g) m (cand b Λ k) (Λ*δ/64)}

/-- On a closed row the pin is flat for the whole chain. -/
theorem closed_flat {δ γ : ℝ} {m Λ N b : ℕ} {g : ℕ → ℝ} (h : g ∈ Closed δ γ m Λ N b)
    (hN : 0 < N) (hδ : 0 < δ) (hL : 2 ≤ Λ*δ) {x : ℕ} (hx : x ≤ m) :
    Flat δ (path δ g) γ (pick δ γ Λ N b g) x := by
  have h1 := pick_flat h.1
  have h2 : pickIx δ γ Λ N b g < N :=
    (Nat.findGreatest_le (P := fun k => g ∈ FlatAt δ γ Λ (cand b Λ k)) (N-1)).trans_lt (by omega)
  have h3 : Grow δ (path δ g) m (pick δ γ Λ N b g) (Λ*δ/64) := h.2 _ h2
  set c := pick δ γ Λ N b g
  by_cases h4 : c ≤ x+Λ ∧ x ≤ c+Λ
  · exact h1 x h4
  · have h5 : (Λ:ℝ) ≤ |(x:ℝ)-c| := by
      rcases not_and_or.1 h4 with h6 | h6
      · have : ((x+Λ : ℕ):ℝ) ≤ c := Nat.cast_le.2 (by omega)
        push_cast at this
        rw [abs_sub_comm]
        exact (by linarith : (Λ:ℝ) ≤ c - x).trans (le_abs_self _)
      · have : ((c+Λ : ℕ):ℝ) ≤ x := Nat.cast_le.2 (by omega)
        push_cast at this
        exact (by linarith : (Λ:ℝ) ≤ x - c).trans (le_abs_self _)
    have h6 : Λ*δ ≤ |(x:ℝ)-c| * δ := by gcongr
    have h7 := h3 x hx
    set u := |(x:ℝ)-c| * δ
    have h8 : Λ*δ/64*(1+u) ≤ u^2/32 := by
      have h9 : Λ*δ*(1+u) ≤ u*(2*u) := by
        apply mul_le_mul h6 (by linarith) (by linarith) (by linarith)
      nlinarith
    refine ⟨fun h9 => ?_, fun _ => h7.trans h8⟩
    have h10 : u = 2 := by linarith
    -- the boundary case: distance exactly two
    have h11 : (Λ:ℝ)*δ = 2 := by linarith
    have h12 : |(x:ℝ)-c| = Λ := by
      have : |(x:ℝ)-c| * δ = Λ*δ := by rw [h11]; exact h10
      exact mul_right_cancel₀ hδ.ne' this
    exfalso
    rcases not_and_or.1 h4 with h6 | h6
    · have h13 : ((x+Λ+1 : ℕ):ℝ) ≤ c := Nat.cast_le.2 (by omega)
      push_cast at h13
      have := neg_abs_le ((x:ℝ)-c)
      linarith
    · have h13 : ((c+Λ+1 : ℕ):ℝ) ≤ x := Nat.cast_le.2 (by omega)
      push_cast at h13
      have := le_abs_self ((x:ℝ)-c)
      linarith

theorem pin_constants {γ ϑ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (hϑ : 0 < ϑ) :
    ∃ (N : ℕ) (L δ₀ : ℝ), 0 < N ∧ 2 ≤ L ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ (δ : ℝ) (Λ b m : ℕ), 0 < δ →
      δ ≤ δ₀ → L ≤ Λ*δ → gaussLaw.real (Closed δ γ m Λ N b)ᶜ ≤ ϑ := by
  obtain ⟨p, δ₀, hp, hδ₀, hδ₁, hflat⟩ := flat_prob hγ hγ1
  obtain ⟨C, hC, htail⟩ := growth_tail
  have hp1 : p ≤ 1 := (hflat δ₀ hδ₀ le_rfl 0 0 le_rfl).trans measureReal_le_one
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show 0 < ϑ/2 by positivity)
    (show 1-p < 1 by linarith)
  set N := N₀+1
  have hN : (1-p)^N ≤ ϑ/2 := by
    rw [pow_succ]
    have h1 : 0 ≤ (1-p)^N₀ := pow_nonneg (by linarith) _
    nlinarith
  set A := N*(C*64^4) with hA
  have hA0 : 0 < A := by positivity
  set L := 2*A/ϑ + 2 with hL
  have hL2 : 2 ≤ L := le_add_of_nonneg_left (by positivity)
  refine ⟨N, L, δ₀, Nat.succ_pos _, hL2, hδ₀, hδ₁, fun δ Λ b m hδ hδ1 hΛ => ?_⟩
  have h1 := no_pin (hflat δ hδ hδ1 Λ) hp1 b N
  have h2 : gaussLaw.real (⋃ k ∈ Finset.range N,
      {g | ¬ Grow δ (path δ g) m (cand b Λ k) (Λ*δ/64)}) ≤ ϑ/2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ =>
      htail δ hδ (hδ1.trans hδ₁) (cand b Λ k) m (Λ*δ/64) (by linarith)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : (0:ℝ) < Λ*δ := by linarith
    calc (N:ℝ)*(C/(Λ*δ/64)^4) = A/(Λ*δ)^4 := by rw [hA]; field_simp
      _ ≤ A/L := by
        gcongr
        exact hΛ.trans (le_self_pow₀ (by linarith) (by norm_num))
      _ ≤ _ := by
        rw [div_le_iff₀ (by linarith), hL]
        have : ϑ/2*(2*A/ϑ+2) = A + ϑ := by field_simp
        linarith
  have hsub : (Closed δ γ m Λ N b)ᶜ ⊆ {g | ∀ k, k < N → g ∈ (FlatAt δ γ Λ (cand b Λ k))ᶜ} ∪
      ⋃ k ∈ Finset.range N, {g | ¬ Grow δ (path δ g) m (cand b Λ k) (Λ*δ/64)} := by
    intro g hg
    by_contra hc
    rw [mem_union, not_or] at hc
    obtain ⟨c1, c2⟩ := hc
    refine hg ⟨?_, fun k hk => ?_⟩
    · by_contra h3
      exact c1 fun k hk h4 => h3 ⟨k, hk, h4⟩
    · by_contra h3
      exact c2 (mem_biUnion (Finset.mem_range.2 hk) h3)
  linarith [(measureReal_mono (μ := gaussLaw) hsub).trans (measureReal_union_le _ _)]

end OracleCount.SharpCount.Mesh
