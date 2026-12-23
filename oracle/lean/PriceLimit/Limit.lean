module

public import PriceLimit.Step
import Mathlib.Tactic

/-! # The limit of the price of a bin, from four lemmas

Section 5 of `oracle/notes/price-law-lean.md`. The inputs are the statements `LemA2`, `LemA3`,
`LemC` and `LemF` in `Defs`, and a bound for the constants `a N p`.

* `scales`: local times at two scales whose ratio is q 4^k are close.
* `lemG_of`: P(s) - C ≤ (1 + n^{5/2}) (P(s') - C) + ε s^{5/6} if s = n³ s' and n = q 4^k.
* `exists_ratio`: every large ratio is within a factor 1 + 1/Q of a number q 4^k.
* `priceLaw_of`: s^{-5/6} (P(s) - C) converges, to a positive number. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh Budget

variable {Λ : ℝ}

/-! ### Two scales -/

/-- A small power. -/
theorem small_root {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 ≤ x → x ≤ δ →
    C * x^(1/20:ℝ) ≤ ε := by
  refine ⟨(ε/C)^(20:ℝ), by positivity, fun x hx h => ?_⟩
  have h1 := Real.rpow_le_rpow hx h (show (0:ℝ) ≤ 1/20 by norm_num)
  rw [← Real.rpow_mul (by positivity)] at h1
  norm_num at h1
  calc _ ≤ C * (ε/C) := by gcongr
    _ = ε := mul_div_cancel₀ _ hC.ne'

/-- One ratio q. -/
theorem scale_one (hC : LemC Λ) {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧
    ∀ (k b : ℕ) (d : ℝ), 0 < d → 0 < b → q*4^k*b*d ≤ τ → Sure fun m g => ∀ u, Curve d Λ m u →
      |locT d b m (fun x => path d g x - u x) - locT d (q*4^k*b) m (fun x => path d g x - u x)| ≤
        ε*(m*d) := by
  obtain ⟨τ₁, A₀, C, hτ₁, -, hC0, h1, h2⟩ := hC
  obtain ⟨τ₂, C', hτ₂, hC', h3⟩ := h2 q hq
  obtain ⟨δ, hδ, h4⟩ := small_root (show 0 < C + C' by positivity) hε
  refine ⟨min (min τ₁ τ₂) (min δ (1/2)), by positivity, fun k b d hd hb h => ?_⟩
  have e1 := h.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := h.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := h.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := h.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h4k : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have hb0 : (0:ℝ) < b := Nat.cast_pos.2 hb
  have a1 : 4^k*(b*d) ≤ q*(4^k*(b*d)) := le_mul_of_one_le_left (by positivity) hq1
  have a2 : b*d ≤ 4^k*(b*d) := le_mul_of_one_le_left (by positivity) h4k
  have a3 : (q:ℝ)*4^k*b*d = q*(4^k*(b*d)) := by ring
  have s1 := h1 d b hd hb (by linarith)
  have s2 := h3 d (4^k*b) hd (by positivity) (by push_cast; linarith)
  refine (s1.and s2).mono ?_
  filter_upwards with m g h5 u hu
  have b1 := (h5.1 u hu k (by linarith)).2 0 (Nat.zero_le k)
  have b2 := h5.2 u hu
  rw [pow_zero, one_mul] at b1
  rw [← mul_assoc] at b2
  push_cast at b2
  have hl : (0:ℝ) ≤ m*d := by positivity
  have c1 : (4^k*b*d:ℝ)^(1/20:ℝ) ≤ (q*4^k*b*d:ℝ)^(1/20:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [show (q:ℝ)*(4^k*b)*d = q*4^k*b*d by ring] at b2
  refine (abs_sub_le _ (locT d (4^k*b) m (fun x => path d g x - u x)) _).trans ?_
  calc _ ≤ C*(q*4^k*b*d:ℝ)^(1/20:ℝ)*(m*d) + C'*(q*4^k*b*d:ℝ)^(1/20:ℝ)*(m*d) := by
        refine add_le_add (b1.trans ?_) b2
        gcongr
    _ = ((C+C')*(q*4^k*b*d:ℝ)^(1/20:ℝ))*(m*d) := by ring
    _ ≤ _ := by gcongr; exact h4 _ (by positivity) e3

/-- All ratios q up to Q. -/
theorem scales (hC : LemC Λ) (Q : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧
    ∀ (q k b : ℕ) (d : ℝ), 2 ≤ q → q ≤ Q → 0 < d → 0 < b → q*4^k*b*d ≤ τ →
      Sure fun m g => ∀ u, Curve d Λ m u →
        |locT d b m (fun x => path d g x - u x) -
          locT d (q*4^k*b) m (fun x => path d g x - u x)| ≤ ε*(m*d) := by
  induction Q with
  | zero => exact ⟨1, one_pos, fun q k b d h1 h2 => by omega⟩
  | succ Q ih =>
    obtain ⟨τ, hτ, h⟩ := ih
    rcases le_or_gt 2 (Q+1) with hQ | hQ
    · obtain ⟨τ', hτ', h'⟩ := scale_one hC hQ hε
      refine ⟨min τ τ', by positivity, fun q k b d h1 h2 hd hb h3 => ?_⟩
      rcases Nat.lt_or_ge Q q with h4 | h4
      · obtain rfl : q = Q+1 := by omega
        exact h' k b d hd hb (h3.trans (min_le_right _ _))
      · exact h q k b d h1 h4 hd hb (h3.trans (min_le_left _ _))
    · exact ⟨τ, hτ, fun q k b d h1 h2 => by omega⟩

/-! ### Two prices -/

/-- **The conclusion for prices with the ratio n³.** -/
theorem lemG_of (hA2 : LemA2) (hA3 : LemA3) (hC : LemC 4) {a : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : ∀ N p, 0 ≤ a N p ∧ a N p ≤ K) (hF : LemF a 4) : LemG := by
  intro ε Q hε hQ
  have hK : 0 ≤ K := (ha 0 0).1.trans (ha 0 0).2
  obtain ⟨N, R, p₀, σ₀, hN, hR, hp₀, hσ₀, hF'⟩ := hF (ε/4) (by positivity)
  obtain ⟨τ, hτ, hS⟩ := scales hC (4*Q) (show 0 < ε/(2*(K+1)) by positivity)
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hR' : (0:ℝ) < R := Nat.cast_pos.2 hR
  refine ⟨min σ₀ (min 1 (τ/(R*N))), by positivity, fun σ q k hσ hq1 hq2 hn => ?_⟩
  set n := q*4^k with hndef
  have hnpos : 0 < n := Nat.mul_pos (by omega) (by positivity)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hnpos
  have hn0 : (0:ℝ) < n := by linarith
  have e1 := hn.trans (min_le_left _ _)
  have e2 := hn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 := hn.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at e3
  have hσn : σ ≤ n*σ := le_mul_of_one_le_left hσ.le hn1
  have hS' : (0:ℝ) < σ^(5/2:ℝ) := by positivity
  have hc : (0:ℝ) ≤ (n:ℝ)^(5/2:ℝ) := by positivity
  have hsplit : (n*σ)^(5/2:ℝ) = (n:ℝ)^(5/2:ℝ) * σ^(5/2:ℝ) := Real.mul_rpow hn0.le hσ.le
  have main := price_step hA2 hA3 (s := (n*σ)^3) (s' := σ^3) (c := (n:ℝ)^(5/2:ℝ))
    (e := ε*(n*σ)^(5/2:ℝ)) (by positivity) (pow_le_one₀ (by positivity) e2) (by positivity)
    (pow_le_one₀ hσ.le (hσn.trans e2)) hc (by positivity) fun d₁ hd₁ => ?_
  · rw [priceP_zero] at main
    linarith
  -- the mesh
  set p := p₀*(⌈σ/d₁⌉₊+1) with hpdef
  have hp : 0 < p := by positivity
  have hp' : (0:ℝ) < p := Nat.cast_pos.2 hp
  have hpd : p*(σ/p) = σ := mul_div_cancel₀ _ hp'.ne'
  have hd : 0 < σ/p := by positivity
  refine ⟨σ/p, hd, ?_, ?_⟩
  · rw [div_le_iff₀ hp', ← div_le_iff₀' hd₁]
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hp₀)
  set d := σ/p with hddef
  have f1 := hF' p 1 σ d hp (Dvd.intro _ rfl) one_pos hσ (hσn.trans e1)
    (by rw [Nat.cast_one, mul_one, hpd])
  have f2 := hF' p n (n*σ) d hp (Dvd.intro _ rfl) hnpos (by positivity) e1
    (by rw [mul_right_comm, hpd, mul_comm])
  have f3 := hS q k (R*N*p) d (hQ.trans hq1) hq2 hd (by positivity) (by
    calc _ = (n:ℝ)*(p*d)*(R*N) := by rw [hndef]; push_cast; ring
      _ ≤ τ := by rw [hpd]; exact e3)
  refine ((f1.and f2).and f3).mono ?_
  filter_upwards with m g hg u hu
  have b1 := hg.1.1 u hu
  have b2 := hg.1.2 u hu
  have b3 := hg.2 u hu
  rw [← hndef, mul_comm n] at b3
  rw [mul_one] at b1
  set l : ℝ := m*d with hl
  have hl0 : 0 ≤ l := by positivity
  set T := locT d (R*N*p) m (fun x => path d g x - u x)
  set T' := locT d (R*N*p*n) m (fun x => path d g x - u x)
  unfold con
  set M := mrg (σ^3) d (zer (fun x => path d g x - u x) 1 0 m) 0 m
  set M' := mrg ((n*σ)^3) d (zer (fun x => path d g x - u x) 1 0 m) 0 m
  obtain ⟨ha0, haK⟩ := ha N p
  have b4 : a N p * (T' - T) ≤ ε/2*l := by
    have h1 : T' - T ≤ ε/(2*(K+1))*l := by linarith [(abs_le.1 b3).1]
    calc _ ≤ a N p * (ε/(2*(K+1))*l) := by gcongr
      _ ≤ (K+1) * (ε/(2*(K+1))*l) := by gcongr; linarith
      _ = _ := by field_simp
  have b5 : M'/(n*σ)^(5/2:ℝ) ≤ M/σ^(5/2:ℝ) + ε*l := by
    linarith [(abs_le.1 b1).1, (abs_le.1 b2).2]
  rw [div_le_iff₀ (by positivity)] at b5
  refine b5.trans (le_of_eq ?_)
  rw [hsplit]
  field_simp

/-- Every ratio above Q is close to a number q 4^k. -/
theorem exists_ratio {Q : ℕ} (hQ : 0 < Q) {r : ℝ} (hr : Q ≤ r) : ∃ q k : ℕ, Q ≤ q ∧ q ≤ 4*Q ∧
    r ≤ (q*4^k:ℕ) ∧ ((q*4^k:ℕ):ℝ) ≤ (1+1/Q)*r := by
  have hQ' : (0:ℝ) < Q := Nat.cast_pos.2 hQ
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ r/Q by rwa [le_div_iff₀ hQ', one_mul])
    (show (1:ℝ) < 4 by norm_num)
  rw [le_div_iff₀ hQ'] at h1
  rw [div_lt_iff₀ hQ', pow_succ] at h2
  have h4 : (0:ℝ) < 4^k := by positivity
  have h0 : 0 ≤ r/4^k := by have := hQ'.trans_le hr; positivity
  have h3 := Nat.le_ceil (r/4^k)
  have h5 := (Nat.ceil_lt_add_one h0).le
  refine ⟨⌈r/4^k⌉₊, k, ?_, ?_, ?_, ?_⟩
  · have : (Q:ℝ) ≤ ⌈r/4^k⌉₊ := le_trans (by rw [le_div_iff₀ h4]; linarith) h3
    exact_mod_cast this
  · refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ h4]; push_cast; linarith
  · rw [div_le_iff₀ h4] at h3; push_cast; exact h3
  · push_cast
    calc _ ≤ (r/4^k+1)*4^k := by gcongr
      _ = r + 4^k := by field_simp
      _ ≤ r + r/Q := by gcongr; rwa [le_div_iff₀ hQ']
      _ = _ := by ring

/-! ### The limit -/

/-- The scaled excess as a function of σ = s^{1/3}. -/
def exc (σ : ℝ) : ℝ := (priceP (σ^3) - sharpC) / σ^(5/2:ℝ)

theorem cube_pow {σ : ℝ} (hσ : 0 < σ) : (σ^3)^(5/6:ℝ) = σ^(5/2:ℝ) := by
  rw [← Real.rpow_natCast σ 3, ← Real.rpow_mul hσ.le]; norm_num

theorem excess_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ priceP s - sharpC := by
  rw [← priceP_zero, sub_nonneg]
  exact priceP_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs

theorem exc_nonneg {σ : ℝ} (hσ : 0 < σ) : 0 ≤ exc σ :=
  div_nonneg (excess_nonneg (by positivity)) (by positivity)

theorem exc_bdd : ∃ K : ℝ, 0 < K ∧ ∀ σ, 0 < σ → exc σ ≤ K := by
  obtain ⟨c, K, -, -, h⟩ := priceP_order
  refine ⟨max K 1, by positivity, fun σ hσ => ?_⟩
  rw [exc, div_le_iff₀ (by positivity), ← cube_pow hσ]
  exact (h _ (by positivity)).trans (by gcongr; exact le_max_left _ _)

/-- The excess at σ is almost bounded by the excess at every much smaller σ'. -/
theorem exc_step (hG : LemG) {K : ℝ} (hK : 0 < K) (hbd : ∀ σ, 0 < σ → exc σ ≤ K) {δ : ℝ}
    (hδ : 0 < δ) {Q : ℕ} (hQ : 2 ≤ Q) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
      ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ', 0 < σ' → σ' ≤ σ₁ →
        exc σ ≤ (1+1/Q)^(5/2:ℝ) * (exc σ' + 2*δ) := by
  obtain ⟨σ₀, hσ₀, h⟩ := hG δ Q hδ hQ
  have hQ' : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ) < Q := by linarith
  refine ⟨σ₀/2, by positivity, fun σ hσ hσ1 => ⟨σ/(Q+1+K/δ), by positivity, fun σ' hσ' h1 => ?_⟩⟩
  rw [le_div_iff₀ (by positivity)] at h1
  have hr : Q + 1 + K/δ ≤ σ/σ' := by rw [le_div_iff₀ hσ']; linarith
  have hKδ : 0 < K/δ := by positivity
  obtain ⟨q, k, hq1, hq2, hn1, hn2⟩ := exists_ratio (Q := Q) (by omega) (r := σ/σ') (by linarith)
  set n := q*4^k with hndef
  have hn3 : (1:ℝ) ≤ n := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  rw [div_le_iff₀ hσ'] at hn1
  have hn4 : n*σ' ≤ (1+1/Q)*σ := by
    calc _ ≤ (1+1/Q)*(σ/σ')*σ' := by gcongr
      _ = _ := by field_simp
  have hQ1 : (1:ℝ)/Q ≤ 1 := by rw [div_le_one hQ0]; linarith
  have h2 := h σ' q k hσ' hq1 hq2 (by
    calc _ ≤ _ := hn4
      _ ≤ (1+1)*σ := by gcongr
      _ ≤ σ₀ := by linarith)
  rw [← hndef] at h2
  have hnσ : 0 < n*σ' := by positivity
  -- the excess at n σ'
  have h3 : exc (n*σ') ≤ exc σ' + 2*δ := by
    have hp : K/δ ≤ (n:ℝ)^(5/2:ℝ) := by
      calc K/δ ≤ σ/σ' := by linarith
        _ ≤ n := by rw [div_le_iff₀ hσ']; exact hn1
        _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn3 (by norm_num)
    rw [div_le_iff₀ hδ] at hp
    have hn5 : (0:ℝ) < (n:ℝ)^(5/2:ℝ) := by positivity
    have hs5 : (0:ℝ) < σ'^(5/2:ℝ) := by positivity
    have e1 : priceP (σ'^3) - sharpC = exc σ' * σ'^(5/2:ℝ) := by
      rw [exc, div_mul_cancel₀ _ hs5.ne']
    rw [exc, div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    rw [e1, Real.mul_rpow hn0.le hσ'.le]
    have h5 : exc σ' ≤ δ*(n:ℝ)^(5/2:ℝ) := (hbd σ' hσ').trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h5 hs5.le]
  have h4 : priceP (σ^3) - sharpC ≤ exc (n*σ') * (n*σ')^(5/2:ℝ) := by
    rw [exc, div_mul_cancel₀ _ (by positivity)]
    have : σ^3 ≤ (n*σ')^3 := by gcongr
    linarith [priceP_mono (mem_Ici.2 (by positivity : (0:ℝ) ≤ σ^3))
      (mem_Ici.2 (by positivity : (0:ℝ) ≤ (n*σ')^3)) this]
  have h6 := exc_nonneg hnσ
  rw [exc, div_le_iff₀ (by positivity)]
  calc _ ≤ exc (n*σ') * ((1+1/Q)*σ)^(5/2:ℝ) := h4.trans (by gcongr)
    _ = (1+1/Q)^(5/2:ℝ) * exc (n*σ') * σ^(5/2:ℝ) := by
      rw [Real.mul_rpow (by positivity) hσ.le]; ring
    _ ≤ _ := by gcongr

/-- The scaled excess converges as σ → 0. -/
theorem exc_tendsto (hG : LemG) : ∃ c, Tendsto exc (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨K, hK, hbd⟩ := exc_bdd
  have hpos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  have hsmall (x : ℝ) (hx : 0 < x) : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ≤ x :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx)
  have b1 : IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) exc :=
    isBoundedUnder_of_eventually_ge (hpos.mono fun σ hσ => exc_nonneg hσ)
  have b2 : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) exc :=
    isBoundedUnder_of_eventually_le (hpos.mono fun σ hσ => hbd σ hσ)
  set L := liminf exc (𝓝[>] 0) with hL
  have hL0 : 0 ≤ L := le_liminf_of_le b2.isCoboundedUnder_ge (hpos.mono fun σ hσ => exc_nonneg hσ)
  refine ⟨L, tendsto_order.2 ⟨fun b hb => eventually_lt_of_lt_liminf hb b1, fun b hb => ?_⟩⟩
  -- the accuracy
  set x := (b-L)/2 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (7*(L+x)/x)
  set Q := Q₀ + 2 with hQ
  have hQ2 : (Q₀:ℝ) ≤ Q := by rw [hQ]; push_cast; linarith
  have hQ1 : (2:ℝ) ≤ Q := by rw [hQ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q₀]
  have hQ0 : (0:ℝ) < Q := by linarith
  have h7 : (1+1/Q:ℝ)^(5/2:ℝ) ≤ 1 + 7/Q := by
    have h1 : (1:ℝ)/Q ≤ 1 := by rw [div_le_one hQ0]; linarith
    have h0 : (0:ℝ) < 1/Q := by positivity
    calc _ ≤ (1+1/Q:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (1+1/Q:ℝ)^3 := by norm_cast
      _ ≤ 1 + 7*(1/Q) := by
        nlinarith [mul_nonneg h0.le (sub_nonneg.2 h1),
          mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 h1)]
      _ = _ := by ring
  obtain ⟨σ₀, hσ₀, h⟩ := exc_step hG hK hbd (show 0 < x/4 by positivity) (Q := Q) (by omega)
  filter_upwards [hpos, hsmall σ₀ hσ₀] with σ hσ hσ1
  obtain ⟨σ₁, hσ₁, h1⟩ := h σ hσ hσ1
  have hfr : ∃ᶠ σ' in 𝓝[>] (0:ℝ), exc σ' < L + x/2 :=
    frequently_lt_of_liminf_lt b2.isCoboundedUnder_ge (by rw [← hL]; linarith)
  obtain ⟨σ', h2, h3, h4⟩ := (hfr.and_eventually (hpos.and (hsmall σ₁ hσ₁))).exists
  have h5 := h1 σ' h3 h4
  rw [div_lt_iff₀ hx0] at hQ₀
  have h6 := exc_nonneg h3
  calc exc σ ≤ (1+7/Q)*(L+x) := h5.trans
        (mul_le_mul h7 (by linarith) (by linarith) (by positivity))
    _ = L + x + 7*(L+x)/Q := by ring
    _ < L + x + x := by gcongr; rw [div_lt_iff₀ hQ0]; nlinarith
    _ = b := by rw [hx]; ring

/-- The limit from Lemma G. -/
theorem priceLaw_of_step (hG : LemG) : ∃ c, 0 < c ∧ PriceLaw c := by
  obtain ⟨c, hc⟩ := exc_tendsto hG
  suffices h : PriceLaw c from ⟨c, h.pos, h⟩
  have h1 : Tendsto (fun s : ℝ => s^(1/3:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuousAt_rpow_const 0 (1/3:ℝ) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.rpow_pos_of_pos hs _
  refine (hc.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have h2 : (s^(1/3:ℝ))^3 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have h3 := cube_pow (Real.rpow_pos_of_pos hs0 (1/3:ℝ))
  rw [h2] at h3
  rw [Function.comp_apply, exc, h2, ← h3, Real.rpow_neg hs0.le]
  ring

/-- **The price of a bin has an exact order**, given Lemmas A2, A3, C, F and a bound for the
constants. -/
theorem priceLaw_of (hA2 : LemA2) (hA3 : LemA3) (hC : LemC 4) {a : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : ∀ N p, 0 ≤ a N p ∧ a N p ≤ K) (hF : LemF a 4) : ∃ c, 0 < c ∧ PriceLaw c :=
  priceLaw_of_step (lemG_of hA2 hA3 hC ha hF)

end OracleCount.PriceLimit
