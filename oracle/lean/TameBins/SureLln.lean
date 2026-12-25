module

public import TameBins.SureLlnRows
public import TameBins.SureRates
public import TameBins.SureInterface
public import TameBins.ProfileLlnMain
import Mathlib.Tactic

/-!
# The law of large numbers in a window, almost surely

The statement of `ProfileLlnMain` with probabilities of failure `C / n ^ 2`, for windows with at least
`n ^ (5 / 8)` observations.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Bins sampleLaw tailLaw)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame num)
open TameBins.Sparse.Prob (pts Spread)
open TameBins.Profile TameBins.Profile.Lln

/-- The numbers of observations that enter, for large `n`. -/
theorem sizes_eventually (G L : ℕ) {m₀ : ℝ} (hm : 0 < m₀) : ∀ᶠ n : ℕ in atTop,
    ∀ N : ℝ, (n : ℝ) ^ (5 / 8 : ℝ) ≤ 2 * L * N → 0 ≤ N →
      √n * Real.log n * (2 * (3 / 2 * (reach n : ℝ) + 20) ^ 2) ≤ m₀ * N ∧
      √n * Real.log n * (2 * (3 / 2 * (reach n : ℝ) + 20)) ≤ m₀ * N ∧
      √n * Real.log n * 2 ≤ m₀ * N ∧
      √n * Real.log n * (2 * (2 * reach n + 2 * G + 5 : ℕ)) ≤ m₀ * N := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [log_pow_le 3 (show (0 : ℝ) < 1 / 8 by norm_num)
    (show 0 < m₀ / (2 * (L + 1)) / 20000 by positivity), hl.eventually_ge_atTop (G + 10),
    eventually_ge_atTop 1] with n h1 h2 h3 N hN hN0
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have h2 : (G : ℝ) + 10 ≤ Real.log n := h2
  have hG := G.cast_nonneg (α := ℝ)
  have hR := reach_le h3
  have hR0 := (reach n).cast_nonneg (α := ℝ)
  set l := Real.log n
  set r : ℝ := (reach n : ℝ)
  have hl1 : 10 ≤ l := by linarith
  have hs : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have key : √n * (20000 * l ^ 3) ≤ m₀ * N := by
    have h4 : 20000 * l ^ 3 ≤ m₀ / (2 * (L + 1)) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have : m₀ / (2 * (L + 1)) / 20000 * (n : ℝ) ^ (1 / 8 : ℝ) =
        m₀ / (2 * (L + 1)) * (n : ℝ) ^ (1 / 8 : ℝ) / 20000 := by ring
      rw [this, le_div_iff₀ (by norm_num)] at h1
      linarith
    calc √n * (20000 * l ^ 3) ≤ √n * (m₀ / (2 * (L + 1)) * (n : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
      _ = m₀ / (2 * (L + 1)) * (n : ℝ) ^ (5 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hn]; norm_num
      _ ≤ m₀ / (2 * (L + 1)) * (2 * (L + 1) * N) := by
          gcongr; nlinarith
      _ = _ := by field_simp
  have hc : 3 / 2 * r + 20 ≤ 100 * l := by linarith
  have hc0 : 0 ≤ 3 / 2 * r + 20 := by positivity
  have h1l : 1 ≤ l := by linarith
  have hp1 : l ≤ l ^ 3 := by nlinarith [mul_le_mul h1l h1l zero_le_one (by linarith)]
  have hp2 : l * l ≤ l ^ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ l) (by linarith : 0 ≤ l)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine le_trans ?_ key <;> rw [mul_assoc] <;>
    refine mul_le_mul_of_nonneg_left ?_ hs
  · calc l * (2 * (3 / 2 * r + 20) ^ 2) ≤ l * (2 * (100 * l) ^ 2) := by gcongr
      _ = _ := by ring
  · calc l * (2 * (3 / 2 * r + 20)) ≤ l * (2 * (100 * l)) := by gcongr
      _ ≤ _ := by nlinarith
  · linarith
  · push_cast
    calc l * (2 * (2 * r + 2 * G + 5)) ≤ l * (2 * (100 * l)) := by gcongr; linarith
      _ ≤ _ := by nlinarith

/-- The conditions for one half, for large `n`. -/
theorem half_bounds {ε M C ζ : ℝ} {n G H K W q i₀ i₁ : ℕ} {κ K₂ θ η b σ δ : ℝ}
    (hc : Consts ε M C ζ G H K W q κ K₂ θ η b σ δ) (hC : 0 < C) (hζ : ζ ≤ 1 / 4) (hi : i₀ < i₁)
    (hn : 4 ≤ n) (hre : q * q * W ≤ reach n)
    (hq : ((i₁ * (q * q * W) + 1 : ℕ) : ℝ) * (9 / 10) ^ reach n ≤ 1 / (n : ℝ) ^ 2) {m₀ N : ℝ}
    (hN : N = (Finset.Ico i₀ i₁).card) (hm : m₀ = min (K₂ / 2 * (2 * ((q * q * W : ℕ) : ℝ) ^ 2))
      (min (η / 2 * (q * q * W : ℕ)) (θ / 2)))
    (R1 : C * (2 / ((η / 2) ^ 2 * N)) ≤ 1 / 8)
    (hz : √n * Real.log n * (2 * (3 / 2 * (reach n : ℝ) + 20) ^ 2) ≤ m₀ * N ∧
      √n * Real.log n * (2 * (3 / 2 * (reach n : ℝ) + 20)) ≤ m₀ * N ∧
      √n * Real.log n * 2 ≤ m₀ * N ∧
      √n * Real.log n * (2 * (2 * reach n + 2 * G + 5 : ℕ)) ≤ m₀ * N) :
    HalfBounds n G H K W q i₀ i₁ (reach n) C (K₂ / 2) (θ / 2) (η / 2) δ
      (√n * Real.log n) (3 / 2 * reach n + 20) := by
  obtain ⟨hκ, hK₂, hθ, hη, hb, hσ, hδ⟩ := hc.pos
  obtain ⟨z1, z2, z3, z4⟩ := hz
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  have hm1 : m₀ ≤ K₂ / 2 * (2 * ((q * q * W : ℕ) : ℝ) ^ 2) := hm ▸ min_le_left _ _
  have hm2 : m₀ ≤ η / 2 * (q * q * W : ℕ) := hm ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m₀ ≤ θ / 2 := hm ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨by omega, hc.length, hi, by positivity, by positivity, by positivity, hδ.le,
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith)), hC⟩, hc.shape, by omega,
    hq.trans ?_, ?_, hc.watch, rfl, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · have h1 := hc.prob
    rw [← hN]
    have e1 : C * (1 / (K₂ / 2) + δ / (θ / 2) + 2 / ((η / 2) ^ 2 * N)) + δ / (θ / 2) =
        2 * (C * (1 / K₂ + δ / θ) + δ / θ) + C * (2 / ((η / 2) ^ 2 * N)) := by
      rw [show 1 / (K₂ / 2) = 2 * (1 / K₂) by field_simp, show δ / (θ / 2) = 2 * (δ / θ) by
        field_simp]
      ring
    rw [e1]; linarith
  · rw [← hN]; exact z1.trans ((mul_le_mul_of_nonneg_right hm1 hN0).trans_eq (by ring))
  · rw [← hN]; exact z2.trans ((mul_le_mul_of_nonneg_right hm2 hN0).trans_eq (by ring))
  · rw [← hN]; exact z3.trans (mul_le_mul_of_nonneg_right hm3 hN0)
  · rw [← hN]; exact z4.trans (mul_le_mul_of_nonneg_right hm3 hN0)

/-- The other probabilities, for large `n`. -/
theorem err_small {n : ℕ} (hn : 1 ≤ n)
    (h : Real.exp (-(2 * (n : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 / (n : ℝ) ^ 3) :
    2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * Real.exp (-2 * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
      4 * (1 / (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ n := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h2 : 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1) ≤ 4 * n := by linarith
  rw [show -2 * (n : ℝ) ^ (1 / 3 : ℝ) = -(2 * (n : ℝ) ^ (1 / 3 : ℝ)) by ring]
  refine (mul_le_mul h2 h (Real.exp_pos _).le (by positivity)).trans_eq ?_
  field_simp

theorem quiet_small {n i₁ L : ℕ} (hn : 4 ≤ n) (h : ((i₁ * L : ℕ) : ℝ) ≤ n / 2) :
    ((i₁ * L + 1 : ℕ) : ℝ) * (9 / 10) ^ reach n ≤ 1 / (n : ℝ) ^ 2 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((i₁ * L + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  refine (mul_le_mul h1 (reach_pow (by omega)) (by positivity) (by positivity)).trans_eq ?_
  field_simp

/-- **The good samples**: the bad ones have probability at most `40 / n ^ 2`. -/
theorem events_sure {f : ℝ → ℝ} {D : Set ℝ} {n G H K W q k i₀ i₁ : ℕ}
    {M z r₀ Y α β κ K₂ θ η δ C l c : ℝ} {r₁ : EReal} {lam : ℕ → ℝ} (hF : Frame f D n M z r₀ r₁ Y)
    (H0 : ∀ Q : (Fin i₁ → Set ℝ) → Prop,
      (sampleLaw n ((tailLaw f).map (place f n r₀))).real {Z | Q fun i => seen (pts Y Z)
        ((i * (q * q * W) : ℕ) : ℝ) (q * q * W : ℕ)} ≤
          C * (rows i₁).real {v | Q fun i => part (q * q * W) (v i)})
    (h : HalfBounds n G H K W q i₀ i₁ (reach n) C (K₂ / 2) (θ / 2) (η / 2) δ (√n * Real.log n) c)
    (hq : ((i₁ * (q * q * W) + 1 : ℕ) : ℝ) * (9 / 10) ^ reach n ≤ 1 / (n : ℝ) ^ 2)
    (hl : ∀ i, 0 < lam i)
    (hb : ∀ i, Greedy.gapLaw {w | BadRow G H K W q κ (lam i) (part (q * q * W) w)} ≤
      ENNReal.ofReal δ)
    (h0 : α ≤ ((i₀ * (q * q * W) : ℕ) : ℝ)) (h1 : ((i₁ * (q * q * W) : ℕ) : ℝ) < β)
    (hl1 : (((i₀ * (q * q * W) : ℕ) : ℝ) - α) + (β - ((i₁ * (q * q * W) : ℕ) : ℝ)) ≤ l)
    (hl2 : (Finset.Ico i₀ i₁).card * (((q + K) * W : ℕ) : ℝ) ≤ l)
    (hx1 : Real.exp (-((√n * Real.log n) ^ 2 / n)) ≤ 1 / (n : ℝ) ^ 2)
    (hx2 : Real.exp (-l) ≤ 1 / (n : ℝ) ^ 2)
    (hx3 : Real.exp (-(2 * (n : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 / (n : ℝ) ^ 3) :
    (samples f n).real {X | ¬(
      Inside G H K W q k i₀ i₁ κ K₂ θ η lam
        (fun i => seen (marks f r₀ r₁ X) ((i * (q * q * W) : ℕ) : ℝ) (q * q * W : ℕ)) ∧
      Outside G H K W q i₀ i₁ θ l α β (marks f r₀ r₁ X) ∧
      (∀ a b, a < b → |n * OracleCount.sampleMass X a b - (place f n r₀ b - place f n r₀ a)| ≤
        4 * (n : ℝ) ^ (2 / 3 : ℝ)) ∧ Function.Injective X)} ≤ 40 / (n : ℝ) ^ 2 := by
  have hf := hF.density
  have := hf.prob_samples n
  have := Sparse.Prob.map_prob hf n r₀
  have hspread := Sparse.Prob.spread hF
  have tr := Sparse.Prob.transfer_real hf n r₀
  let V (X : Fin n → ℝ) : Fin n → ℝ := fun i => place f n r₀ (X i)
  have p0 := (tr {Z | ¬Quiet Y G (reach n) (i₁ * (q * q * W)) Z}).trans
    ((quiet_fail hspread G _ _).trans hq)
  have p1 := (tr _).trans (inside_sure (k := k) (κ := κ) H0 hspread h hl hb)
  have p2 := (tr _).trans (outside_sure hspread h h0 h1 hl1 hl2)
  have p3 := (Sparse.Prob.err_fail hf hF.one_le r₀).trans (err_small hF.one_le hx3)
  have p4 := injective_fail hf n
  have hsum := add_le_add (add_le_add p0 (add_le_add p1 p2)) (add_le_add p3 p4.le)
  have e : 40 / (n : ℝ) ^ 2 = 40 * (1 / (n : ℝ) ^ 2) := by ring
  have e0 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  refine le_trans (measureReal_mono (s₂ := (_ ∪ (_ ∪ _)) ∪ (_ ∪ _)) ?_ (measure_ne_top _ _))
    (((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _))) (measureReal_union_le _ _))).trans
        (hsum.trans ?_))
  · intro X hX
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨⟨n0, n1, n2⟩, n3, n4⟩ := hno
    have hmarks : pts Y (V X) = marks f r₀ r₁ X := (Sparse.Prob.marks_eq hF X).symm
    have n0 : Quiet Y G (reach n) (i₁ * (q * q * W)) (V X) := not_not.1 n0
    have n1 := not_not.1 fun h => n1 ⟨n0, h⟩
    have n2 := not_not.1 fun h => n2 ⟨n0, h⟩
    simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at n1 n2
    have n1' : Inside G H K W q k i₀ i₁ κ K₂ θ η lam (row Y (q * q * W) (V X)) := n1
    have n2' : Outside G H K W q i₀ i₁ θ l α β (pts Y (V X)) := n2
    rw [hmarks] at n2'
    unfold row at n1'
    rw [hmarks] at n1'
    simp only [mem_ofPred_eq, not_not] at n3 n4
    exact hX ⟨n1', n2', n3, n4⟩
  · rw [e]; linarith

/-- The law of large numbers for one large `n`. -/
theorem core_step {f : ℝ → ℝ} {D : Set ℝ} {n G H K W q k : ℕ} {u₀ ε M C ζ κ K₂ θ η b σ δ ω R₀ z
    r₀ Y α β : ℝ} {r₁ : EReal} (hc : Consts ε M C ζ G H K W q κ K₂ θ η b σ δ) (hε : 0 < ε)
    (hεM : ε ≤ M) (hC : 0 < C) (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hs : Sizes M 20 u₀ G)
    (hrows : ∀ (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (Y : ℝ) (m L : ℕ), Spread ν n Y →
      0 < m → 0 < L → ((m * L : ℕ) : ℝ) < Y → ((m * L : ℕ) : ℝ) ≤ n / 2 →
      ∀ Q : (Fin m → Set ℝ) → Prop, (sampleLaw n ν).real {Z | Q fun i =>
        seen (pts Y Z) ((i * L : ℕ) : ℝ) L} ≤ C * (rows m).real {v | Q fun i => part L (v i)})
    (hω0 : 0 < ω) (hωκ : (q * q * W : ℕ) * ω / ε ^ 2 + ω / ε ≤ κ)
    (hcont : ∀ u ∈ Icc ε M, ∀ v ∈ Icc ε M, Dist.dist u v ≤ ω →
      Dist.dist (Profile.Lln.rate G (q * W) (q * q * W) k u)
        (Profile.Lln.rate G (q * W) (q * q * W) k v) < ζ / 8)
    (hR₀ : ∀ N : ℝ, R₀ ≤ N → C * (2 / ((η / 2) ^ 2 * N)) ≤ 1 / 8 ∧ 16 / ζ ≤ N ∧ 2 / σ ≤ N)
    (hF : Frame f D n M z r₀ r₁ Y) (hα : 0 < α) (hβY : β < Y)
    (ha : AntitoneOn f (seg r₀ r₁)) (hst : 24 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ α)
    (hlow : ∀ x ∈ between f n r₀ r₁ α β, ε ≤ strength f n z x)
    (hslow : ∀ x ∈ between f n r₀ r₁ α β, ∀ x' ∈ between f n r₀ r₁ α β,
      |place f n r₀ x - place f n r₀ x'| ≤ (q * q * W : ℕ) →
        |strength f n z x - strength f n z x'| ≤ ω)
    (hlong : (q * q * W : ℕ) * (max R₀ 1 + 2) ≤ β - α) (hroom : β + 3 * M * Real.log n ≤ Y)
    (hhalf : β + 0 * Real.log n ≤ n / 2)
    (hrd : Ready M n (3 * M * Real.log n) (12 * (n : ℝ) ^ (2 / 3 : ℝ)))
    (hpw : (n : ℝ) ^ (5 / 8 : ℝ) ≤ β - α) {m₀ : ℝ}
    (hm₀ : m₀ = min (K₂ / 2 * (2 * ((q * q * W : ℕ) : ℝ) ^ 2))
      (min (η / 2 * (q * q * W : ℕ)) (θ / 2)))
    (hsz : ∀ N : ℝ, (n : ℝ) ^ (5 / 8 : ℝ) ≤ 2 * (q * q * W : ℕ) * N → 0 ≤ N →
      √n * Real.log n * (2 * (3 / 2 * (reach n : ℝ) + 20) ^ 2) ≤ m₀ * N ∧
      √n * Real.log n * (2 * (3 / 2 * (reach n : ℝ) + 20)) ≤ m₀ * N ∧
      √n * Real.log n * 2 ≤ m₀ * N ∧
      √n * Real.log n * (2 * (2 * reach n + 2 * G + 5 : ℕ)) ≤ m₀ * N)
    (hx1 : Real.exp (-((√n * Real.log n) ^ 2 / n)) ≤ 1 / (n : ℝ) ^ 2)
    (hx2 : Real.exp (-(σ / 2 * (n : ℝ) ^ (5 / 8 : ℝ))) ≤ 1 / (n : ℝ) ^ 2)
    (hx3 : Real.exp (-(2 * (n : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 / (n : ℝ) ^ 3)
    (hre : q * q * W ≤ reach n) (hn4 : 4 ≤ n) :
    (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      |(tallyAt f r₀ r₁ (Ioo α β) X P k : ℝ) -
        total (Profile.Lln.rate G (q * W) (q * q * W) k) f n z r₀ r₁ α β| ≤ ζ * (β - α) ∧
      1 / (4 * (q * q * W : ℕ)) * (β - α) ≤ tallyAt f r₀ r₁ (Ioo α β) X P 0} ≤
        40 / (n : ℝ) ^ 2 := by
  have hM : 0 < M := hε.trans_le hεM
  obtain ⟨hκ, hK₂, hθ, hη, hb, hσ, hδ⟩ := hc.pos
  have hL0 : (0 : ℝ) < (q * q * W : ℕ) := by exact_mod_cast hc.length
  obtain ⟨i₀, i₁, g1, g2, g3, g4, g5, g6, g7⟩ := grid hc.length hα.le (le_max_right _ _) hlong
  set N : ℝ := ((Finset.Ico i₀ i₁).card : ℝ) with hN
  obtain ⟨R1, R3, R4⟩ := hR₀ N ((le_max_left _ _).trans g7)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans g7
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hf := hF.density
  have := hf.prob_samples n
  have := Sparse.Prob.map_prob hf n r₀
  have hspread := Sparse.Prob.spread hF
  set ν := (tailLaw f).map (place f n r₀)
  set L := q * q * W
  obtain ⟨lam, hlam, hnear⟩ := exists_lam (k := k) (G := G) (s := q * W) hF hM hεM hα hβY g2 g3
    hlow (fun x hx x' hx' h => hslow x hx x' hx' h) fun u hu v hv h =>
      hcont u hu v hv h
  have hpN : (n : ℝ) ^ (5 / 8 : ℝ) ≤ 2 * L * N := by
    rcases le_or_gt 2 N with h2 | h2
    · refine hpw.trans (g6.trans ?_)
      have := mul_le_mul_of_nonneg_left h2 hL0.le
      linarith
    · exfalso
      have h3 : (2 : ℝ) ≤ 16 / ζ := by
        rw [le_div_iff₀ hζ]; linarith [hζ4]
      linarith
  have hN0 : 0 ≤ N := by linarith
  have hiL : ((i₁ * L : ℕ) : ℝ) ≤ n / 2 := by linarith
  have hq := quiet_small hn4 hiL
  have hhb := half_bounds hc hC hζ4 g1 hn4 hre hq hN hm₀ R1 (hsz N hpN hN0)
  have hend : (((i₀ * L : ℕ) : ℝ) - α) + (β - ((i₁ * L : ℕ) : ℝ)) ≤ σ * (L * N) := by
    refine g4.trans ?_
    rw [div_le_iff₀ hσ] at R4
    exact ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left R4 hL0.le)).trans_eq (by ring)
  have hend' : (((i₀ * L : ℕ) : ℝ) - α) + (β - ((i₁ * L : ℕ) : ℝ)) ≤ ζ / 8 * (L * N) := by
    refine g4.trans ?_
    rw [div_le_iff₀ hζ] at R3
    have := mul_le_mul_of_nonneg_left R3 (show 0 ≤ (L : ℝ) / 8 by positivity)
    exact (show 2 * (L : ℝ) = L / 8 * 16 by ring).trans_le (this.trans_eq (by ring))
  have x2 : Real.exp (-(σ * (L * N))) ≤ 1 / (n : ℝ) ^ 2 := by
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans hx2
    exact (mul_le_mul_of_nonneg_left hpN (by positivity)).trans_eq (by ring)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (events_sure (k := k) (κ := κ) hF
    (hrows n ν Y i₁ L hspread (by omega) hc.length (by linarith) (by linarith)) hhb hq
    (fun i => hε.trans_le (hlam i).1) (fun i => hc.row _ (hlam i)) g2 g3 hend
    ((mul_le_mul_of_nonneg_left hc.edge (Nat.cast_nonneg _)).trans_eq (by ring)) hx1 x2 hx3)
  rintro X hX ⟨n1, n2, n3, n4⟩
  obtain ⟨τ, hτ, H'⟩ := one_sample hc hε hM hs hF ha hrd (by linarith) (by linarith) g1.le g2 g3
    hend' hlam hω0.le hωκ hlow hnear n4 (fun a b hab => (n3 a b hab).trans (by linarith)) n1 n2
  refine hX ⟨τ, hτ, fun P hP => ?_⟩
  obtain ⟨h1, h2⟩ := H' P hP
  constructor
  · refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left g5 hζ.le
    have h4 : 0 ≤ ζ * ((L : ℝ) * N) := by positivity
    linarith
  · refine le_trans ?_ h2
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hN1 hL0.le
    linarith

/-- **The law of large numbers**, with an error, and many bins, off a very rare event. -/
theorem core {ε M ζ : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) (hζ : 0 < ζ) : ∃ G s L : ℕ, 0 < L ∧
    ∀ f D z r₀ r₁ Y α β, Window f D ε M z r₀ r₁ Y α β →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (5 / 8 : ℝ) ≤ β n - α n) → ∀ k,
      AllBut f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
        |(tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
          total (Profile.Lln.rate G s L k) f n z (r₀ n) (r₁ n) (α n) (β n)| ≤ ζ * (β n - α n) ∧
        1 / (4 * L) * (β n - α n) ≤ tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P 0 := by
  have hM : 0 < M := hε.trans_le hεM
  obtain ⟨C, hC, hrows⟩ := to_rows
  obtain ⟨u₀, G, hs⟩ := exists_sizes M hM 20 (by norm_num)
  set ζ' := min ζ (1 / 4) with hζ'
  have hζ0 : 0 < ζ' := by positivity
  obtain ⟨H, K, W, q, κ, K₂, θ, η, b, σ, δ, hc⟩ := exists_consts hε hεM hC hζ0 G
  refine ⟨G, q * W, q * q * W, hc.length, fun f D z r₀ r₁ Y α β hw hpow k => ?_⟩
  obtain ⟨hκ, hK₂, hθ, hη, hb, hσ, hδ⟩ := hc.pos
  have hL0 : (0 : ℝ) < (q * q * W : ℕ) := by exact_mod_cast hc.length
  obtain ⟨ω₁, hω₁, hcont⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (rate_cont (G := G) (s := q * W) hε hεM hc.length k)) (ζ' / 8) (by positivity)
  set c₁ : ℝ := (q * q * W : ℕ) / ε ^ 2 + 1 / ε with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set ω := min (ω₁ / 2) (κ / c₁) with hω
  have hω0 : 0 < ω := by positivity
  have hωκ : (q * q * W : ℕ) * ω / ε ^ 2 + ω / ε ≤ κ := by
    have : ω * c₁ ≤ κ := (le_div_iff₀ hc₁0).1 (min_le_right _ _)
    refine le_trans (le_of_eq ?_) this
    rw [hc₁]; ring
  have t1 : Tendsto (fun N : ℝ => C * (2 / ((η / 2) ^ 2 * N))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (show 0 < (η / 2) ^ 2 by positivity))).const_mul C
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((t1.eventually_le_const (show (0 : ℝ) < 1 / 8 by
    norm_num)).and ((eventually_ge_atTop (16 / ζ')).and (eventually_ge_atTop (2 / σ))))
  set m₀ := min (K₂ / 2 * (2 * ((q * q * W : ℕ) : ℝ) ^ 2)) (min (η / 2 * (q * q * W : ℕ)) (θ / 2))
  have hm₀ : 0 < m₀ := by positivity
  refine AllBut.of_bound (summable_sq 40) ?_
  filter_upwards [Assembly.window_order hw, hw.anti, hw.start, hw.low, hw.slow _ ω hL0 hω0,
    hw.long.eventually_ge_atTop ((q * q * W : ℕ) * (max R₀ 1 + 2)), hw.room (3 * M), hw.half 0,
    ready hM, hpow, sizes_eventually G (q * q * W) hm₀, exp_log_sq 2,
    exp_pow_le 2 (show (0 : ℝ) < 5 / 8 by norm_num) (show 0 < σ / 2 by positivity),
    exp_pow_le 3 (show (0 : ℝ) < 1 / 3 by norm_num) two_pos,
    reach_top.eventually_ge_atTop (q * q * W), eventually_ge_atTop 4]
    with n ⟨hF, hα, hαβ, hβY⟩ ha hst hlow hslow hlong hroom hhalf hrd hpw hsz hx1 hx2 hx3 hre hn4
  have h := core_step (k := k) hc hε hεM hC hζ0 (min_le_right _ _) hs hrows hω0 hωκ
    (fun u hu v hv h => hcont u hu v hv (h.trans_lt ((min_le_left _ _).trans_lt (by linarith))))
    hR₀ hF hα hβY ha hst hlow hslow hlong hroom hhalf hrd hpw rfl hsz hx1 hx2 hx3 hre hn4
  have := hF.density.prob_samples n
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  rintro X hX ⟨τ, hτ, h⟩
  exact hX ⟨τ, hτ, fun P hP => ⟨(h P hP).1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (by linarith)), (h P hP).2⟩⟩

end TameBins.Sure
