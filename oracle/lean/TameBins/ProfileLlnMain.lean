module

public import TameBins.ProfileLlnNear
import Mathlib.Tactic

/-!
# The law of large numbers for the contents of the bins

`error_law_goal` and `many_goal`. Both follow from `core`: off one event with a small probability,
the counts of all near fits are close to the integral of `rate`, and there are many bins.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
namespace Lln
open OracleCount
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame num)
open TameBins.Sparse.Prob (pts)

/-- The stretches between `α` and `β`. -/
theorem grid {L : ℕ} (hL : 0 < L) {α β R : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R)
    (h : L * (R + 2) ≤ β - α) : ∃ i₀ i₁ : ℕ, i₀ < i₁ ∧ α ≤ ((i₀ * L : ℕ) : ℝ) ∧
      ((i₁ * L : ℕ) : ℝ) < β ∧ ((i₀ * L : ℕ) - α) + (β - (i₁ * L : ℕ)) ≤ 2 * L ∧
      L * ((Finset.Ico i₀ i₁).card : ℝ) ≤ β - α ∧ β - α ≤ L * ((Finset.Ico i₀ i₁).card + 2 : ℝ) ∧
      R ≤ (Finset.Ico i₀ i₁).card := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hβ : 0 < β := by nlinarith
  obtain ⟨j, hj⟩ : ∃ j, ⌈β / L⌉₊ = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (div_pos hβ hL0)).ne'
  have a1 := Nat.le_ceil (α / L)
  have a2 := Nat.ceil_lt_add_one (div_nonneg hα hL0.le)
  have b1 := Nat.le_ceil (β / L)
  have b2 := Nat.ceil_lt_add_one (div_nonneg hβ.le hL0.le)
  set i₀ := ⌈α / L⌉₊
  rw [hj] at b1 b2
  push_cast at b1 b2
  rw [div_le_iff₀ hL0] at a1 b1
  have a3 : (i₀ : ℝ) * L < α + L := by
    have := mul_lt_mul_of_pos_right a2 hL0
    rwa [add_mul, div_mul_cancel₀ _ hL0.ne', one_mul] at this
  have b3 : (j : ℝ) * L < β := by
    have := mul_lt_mul_of_pos_right (lt_of_add_lt_add_right b2) hL0
    rwa [div_mul_cancel₀ _ hL0.ne'] at this
  have hlt : i₀ < j := by
    have : (i₀ : ℝ) * L < j * L := by nlinarith
    exact_mod_cast lt_of_mul_lt_mul_right this hL0.le
  have hc : ((Finset.Ico i₀ j).card : ℝ) = j - i₀ := by rw [Nat.card_Ico, Nat.cast_sub hlt.le]
  refine ⟨i₀, j, hlt, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, ?_,
    ?_, ?_⟩ <;> rw [hc]
  · linarith
  · linarith
  · have : (L : ℝ) * R ≤ L * (j - i₀) := by linarith
    exact le_of_mul_le_mul_left this hL0

theorem injective_fail {f : ℝ → ℝ} (hf : Density f) (n : ℕ) :
    (samples f n).real {X | ¬Function.Injective X} = 0 := by
  have := hf.prob
  have : NullSingletonClass (law f) := by unfold law; infer_instance
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  exact .inl (ae_iff.1 (pi_ae_injective (μ := law f) n))

/-- The parameter of the model in each stretch. -/
theorem exists_lam {f : ℝ → ℝ} {D : Set ℝ} {n G s L k i₀ i₁ : ℕ} {ε M z r₀ Y α β ω ζ : ℝ}
    {r₁ : EReal} (hF : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) (hεM : ε ≤ M) (hα : 0 < α)
    (hβY : β < Y) (g2 : α ≤ ((i₀ * L : ℕ) : ℝ)) (g3 : ((i₁ * L : ℕ) : ℝ) < β)
    (hlow : ∀ x ∈ between f n r₀ r₁ α β, ε ≤ strength f n z x)
    (hslow : ∀ x ∈ between f n r₀ r₁ α β, ∀ x' ∈ between f n r₀ r₁ α β,
      |place f n r₀ x - place f n r₀ x'| ≤ L → |strength f n z x - strength f n z x'| ≤ ω)
    (hcont : ∀ u ∈ Icc ε M, ∀ v ∈ Icc ε M, dist u v ≤ ω →
      dist (rate G s L k u) (rate G s L k v) < ζ) :
    ∃ lam : ℕ → ℝ, (∀ i, lam i ∈ Icc ε M) ∧ ∀ i ∈ Finset.Ico i₀ i₁, ∀ x,
      place f n r₀ x ∈ stretch L i → |strength f n z x - lam i| ≤ ω ∧
        |rate G s L k (strength f n z x) - rate G s L k (lam i)| ≤ ζ := by
  obtain ⟨S, hS⟩ := exists_inverse hF hM
  have hbe := Assembly.between_eq hF hα.le hβY.le
  have key : ∀ i, ∃ l ∈ Icc ε M, i ∈ Finset.Ico i₀ i₁ → ∀ x, place f n r₀ x ∈ stretch L i →
      strength f n z x ∈ Icc ε M ∧ |strength f n z x - l| ≤ ω := by
    intro i
    by_cases hi : i ∈ Finset.Ico i₀ i₁
    swap
    · exact ⟨M, ⟨hεM, le_rfl⟩, fun h => absurd h hi⟩
    rcases Nat.eq_zero_or_pos L with hL | hL
    · refine ⟨M, ⟨hεM, le_rfl⟩, fun _ x hx => ?_⟩
      rw [stretch, hL, Nat.cast_zero, add_zero, Ioc_self] at hx
      exact absurd hx (notMem_empty _)
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hsub : stretch L i ⊆ Ioo α β := fun x hx => by
      obtain ⟨g1, g2⟩ := Finset.mem_Ico.1 hi
      have a1 : ((i₀ * L : ℕ) : ℝ) ≤ ((i * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right _ g1
      have a2 : (((i + 1) * L : ℕ) : ℝ) ≤ ((i₁ * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right _ g2
      rw [add_mul, one_mul, Nat.cast_add] at a2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have m1 : ((i * L : ℕ) : ℝ) + L ∈ stretch L i := ⟨by linarith, le_rfl⟩
    have m2 := hsub m1
    have m3 : place f n r₀ (S (((i * L : ℕ) : ℝ) + L)) = ((i * L : ℕ) : ℝ) + L :=
      hS _ ⟨hα.trans m2.1, m2.2.trans hβY⟩
    have m4 : S (((i * L : ℕ) : ℝ) + L) ∈ between f n r₀ r₁ α β := by
      rw [hbe, mem_preimage, m3]; exact m2
    refine ⟨_, ⟨hlow _ m4, hF.small _ m4.1⟩, fun _ x hx => ?_⟩
    have m5 : x ∈ between f n r₀ r₁ α β := by rw [hbe]; exact hsub hx
    refine ⟨⟨hlow x m5, hF.small x m5.1⟩, hslow x m5 _ m4 ?_⟩
    rw [m3, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  choose lam h1 h2 using key
  refine ⟨lam, h1, fun i hi x hx => ?_⟩
  obtain ⟨h3, h4⟩ := h2 i hi x hx
  exact ⟨h4, (hcont _ h3 _ (h1 i) h4).le⟩

/-- **The law of large numbers**, with an error, and many bins, off one event. -/
theorem core {ε M ζ : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) (hζ : 0 < ζ) : ∃ G s L : ℕ, 0 < L ∧
    ∀ f D z r₀ r₁ Y α β, Window f D ε M z r₀ r₁ Y α β → ∀ k, ∀ᶠ n in atTop,
      (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
        |(tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
          total (rate G s L k) f n z (r₀ n) (r₁ n) (α n) (β n)| ≤ ζ * (β n - α n) ∧
        1 / (4 * L) * (β n - α n) ≤ tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P 0} ≤ ζ := by
  have hM : 0 < M := hε.trans_le hεM
  obtain ⟨C, hC, hrows⟩ := to_rows
  obtain ⟨u₀, G, hs⟩ := exists_sizes M hM 20 (by norm_num)
  obtain ⟨H, K, W, q, κ, K₂, θ, η, b, σ, δ, hc⟩ := exists_consts hε hεM hC hζ G
  refine ⟨G, q * W, q * q * W, hc.length, fun f D z r₀ r₁ Y α β hw k => ?_⟩
  obtain ⟨hκ, hK₂, hθ, hη, hb, hσ, hδ⟩ := hc.pos
  have hL0 : (0 : ℝ) < (q * q * W : ℕ) := by exact_mod_cast hc.length
  -- how close the values of the strength must be
  obtain ⟨ω₁, hω₁, hcont⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (rate_cont (G := G) (s := q * W) hε hεM hc.length k)) (ζ / 8) (by positivity)
  set c₁ : ℝ := (q * q * W : ℕ) / ε ^ 2 + 1 / ε with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set ω := min (ω₁ / 2) (κ / c₁) with hω
  have hω0 : 0 < ω := by positivity
  have hωκ : (q * q * W : ℕ) * ω / ε ^ 2 + ω / ε ≤ κ := by
    have : ω * c₁ ≤ κ := (le_div_iff₀ hc₁0).1 (min_le_right _ _)
    refine le_trans (le_of_eq ?_) this
    rw [hc₁]; ring
  -- how many stretches are needed
  have t1 : Tendsto (fun N : ℝ => C * (2 / (η ^ 2 * N))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (show 0 < η ^ 2 by positivity))).const_mul C
  have t2 : Tendsto (fun N : ℝ => 3 * Real.exp (-(σ * ((q * q * W : ℕ) * N)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_id.const_mul_atTop
      hL0).const_mul_atTop hσ)).const_mul 3
  obtain ⟨R, hR⟩ := eventually_atTop.1 (((t1.eventually_le_const (show 0 < ζ / 8 by positivity)).and
    (t2.eventually_le_const (show 0 < ζ / 8 by positivity))).and
      ((eventually_ge_atTop (16 / ζ)).and (eventually_ge_atTop (2 / σ))))
  filter_upwards [Assembly.window_order hw, hw.anti, hw.start, hw.low, hw.slow _ ω hL0 hω0,
    hw.long.eventually_ge_atTop ((q * q * W : ℕ) * (max R 1 + 2)), hw.room (3 * M), hw.half 0,
    ready hM, Sparse.Prob.err_tendsto.eventually_le_const (show 0 < ζ / 8 by positivity)]
    with n ⟨hF, hα, hαβ, hβY⟩ ha hst hlow hslow hlong hroom hhalf hrd herr
  obtain ⟨i₀, i₁, g1, g2, g3, g4, g5, g6, g7⟩ := grid hc.length hα.le (le_max_right _ _) hlong
  set N : ℝ := ((Finset.Ico i₀ i₁).card : ℝ) with hN
  obtain ⟨⟨R1, R2⟩, R3, R4⟩ := hR N ((le_max_left _ _).trans g7)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans g7
  have hf := hF.density
  have := hf.prob_samples n
  have := Sparse.Prob.map_prob hf n (r₀ n)
  have hspread := Sparse.Prob.spread hF
  set ν := (tailLaw f).map (place f n (r₀ n))
  set L := q * q * W
  obtain ⟨lam, hlam, hnear⟩ := exists_lam (k := k) (G := G) (s := q * W) hF hM hεM hα hβY g2 g3
    hlow (fun x hx x' hx' h => hslow x hx x' hx' h) fun u hu v hv h =>
      hcont u hu v hv (h.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  -- the events
  let V (X : Fin n → ℝ) : Fin n → ℝ := fun i => place f n (r₀ n) (X i)
  let E₁ : Set (Fin n → ℝ) := {Z | ¬∀ y : ℕ → Set ℝ, (∀ i : Fin i₁, y i =
    seen (pts (Y n) Z) ((i * L : ℕ) : ℝ) L) → Inside G H K W q k i₀ i₁ κ K₂ θ η lam y}
  let E₂ : Set (Fin n → ℝ) := {Z | ¬Outside G H K W q i₀ i₁ θ (σ * (L * N)) (α n) (β n)
    (pts (Y n) Z)}
  have p1 : (sampleLaw n ν).real E₁ ≤ C * (1 / K₂ + δ / θ + 2 / (η ^ 2 * N)) :=
    (hrows n ν (Y n) i₁ L hspread (by omega) hc.length (by linarith) (by linarith)
      fun x => ¬∀ y : ℕ → Set ℝ, (∀ i : Fin i₁, y i = x i) →
        Inside G H K W q k i₀ i₁ κ K₂ θ η lam y).trans
      (mul_le_mul_of_nonneg_left (inside_rows hc.length g1 hK₂ hθ hη hδ.le
        (fun i => hε.trans_le (hlam i).1) fun i => hc.row _ (hlam i)) hC.le)
  have hend : (((i₀ * L : ℕ) : ℝ) - α n) + (β n - ((i₁ * L : ℕ) : ℝ)) ≤ σ * (L * N) := by
    refine g4.trans ?_
    rw [div_le_iff₀ hσ] at R4
    nlinarith
  have hend' : (((i₀ * L : ℕ) : ℝ) - α n) + (β n - ((i₁ * L : ℕ) : ℝ)) ≤ ζ / 8 * (L * N) := by
    refine g4.trans ?_
    rw [div_le_iff₀ hζ] at R3
    nlinarith
  have p2 : (sampleLaw n ν).real E₂ ≤ δ / θ + 3 * Real.exp (-(σ * (L * N))) :=
    outside_fail (by have := hF.one_le; omega) hspread g1 hδ.le hθ hc.watch g2 g3 hend (by
      refine (mul_le_mul_of_nonneg_left hc.edge (Nat.cast_nonneg _)).trans_eq ?_
      ring)
  have p3 := Sparse.Prob.err_fail hf hF.one_le (r₀ n)
  have p4 := injective_fail hf n
  have hsum : C * (1 / K₂ + δ / θ + 2 / (η ^ 2 * N)) + (δ / θ + 3 * Real.exp (-(σ * (L * N)))) +
      (ζ / 8 + 0) ≤ ζ := by
    have := hc.prob
    rw [mul_add]; linarith
  refine le_trans (measureReal_mono (s₂ := ({X | V X ∈ E₁} ∪ {X | V X ∈ E₂}) ∪ (_ ∪ _)) ?_
    (measure_ne_top _ _)) (((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add
        ((Sparse.Prob.transfer_real hf n (r₀ n) E₁).trans p1)
        ((Sparse.Prob.transfer_real hf n (r₀ n) E₂).trans p2)))
      ((measureReal_union_le _ _).trans (add_le_add (p3.trans herr) p4.le)))).trans hsum)
  intro X hX
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_not, E₁, E₂] at hno
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hno
  have hmarks : pts (Y n) (V X) = marks f (r₀ n) (r₁ n) X := (Sparse.Prob.marks_eq hF X).symm
  rw [hmarks] at n1 n2
  obtain ⟨τ, hτ, H'⟩ := one_sample hc hε hM hs hF ha hrd (by linarith) (by linarith) g1.le g2 g3
    hend' hlam hω0.le hωκ hlow hnear n4 (fun a b hab => (n3 a b hab).trans (by linarith))
    (n1 _ fun i => rfl) n2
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

end Lln

/-- **Proposition 11.** -/
theorem error_law_goal : ErrorLawGoal := by
  intro ε M η hε hεM hη
  obtain ⟨G, s, L, hL, H⟩ := Lln.core hε hεM hη
  refine ⟨Lln.rate G s L, fun k => Lln.rate_cont hε hεM hL k,
    fun k lam hl => Lln.rate_mem (hε.trans_le hl.1) hL k,
    fun K lam hl => Lln.rate_sum (hε.trans_le hl.1) hL K, fun f D z r₀ r₁ Y α β hw k => ?_⟩
  filter_upwards [H f D z r₀ r₁ Y α β hw k, hw.frame] with n hn hF
  have := hF.density.prob_samples n
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  rintro X (hX : ¬_) ⟨τ, hτ, h⟩
  exact hX ⟨τ, hτ, fun P hP => (h P hP).1⟩

/-- **Lemma 11a.** -/
theorem many_goal : ManyGoal := by
  intro ε M hε hεM
  obtain ⟨G, s, L, hL, H⟩ := Lln.core hε hεM (one_half_pos (α := ℝ))
  refine ⟨1 / (4 * L), by positivity, fun f D z r₀ r₁ Y α β hw => ?_⟩
  filter_upwards [H f D z r₀ r₁ Y α β hw 0, hw.frame] with n hn hF
  have := hF.density.prob_samples n
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  rintro X (hX : ¬_) ⟨τ, hτ, h⟩
  exact hX ⟨τ, hτ, fun P hP => (h P hP).2⟩

end TameBins.Profile
