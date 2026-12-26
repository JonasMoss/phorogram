module

public import JumpRisk.Oracle.Compare
public import JumpRisk.Oracle.Window
public import JumpRisk.Oracle.Average
public import SharpRisk.LowerBound

/-! # The sum over the good blocks

A block is good if f is close to a line with a bounded slope there. The comparison of every
partition with mesh partitions is summed over the good blocks. The other blocks are dropped, since
losses are not negative. So nothing is needed about blocks with jumps or steep parts.

The loss may be any function o of a sample X, if the moved sample g(X) has the law of a sample on
[0,1]. For [0,1] the map g is the identity. For the line, o is the oracle loss on the line, and only
the blocks J with Q N J, those of a window, are compared. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f : ℝ → ℝ} {M S R θ ε η : ℝ} {n N T k : ℕ} {Q : ℕ → ℕ → Prop}
  {μ : ∀ n : ℕ, Measure (Fin n → ℝ)} {g : ∀ n : ℕ, (Fin n → ℝ) → Fin n → ℝ}
  {o : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

theorem goodErr_nonneg (hε : 0 < ε) (hη : 0 < η) : 0 ≤ goodErr T R θ ε η := by
  unfold goodErr; positivity

/-- The sum of the comparisons. The optimum in block J is V J, the loss of the partition is I J. -/
theorem good_sum {p : ℕ → Prop} {V I ω ρ : ℕ → ℝ} {L : ℝ} (hN : 0 < N) (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hη : 0 < η) (hω : ∀ J < N, 0 ≤ ω J) (hρ : ∀ J < N, 0 ≤ ρ J)
    (hI : ∀ J, 0 ≤ I J) (hL : ∑ J ∈ Finset.range N, I J ≤ L)
    (hc : ∀ J < N, p J → V J ≤ (1+ε)^2*(1+3*ε)*(n*I J) + 4*(8*T/(ε*η^2))*ω J + 4*ρ J +
      goodErr T R θ ε η * (n/(N:ℝ)^3)) :
    ∑ J ∈ Finset.range N, (if p J then V J else 0) ≤
      (1+8*ε) * (n*L) + 4*(8*T/(ε*η^2)) * (∑ J ∈ Finset.range N, ω J) +
        4 * (∑ J ∈ Finset.range N, ρ J) + goodErr T R θ ε η * n/(N:ℝ)^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hE := goodErr_nonneg (T := T) (R := R) (θ := θ) hε hη
  have h1 : ∀ J ∈ Finset.range N, (if p J then V J else 0) ≤ (1+8*ε)*(n*I J) +
      4*(8*T/(ε*η^2))*ω J + 4*ρ J + goodErr T R θ ε η * (n/(N:ℝ)^3) := fun J hJ => by
    have hJ := Finset.mem_range.mp hJ
    have h0 := hω J hJ
    have h0' := hρ J hJ
    have h2 : 0 ≤ n*I J := mul_nonneg (Nat.cast_nonneg _) (hI J)
    split_ifs with hp
    · have h3 : (1+ε)^2*(1+3*ε) ≤ 1+8*ε := by nlinarith [mul_pos hε hε]
      linarith [hc J hJ hp, mul_le_mul_of_nonneg_right h3 h2]
    · positivity
  refine (Finset.sum_le_sum h1).trans ?_
  have h5 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (1+8*ε)*(n:ℝ))
  have h6 : (N:ℝ)*(goodErr T R θ ε η * (n/(N:ℝ)^3)) = goodErr T R θ ε η * n/(N:ℝ)^2 := by
    field_simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  linarith

theorem le_mul_iInf {ι : Type*} [Nonempty ι] {ℓ : ι → ℝ} {a b c : ℝ} (hb : 0 < b)
    (h : ∀ i, a ≤ b * ℓ i + c) : a ≤ b * (⨅ i, ℓ i) + c := by
  have h1 : (a-c)/b ≤ ⨅ i, ℓ i := le_ciInf fun i => by
    rw [div_le_iff₀ hb]; linarith [h i]
  rw [div_le_iff₀ hb] at h1
  linarith

/-- The mean of a function of a moved sample. -/
theorem preserve_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} {g : A → B} (hg : MeasurePreserving g μ ν) {G : B → ℝ} (hG : Integrable G ν) :
    ∫ x, G (g x) ∂μ = ∫ y, G y ∂ν := by
  rw [← hg.map_eq, integral_map hg.measurable.aemeasurable]
  rw [hg.map_eq]; exact hG.aestronglyMeasurable

/-- A block that is compared and on which f is close to a line. -/
def GoodBlock (f : ℝ → ℝ) (Q : ℕ → ℕ → Prop) (R θ : ℝ) (N J : ℕ) : Prop :=
  Q N J ∧ NearLine f N J R θ

/-- The loss o is at least the sum of the mesh optima over the good blocks, up to the errors. -/
structure Compared (f : ℝ → ℝ) (Q : ℕ → ℕ → Prop) (μ : ∀ n : ℕ, Measure (Fin n → ℝ))
    (g : ∀ n : ℕ, (Fin n → ℝ) → Fin n → ℝ) (o : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (S : ℝ) : Prop where
  law : ∀ n, MeasurePreserving (g n) (μ n) (iidLaw (densLaw f) n)
  int : ∀ n, 1 ≤ n → Integrable (o n) (μ n)
  le : ∀ (n N T k : ℕ) (R θ ε η : ℝ), 0 < n → 5 ≤ T → 0 < k → 2 ≤ N → 0 ≤ θ → 3*(S+θ) < N →
    0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 → 1 ≤ ε*η*k → ∀ᵐ X ∂μ n, ∀ ω ρ : ℕ → ℝ,
      (∀ J < N, 0 ≤ ω J) → (∀ J < N, 0 ≤ ρ J) →
      (∀ J < N, BlockBounds f (g n X) N T k J (ω J) (ρ J)) →
      ∑ J ∈ Finset.range N, (if GoodBlock f Q R θ N J then
          blockOpt f (g n X) N (T*k) J else 0) ≤
        (1+8*ε) * (n * o n X) + 4*(8*T/(ε*η^2)) * (∑ J ∈ Finset.range N, ω J) +
          4 * (∑ J ∈ Finset.range N, ρ J) + goodErr T R θ ε η * n/(N:ℝ)^2

/-- **The comparison in expectation.** -/
theorem good_mean : ∃ W : ℝ, 1 ≤ W ∧ ∀ {f : ℝ → ℝ} {M S : ℝ} {Q : ℕ → ℕ → Prop}
    {μ : ∀ n : ℕ, Measure (Fin n → ℝ)} {g : ∀ n : ℕ, (Fin n → ℝ) → Fin n → ℝ}
    {o : ∀ n : ℕ, (Fin n → ℝ) → ℝ}, BDens f M → Compared f Q μ g o S →
    ∀ (T k : ℕ) (R θ ε η K : ℝ), 5 ≤ T → 0 < k → 0 ≤ θ → 0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 →
      1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (blocks T n), (if GoodBlock f Q R θ (blocks T n) J then
          min (blockRisk f n (blocks T n) (T*k) J) K else 0) ≤
        (1+8*ε) * (n * ∫ X, o n X ∂μ n) +
        (4*(8*T/(ε*η^2)) * (blocks T n * (√(W*T*k) * (M/k + (blocks T n:ℝ)*T/n))) +
        blocks T n * (4*(16*√W) * (3*M*√T + 2*((blocks T n:ℝ)*T/n))) +
        goodErr T R θ ε η * n/(blocks T n:ℝ)^2) := by
  obtain ⟨W, hW, hw⟩ := window_pairs
  refine ⟨W, hW, fun {f M S Q μ g o} h hc T k R θ ε η K hT hk hθ hε hε1 hη0 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := h.prob
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hT0)
  filter_upwards [eventually_ge_atTop 2, hNt.eventually_ge_atTop (2*M),
    hNt.eventually_gt_atTop (3*(S+θ)), (blocks_atTop hT0).eventually_ge_atTop 2]
    with n hn2 hN1 hN3 hN2
  have hn : 0 < n := by omega
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  have h1 : ∀ J < N, _ := fun J hJ =>
    block_errors_at (k := k) hw (by linarith) h hn2 hJ hN1 hT0 hk
  choose! ω ρ hω hρ hωi hρi hb hωe hρe using h1
  set P := iidLaw (densLaw f) n
  let U (J : ℕ) (X : Fin n → ℝ) : ℝ :=
    if GoodBlock f Q R θ N J then blockOpt f X N (T*k) J else 0
  have hU : ∀ J ∈ Finset.range N, Integrable (U J) P := fun J hJ => by
    by_cases hL : GoodBlock f Q R θ N J
    · simp only [U, hL]; exact h.opt_integrable hn hm (Finset.mem_range.mp hJ)
    · simp only [U, hL, ite_false]; exact integrable_zero _ _ _
  have hUe (J : ℕ) : (if GoodBlock f Q R θ N J then min (blockRisk f n N (T*k) J) K else 0) ≤
      ∫ X, U J X ∂P := by
    by_cases hL : GoodBlock f Q R θ N J
    · simp only [U, ite_eq_left hL]; exact min_le_left _ _
    · simp only [U, ite_eq_right hL, integral_zero, le_refl]
  have hb' : ∀ᵐ Y ∂P, ∀ J < N, BlockBounds f Y N T k J (ω J Y) (ρ J Y) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let A := 4*(8*(T:ℝ)/(ε*η^2))
  have hA0 : 0 ≤ A := by positivity
  let c := goodErr T R θ ε η * n/(N:ℝ)^2
  let G (Y : Fin n → ℝ) : ℝ := ∑ J ∈ Finset.range N, U J Y -
    (A * (∑ J ∈ Finset.range N, ω J Y) + 4 * (∑ J ∈ Finset.range N, ρ J Y) + c)
  have iA := integrable_finsetSum _ hU
  have iB := (integrable_finsetSum _ fun J (hJ : J ∈ Finset.range N) =>
    hωi J (Finset.mem_range.mp hJ)).const_mul A
  have iC := (integrable_finsetSum _ fun J (hJ : J ∈ Finset.range N) =>
    hρi J (Finset.mem_range.mp hJ)).const_mul 4
  have hG : Integrable G P := iA.sub ((iB.add iC).add (integrable_const c))
  have hpt : ∀ᵐ X ∂μ n, G (g n X) ≤ (1+8*ε) * (n * o n X) := by
    filter_upwards [(hc.law n).quasiMeasurePreserving.ae hb',
      hc.le n N T k R θ ε η hn hT hk hN2 hθ hN3 hε hε1 hη0 hη hkη] with X hX hr
    have h3 := hr _ _ (fun J hJ => hω J hJ (g n X)) (fun J hJ => hρ J hJ (g n X)) hX
    simp only [G, U, A, c]
    linarith
  have h2 := integral_mono_ae ((hc.law n).integrable_comp_of_integrable hG)
    (((hc.int n hn).const_mul (n:ℝ)).const_mul (1+8*ε)) hpt
  have h2' : ∫ Y, G Y ∂P = (∑ J ∈ Finset.range N, ∫ Y, U J Y ∂P) -
      (A * (∑ J ∈ Finset.range N, ∫ Y, ω J Y ∂P) +
        4 * (∑ J ∈ Finset.range N, ∫ Y, ρ J Y ∂P) + c) := by
    refine (integral_sub iA ((iB.add iC).add (integrable_const c))).trans ?_
    rw [integral_add' (iB.add iC) (integrable_const c), integral_add' iB iC, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul, integral_finsetSum _ hU,
      integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
      integral_finsetSum _ fun J hJ => hρi J (Finset.mem_range.mp hJ)]
  simp only [Function.comp] at h2
  rw [preserve_integral (hc.law n) hG, h2', integral_const_mul, integral_const_mul] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hρe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hA0
  have h6 := Finset.sum_le_sum fun J (_ : J ∈ Finset.range N) => hUe J
  simp only [c, A] at h2 h5 ⊢
  linarith

/-- The comparison for the oracle loss on [0,1]. -/
theorem BDens.compared (h : BDens f M)
    (hi : ∀ n : ℕ, 1 ≤ n → Integrable (oracleLoss f) (iidLaw (densLaw f) n)) :
    Compared f (fun _ _ => True) (iidLaw (densLaw f)) (fun _ X => X) (fun _ X => oracleLoss f X)
      M where
  law _ := MeasurePreserving.id _
  int := hi
  le n N T k R θ ε η hn hT hk hN2 hθ hN hε hε1 hη0 hη hkη := by
    filter_upwards [h.ae_obs n] with X hX ω ρ hω hρ hb
    have hN0 : 0 < N := by omega
    have : Nonempty {C : Bins // FreePartition C} :=
      ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hθN : θ/N ≤ θ := div_le_self hθ (by exact_mod_cast hN0)
    rw [← mul_assoc (1+8*ε), add_assoc, add_assoc]
    refine le_mul_iInf (by positivity) fun B => ?_
    have h1 := good_sum (L := histLoss f X B) hN0 hε hε1 hη0 hω hρ
      (fun J => intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith)
        fun _ => sq_nonneg _) (sum_blocks hN0 (h.hist_sq X B le_rfl zero_le_one le_rfl)).le
      fun J hJ (hL : GoodBlock f (fun _ _ => True) R θ N J) => good_compare h hθ hL.2 hn
        (fun i => (hX i).1.le) B.property hT hk hJ hN2 (by linarith) (hb J hJ) hε hε1 hη0 hη hkη
    linarith

end OracleCount.JumpRisk
