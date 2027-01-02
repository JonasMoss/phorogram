module
public import GridCounts.StableSlopes
public import GridCounts.StableCellOsc
import Mathlib.Tactic

/-! # A uniform Lipschitz bound on the knots of near optimizers

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Prune each route at zero price on its own sites. The slope of a
surviving edge differs from the common endpoint slope by at most
the window length. Use slope stability to return to the original
knots and a Gaussian oscillation bound to control the endpoints.
-/

open Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local Finset

variable {S T : Set ℝ} {x : ℕ → ℝ} {j i : ℕ} {W : ℝ → ℝ} {a b C R q : ℝ}

/-- The sum of the average incident widths over all turns telescopes
to the distance between the first and last edge midpoints. -/
theorem Route.slope_secant_le_length (hx : Route S a b x j)
    (hb : BestPath T (fee W id 0) x j) (hi : i < j) :
    |edgeSlope W (x i) (x (i+1)) - edgeSlope W a b| ≤ b-a := by
  have h := hx.edgeSlope_secant (le_refl j) (mem_Ico.mpr ⟨Nat.zero_le i,hi⟩) W
  rw [hx.left,hx.right] at h
  let f (n : ℕ) := (x n+x (n+1))/2
  have hs (n : ℕ) (hn : n ∈ Ico 0 (j-1)) :
      |edgeTurn W (x n) (x (n+1)) (x (n+2))| ≤ f (n+1)-f n := by
    have := (mem_Ico.mp hn).2
    refine (hb.turn_le_avg (by omega : n+2 ≤ j)).trans_eq ?_
    unfold f
    ring
  refine h.trans ((sum_le_sum hs).trans ?_)
  rw [sum_Ico_sub f (Nat.zero_le _)]
  have h₀ := hx.inc 0 (by omega)
  have h₁ := hx.inc (j-1) (by omega)
  unfold f
  rw [show j-1+1=j by omega] at h₁ ⊢
  linarith only [h₀,h₁,hx.left,hx.right]

theorem Route.knot_lipschitz (hx : Route S a b x j)
    (hs : ∀ i < j, |edgeSlope W (x i) (x (i+1))| ≤ C) :
    ∀ i ≤ j, ∀ l ≤ j, |W (x i)-W (x l)| ≤ C*|x i-x l| := by
  have h (i l : ℕ) (hli : l ≤ i) (hi : i ≤ j) :
      |W (x i)-W (x l)| ≤ C*|x i-x l| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.mono.monotoneOn (hli.trans hi) hi hli)),
      ← sum_Ico_sub (fun n => W (x n)) hli,← sum_Ico_sub x hli,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n hn => ?_)
    have hn' := (mem_Ico.mp hn).2.trans_le hi
    have hp := sub_pos.mpr (hx.inc n hn')
    have he : edgeSlope W (x n) (x (n+1)) * (x (n+1)-x n) = W (x (n+1))-W (x n) :=
      div_mul_cancel₀ _ hp.ne'
    rw [← he,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (hs n hn') hp.le
  intro i hi l hl
  rcases le_total l i with hli|hil
  · exact h i l hli hi
  rw [abs_sub_comm,abs_sub_comm (x i)]
  exact h l i hil hl

theorem stable_cell_slope (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
            turnNear (latticeSites 0 u) 0 (u*k) (δ*((k:ℝ)*u)*u) (linePath p) x j →
            ∀ i ≤ j, ∀ l ≤ j, |linePath p (x i)-linePath p (x l)| ≤ C*|x i-x l| := by
  obtain ⟨c,hc,hs⟩ := stable_slopes hR
  let s := min (q/2) 1
  have hq' : 0 < s := lt_min (half_pos hq) zero_lt_one
  let r := 1 + 4/q
  have hr : 0 < r := by unfold r; positivity
  have hR' := zero_lt_one.trans_le hR
  refine ⟨1+R+r*√R,by positivity,c*s^6,by positivity,?_⟩
  filter_upwards [hs s hq' (min_le_right _ _),self_mem_nhdsWithin] with u hs hu k hk hl hL
  change 0 < u at hu
  obtain ⟨E,hE,hcompare⟩ := hs k hk hl hL 1 zero_lt_one le_rfl
  simp only [one_pow,mul_one] at hcompare
  let F := {p | cellOsc u 0 R r (linePath p)}
  have hF : lineLaw.real F ≤ q/2 := by
    refine (cellOsc_bound hu hR' 0 r).trans ?_
    rw [show 1-r = -(4/q) by unfold r; ring,exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (exp_pos _)]
    have ht : 4/q ≤ exp (4/q) := by linarith only [add_one_le_exp (4/q)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (half_pos hq).le)
    apply le_of_eq
    field_simp
    norm_num
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add
    (hE.trans (min_le_left _ _)) hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx
  have h₁ : 1 ≤ u*k := by rwa [mul_comm]
  have h₂ : u*k ≤ R := by rwa [mul_comm]
  have h₃ : |edgeSlope (linePath p) 0 (u*k)| ≤ r*√R := by
    have hz : u*k ∈ latticeSites 0 u := hx.1.right ▸ hx.1.mem j le_rfl
    have hbound : |linePath p (u*k)-linePath p 0| < r*√R := by
      exact lt_of_not_ge fun he => hp (Or.inr ⟨u*k,⟨hz,zero_le_one.trans h₁,
        by simpa only [zero_add] using h₂⟩,he⟩)
    rw [edgeSlope,sub_zero,abs_div,abs_of_pos (zero_lt_one.trans_le h₁)]
    exact (div_le_self (abs_nonneg _) h₁).trans hbound.le
  obtain ⟨y,m,hy,hbest,_⟩ := hx.prune_zero
  refine hx.1.knot_lipschitz fun i hi => ?_
  obtain ⟨n,hn,a,b,ha,hb,hj,ha',hb'⟩ := hy.1.coarse_cover hx.1 hbest.mem hi
  have hleft := (hx.1.mono hi.le hj hb).trans_eq hb'
  have hright := ha'.symm.trans_lt (hx.1.mono (ha.trans hi.le) hi (by omega))
  have h₄ := hcompare p (fun h => hp (Or.inl h)) hx hy hi hn hleft hright
  have h₅ := hy.1.slope_secant_le_length hbest hn
  rw [sub_zero] at h₅
  have he := abs_sub_le (edgeSlope (linePath p) (x i) (x (i+1)))
    (edgeSlope (linePath p) (y n) (y (n+1))) (edgeSlope (linePath p) 0 (u*k))
  have he' := abs_sub_le (edgeSlope (linePath p) (x i) (x (i+1)))
    (edgeSlope (linePath p) 0 (u*k)) 0
  rw [sub_zero,sub_zero] at he'
  exact he'.trans (add_le_add (he.trans (add_le_add h₄ (h₅.trans h₂))) h₃)

end OracleCount.GridCone
