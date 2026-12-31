import Greedy.RatePotential
import SharpRisk.Window

/-!
# Count errors between cuts of a random sample

The largest count error over all pairs of cuts in a fixed window has a fourth moment of the order of
the squared expected count. An observation at a cut may be counted on either side. This passes
`window_pairs` from half-open bins to all cuts, and from windows of mass 1/2 to all windows.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
noncomputable section
namespace GreedyStuck

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ}

theorem countP_card (p : ℝ → Prop) [DecidablePred p] :
    (List.ofFn X).countP p = (Finset.univ.filter fun i => p (X i)).card := by
  simp

/-- Without ties a cut counts all observations below it, and at most one more. -/
theorem Cut.k_mem (hX : Function.Injective X) (c : Cut (List.ofFn X)) :
    (n:ℝ) * leftCDF X c.x ≤ c.k ∧ (c.k:ℝ) ≤ n * leftCDF X c.x + 1 := by
  have h1 := c.below
  have h2 := c.above
  rw [countP_card] at h1 h2
  have h3 : (Finset.univ.filter fun i => X i ≤ c.x).card ≤
      (Finset.univ.filter fun i => X i < c.x).card + 1 := by
    have h4 : (Finset.univ.filter fun i => X i = c.x).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj => hX (by
        rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
    refine (Finset.card_le_card (t := (Finset.univ.filter fun i => X i < c.x) ∪
      Finset.univ.filter fun i => X i = c.x) fun i hi => ?_).trans
      ((Finset.card_union_le _ _).trans (by omega))
    have := (Finset.mem_filter.mp hi).2
    rcases this.lt_or_eq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h5 : (n:ℝ) * leftCDF X c.x = ((Finset.univ.filter fun i => X i < c.x).card : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n:ℝ) ≠ 0 := by positivity
      rw [leftCDF, mul_div_cancel₀ _ this, Finset.sum_boole]
  rw [h5]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.trans h3⟩

theorem err_massErr (hf : Continuous f) (hX : Function.Injective X) (hn : 0 < n)
    {l r : Cut (List.ofFn X)} (hlr : l.x ≤ r.x) :
    |n * err f l r - n * massErr f X l.x r.x| ≤ 1 := by
  have h1 := l.k_mem hX
  have h2 := r.k_mem hX
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have : n * err f l r - n * massErr f X l.x r.x =
      (r.k - n * leftCDF X r.x) - (l.k - n * leftCDF X l.x) := by
    rw [err, massErr, sampleMass_eq X hlr, prim_sub hf, List.length_ofFn]
    field_simp
    ring
  rw [this, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem massErr_add (f : ℝ → ℝ) (X : Fin n → ℝ) {l m r : ℝ} (h1 : l ≤ m) (h2 : m ≤ r) :
    massErr f X l r = massErr f X l m + massErr f X m r := by
  rw [massErr, massErr, massErr, ← sampleMass_split X h1 h2]; ring

theorem pow_four_add (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (x+y), sq_nonneg (x^2-y^2), sq_nonneg (x*y),
    mul_nonneg (sq_nonneg (x-y)) (add_nonneg (sq_nonneg x) (sq_nonneg y)), sq_nonneg ((x-y)^2),
    mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (x+y))]

/-- Fourth moment of the largest count error between cuts in a window. -/
theorem window_cuts : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r : Cut (List.ofFn X), p ≤ l.x → l.x ≤ r.x → r.x ≤ q →
        (n * err f l r)^4 ≤ K X := by
  obtain ⟨M, hM, h⟩ := SharpRisk.window_pairs
  refine ⟨128*M+8, by linarith, fun f g hD n hn p q hp hpq hq => ?_⟩
  have := hD.prob
  have hn0 : 0 < n := by omega
  have hP := hD.mono hpq
  obtain ⟨m, hm, hmv⟩ := intermediate_value_Icc hpq (prim_cont hD.cont).continuousOn
    (show (prim f p + prim f q)/2 ∈ Icc (prim f p) (prim f q) from
      ⟨by linarith, by linarith⟩)
  have hF0 : 0 ≤ prim f p := prim_zero.symm.trans_le (hD.mono hp)
  have hF1 : prim f q ≤ 1 := (hD.mono hq).trans_eq hD.prim_one
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := h f g hD n hn p m hp hm.1 (hm.2.trans hq) (by linarith)
  obtain ⟨K', k1', k2', k3', k4', k5'⟩ := h f g hD n hn m q (hp.trans hm.1) hm.2 hq (by linarith)
  have i1 : Integrable (fun X => 64 * (K X + K' X)) (iidLaw (densLaw f) n) := (k3.add k3').const_mul _
  refine ⟨fun X => 64 * (K X + K' X) + 8, ((k1.add k1').const_mul _).add_const _,
    fun X => by have := k2 X; have := k2' X; positivity, i1.add (integrable_const _), ?_, ?_⟩
  · rw [integral_add i1 (integrable_const _), integral_const_mul, integral_add k3 k3',
      integral_const]
    simp only [probReal_univ, one_smul]
    set y := (n:ℝ) * (prim f q - prim f p)
    have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hP)
    have e1 : (n:ℝ) * (prim f m - prim f p) = y/2 := by rw [hmv]; unfold y; ring
    have e2 : (n:ℝ) * (prim f q - prim f m) = y/2 := by rw [hmv]; unfold y; ring
    rw [e1] at k4
    rw [e2] at k4'
    have h3 : (y/2+1)^2 ≤ (y+1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hM)
    have h5 : 1 ≤ (y+1)^2 := one_le_pow₀ (by linarith)
    linarith
  · filter_upwards [k5, k5', hD.reg n] with X h1 h2 hreg l r hl hlr hr
    have hinj : Function.Injective X := fun i j hij => hreg.inj (by
      change prim f (X i) = prim f (X j); rw [hij])
    have h3 : (n * massErr f X l.x r.x)^4 ≤ 8*(K X + K' X) := by
      have a1 := k2 X
      have a2 := k2' X
      rcases le_total r.x m with h4 | h4
      · linarith [h1 l.x r.x hl hlr h4]
      rcases le_total m l.x with h5 | h5
      · linarith [h2 l.x r.x h5 hlr hr]
      · rw [massErr_add f X h5 h4, mul_add]
        exact (pow_four_add _ _).trans (by linarith [h1 l.x m hl h5 le_rfl, h2 m r.x le_rfl h4 hr])
    have h4 := err_massErr hD.cont hinj hn0 hlr
    set y := n * massErr f X l.x r.x
    set z := n * err f l r - y with hz
    have h5 : z^4 ≤ 1 := by
      rw [← Even.pow_abs (by decide)]; exact pow_le_one₀ (abs_nonneg _) h4
    calc (n * err f l r)^4 = (y+z)^4 := by rw [hz]; ring
      _ ≤ 8*(y^4+z^4) := pow_four_add _ _
      _ ≤ _ := by linarith

end GreedyStuck
