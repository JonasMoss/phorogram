module

public import TieBins.Interface
public import TieBins.TieFall
import Mathlib.Tactic

/-!
# Ties exist

One observation lies between the two best knots `z₁ < z₂`, and all others lie shortly before `z₁`.
This has positive probability. The histogram with the knots 0, `z₁`, 1 and the histogram with one
bin `[0,z₂)` have the same loss, and no other histogram has a smaller one.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TieBins
open TameBins
open FreeCuts (Knot loss binLoss height below upto)

variable {n : ℕ}

/-- An interval in [0,1] has positive probability if the density is positive. -/
theorem law_pos {f : ℝ → ℝ} (hf : Density f) (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : 0 < law f (Ioo a b) := by
  rw [law, withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff hf.meas.ennreal_ofReal]
  have : Ioo a b ⊆ (Function.support fun x => ENNReal.ofReal (f x)) ∩ Ioo a b := fun x hx =>
    ⟨(ENNReal.ofReal_pos.2 (hp x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩)).ne', hx⟩
  exact (by simpa using hab : 0 < volume (Ioo a b)).trans_le (measure_mono this)

/-- A histogram whose loss is a lower bound for all losses is best. -/
theorem mem_best {f : ℝ → ℝ} {D : Set ℝ} {X : Fin n → ℝ} {s : List Knot} (hs : IsHist D X s)
    (h : ∀ t, IsHist D X t → loss f n s ≤ loss f n t) : contents s ∈ best f D X :=
  fun ε hε => ⟨s, ⟨hs, fun t ht => (h t ht).trans (by linarith)⟩, rfl⟩

/-- **Ties exist.** -/
theorem ties_exist : TiesExist := by
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by omega
  set q : ℝ := 1 / n with hq
  have nq : n * q = 1 := by rw [hq]; field_simp
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn'
  obtain ⟨k, w, h, w0, w1, hd, z₁, z₂, T, p1, p2, p3, e1, e2, l1, l2⟩ := exists_density ⟨q0, q1⟩
  have hf := h.density w0.le w1
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens k w x := fun x hx => by
    rw [dens, indicator_of_mem hx]; exact h.mix_pos w0.le w1 x
  refine ⟨dens k w, mix k w, hf, domain k w, analytic_mix k w,
    fun x hx => indicator_of_mem hx _, fun x hx y hy hxy => ?_, hpos, ?_⟩
  · rw [dens, indicator_of_mem hx, indicator_of_mem hy]; exact h.mix_anti w0 hxy
  have hF := hd.toDist
  set α := (1 - q / 80) / 16 with hα
  set β := (1 + q / 80) / 16 with hβ
  -- the samples
  let i₀ : Fin n := ⟨0, hn0⟩
  let U : Fin n → Set ℝ := fun i => if i = i₀ then Ioo z₁ z₂ else Ioo α z₁
  have hP := hf.prob
  have hPn := hf.prob_samples n
  have hU : 0 < (samples (dens k w) n).real (univ.pi U) := by
    rw [measureReal_def, samples, Measure.pi_pi]
    refine ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)
    by_cases hi : i = i₀
    · simp only [U, hi, ite_true]
      exact (law_pos hf hpos (by linarith) p2 (by linarith)).ne'
    · simp only [U, hi, ite_false]
      exact (law_pos hf hpos (by linarith) p1 (by linarith)).ne'
  refine hU.trans_le (measureReal_mono fun X hX => ?_)
  have x0 : X i₀ ∈ Ioo z₁ z₂ := by have := hX i₀ (mem_univ _); simpa [U] using this
  have x1 (i) (hi : i ≠ i₀) : X i ∈ Ioo α z₁ := by
    have := hX i (mem_univ _); simpa [U, hi] using this
  have xI (i) : X i ∈ Ioo α z₂ := by
    by_cases hi : i = i₀
    · subst hi; exact ⟨p1.trans x0.1, x0.2⟩
    · exact ⟨(x1 i hi).1, (x1 i hi).2.trans p2⟩
  -- no histogram is better
  have low : ∀ s, IsHist (Icc 0 1) X s → T ≤ loss (dens k w) n s := fun s hs => by
    refine le_loss (α := α) (β := β) hF hn0 (by linarith)
      (fun i => ⟨(xI i).1.le, (xI i).2.le.trans p3.le⟩) ?_ (fun i h1 h2 b hb y hy hy1 => ?_) l2 hs
    · have : (n : ℝ) * β = (n + 1 / 80) / 16 := by
        rw [hβ]; linear_combination nq / 1280
      have : ((n : ℝ) + 1) * α = (n - 1 / 80 + 1 - q / 80) / 16 := by
        rw [hα]; linear_combination -nq / 1280
      linarith
    · have r1 : (i : ℝ) / n = i * q := by rw [hq]; ring
      have r2 : ((n : ℝ) - i) / n = 1 - i * q := by rw [hq]; field_simp
      rw [r1, r2]
      have r3 : (i : ℝ) * q ≤ 1 - 2 * q ∨ (i : ℝ) * q = 1 - q := by
        rcases (by omega : i + 2 ≤ n ∨ i + 1 = n) with h3 | h3
        · have : (i : ℝ) + 2 ≤ n := by exact_mod_cast h3
          left; nlinarith
        · have : (i : ℝ) + 1 = n := by exact_mod_cast h3
          right; nlinarith
      have r4 := (l1 b hb).trans (hd.share hb r3)
      have r5 := hd.to_one hb (r := i * q) (by rcases r3 with h | h <;> linarith) hy hy1
      rw [two] at r4
      linarith
  -- the two best histograms
  have b0 : below X 0 ≤ 0 := by
    rw [below, Finset.filter_false_of_mem fun i _ => by have := (xI i).1; linarith]; simp
  have u1 {z : ℝ} (hz : z₂ ≤ z) : below X z ≤ n ∧ n ≤ upto X z := by
    refine ⟨(FreeCuts.below_le_upto X z).trans (FreeCuts.upto_le X z), ?_⟩
    rw [upto, Finset.filter_true_of_mem fun i _ => (xI i).2.le.trans hz]; simp
  have uz : below X z₁ ≤ n - 1 ∧ n - 1 ≤ upto X z₁ := by
    have c : (Finset.univ.erase i₀).card = n - 1 := by simp
    rw [← c]
    constructor
    · refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hi ⊢
      rintro rfl; linarith [x0.1]
    · refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hi ⊢
      exact (x1 i hi).2.le
  have s1 : IsHist (Icc 0 1) X [((0 : ℝ), 0), (z₂, n)] := by
    refine ⟨by simp; linarith, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mem_Icc]
      exact ⟨by norm_num, by linarith, by linarith⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨b0, Nat.zero_le _⟩, u1 le_rfl⟩
  have s2 : IsHist (Icc 0 1) X [((0 : ℝ), 0), (z₁, n - 1), (1, n)] := by
    refine ⟨by simp; constructor <;> linarith, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mem_Icc]
      exact ⟨by norm_num, ⟨by linarith, by linarith⟩, by norm_num⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨b0, Nat.zero_le _⟩, uz, u1 (by linarith)⟩
  have end0 (p : Knot) : loss (dens k w) n [p] = 0 := by simp [loss]
  have c1 : loss (dens k w) n [((0 : ℝ), 0), (z₂, n)] = T := by
    rw [loss, end0, binLoss_eq hF hn0 le_rfl (by simp only; linarith) (by simp only; linarith),
      ← e2]
    simp [n0.ne']
  have c2 : loss (dens k w) n [((0 : ℝ), 0), (z₁, n - 1), (1, n)] = T := by
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [loss, loss, end0, binLoss_eq hF hn0 le_rfl (by simp only; linarith)
      (by simp only; linarith), binLoss_eq hF hn0 (by simp only; linarith)
      (by simp only; linarith) le_rfl, ← e1, two]
    have g1 : ((n : ℝ) - 1) / n = 1 - q := by rw [hq]; field_simp
    have g2 : ((n : ℝ) - (n - 1)) / n = 1 - (1 - q) := by rw [hq]; ring
    simp only [hc, Nat.cast_zero, sub_zero, add_zero, g1, g2]
  have m1 : [n] ∈ best (dens k w) (Icc 0 1) X := by
    have := mem_best s1 fun t ht => c1.le.trans (low t ht)
    simpa [contents, hn0] using this
  have m2 : [n - 1, 1] ∈ best (dens k w) (Icc 0 1) X := by
    have := mem_best s2 fun t ht => c2.le.trans (low t ht)
    simpa [contents, hn0, (by omega : 0 < n - 1), (by omega : n - 1 < n),
      (by omega : n - (n - 1) = 1)] using this
  refine ⟨le_antisymm (least_le m1) ?_, le_greatest m2⟩
  obtain ⟨c, hc, hl⟩ := exists_least ⟨_, m1⟩
  rw [← hl, Nat.one_le_iff_ne_zero]
  intro h0
  have := (best_subset hc).2
  rw [List.length_eq_zero_iff.1 h0] at this
  simp at this
  omega

end TieBins
