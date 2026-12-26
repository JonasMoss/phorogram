module

public import TameBins.SureShell
public import TameBins.EdgeRuns
import Mathlib.Tactic

/-!
# Runs of shells without a common knot

`run_shells`: a row of dyadic shells `[y j, y (j+1)]`, all with `λ ≥ Λ`. Each shell has an event `S j`
that gives a common knot (`Shell`), and all events of `u` consecutive shells fail with probability at
most `C exp (-c √u)`. This is `Edge.runBound` for the events of `Edge.Dense`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw poissonSample)
open OracleCount.CLT (countField countField_le countField_mono)
open Edge (Slow mass lam)
open Edge.Dense (off len size Blocks)

variable {f : ℝ → ℝ} {I : Set ℝ} {n N : ℕ} {y : ℕ → ℝ}

/-- **Runs of shells without a good event** are short. -/
theorem run_shells : ∃ Λ C c : ℝ, 2 ≤ Λ ∧ 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n N : ℕ)
    (y : ℕ → ℝ), Density f → Slow f I → 0 < n → (∀ j, y (j + 1) = 2 * y j) → y 0 ∈ off I → y N ∈ I →
    (∀ j < N, Λ ≤ lam f n (y j)) → ∃ S : ℕ → Set Batch, (∀ j < N, MeasurableSet (S j)) ∧
      (∀ j < N, ∀ w ∈ S j, 256 ≤ size f n (y j) ∧ Blocks f n (off I) (3 / 4) (y j) w ∧
        ∃ τ, Rigid.LocalCut f n w (y j) (2 * y j) (y j + len f n (y j)) (y j + 2 * len f n (y j)) τ) ∧
      ∀ i j, i ≤ j → j ≤ N → (poissonSample (law f) n).real {w | ∀ k ∈ Finset.Ico i j, w ∉ S k} ≤
        C * Real.exp (-(c * √(j - i : ℕ))) := by
  obtain ⟨A₀, K₁, hA₀, hK₁, H₁⟩ := Edge.Dense.exists_event
  obtain ⟨C₂, κ, hC₂, hκ, H₃⟩ := Edge.Dense.blocks_far
  obtain ⟨C, c, hC, hc, hR⟩ := Edge.runBound (2 * C₂) (κ / 2) (1 / 2) (by positivity) (by positivity)
    (by norm_num)
  have hK3 : 1 ≤ K₁ ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨25 * K₁ ^ 3, C, c, by linarith, hC, hc, fun f I n N y hf hs hn hy h0 hN hlam => ?_⟩
  have := hf.prob
  have pos (j) : 0 < y j := by
    induction j with
    | zero => exact h0.2
    | succ j ih => rw [hy]; linarith
  have lt (j) : y j < y (j + 1) := by rw [hy]; linarith [pos j]
  have mono : Monotone y := monotone_nat_of_le_succ fun j => (lt j).le
  have mem {j} (hj : j ≤ N) : y j ∈ off I :=
    ⟨hs.interval.out h0.1 hN ⟨mono (Nat.zero_le j), mono hj⟩, pos j⟩
  have mem2 {j} (hj : j < N) : 2 * y j ∈ I := by rw [← hy]; exact (mem hj).1
  have hsize {j} (hj : j < N) : K₁ ≤ size f n (y j) := by
    have h1 : lam f n (y j) = 25 * size f n (y j) ^ 3 := Edge.Dense.lam_eq hs hn (mem hj.le) (mem2 hj)
    have h2 := hlam j hj
    have hZ := Edge.Dense.shell_zone hs (mem hj.le) (mem2 hj)
    have hK0 : 0 ≤ size f n (y j) :=
      div_nonneg (by linarith [pos j]) (Zone.unit_pos hn hZ.pos hZ.slope_pos).le
    refine (pow_le_pow_iff_left₀ (by linarith) hK0 three_ne_zero).1 ?_
    linarith
  have hsum : ∀ a b, a ≤ b → b ≤ N → ((b - a : ℕ) : ℝ) / 2 ≤ mass f n (y b) - mass f n (y a) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; simp
    | succ b hab ih =>
      intro hb
      have h1 := (Edge.Dense.shell_mass (n := n) hf hs (mem (j := b) (by omega)) (mem2 hb)).1
      have h2 := hlam b hb
      rw [Nat.succ_sub hab, hy]
      push_cast
      linarith [ih (by omega)]
  have hoff : (off I).OrdConnected := hs.interval.inter ordConnected_Ioi
  have hex (j) : ∃ E : Set Batch, j < N → MeasurableSet[countField (Ico (y j) (2 * y j))] E ∧
      (∀ w ∈ E, ∃ τ, Rigid.LocalCut f n w (y j) (2 * y j) (y j + len f n (y j))
        (y j + 2 * len f n (y j)) τ) ∧ ∀ (J : Set ℝ) (θ : ℝ), J.OrdConnected → J ⊆ off I →
        Icc (y j) (2 * y j) ⊆ J → 1 / 2 ≤ θ → θ ≤ 1 →
          (poissonSample (law f) n).real (E ∩ {w | Blocks f n J θ (y j) w})ᶜ ≤ 1 / 2 := by
    by_cases hj : j < N
    · obtain ⟨E, e1, e2, e3⟩ := H₁ f I n (y j) hf hs hn (mem hj.le) (mem2 hj) (hsize hj)
      exact ⟨E, fun _ => ⟨e1, fun w hw => (e2 w hw).1, fun J θ a b c d e => (e3 J θ a b c d e).2⟩⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose E hE using hex
  have hS (j) (hj : j < N) : MeasurableSet (E j ∩ {w | Blocks f n (off I) (3 / 4) (y j) w}) :=
    (countField_le _ _ (hE j hj).1).inter (countField_le _ _ (Edge.Dense.blocks_measurable hf hs hn
      (mem hj.le) (mem2 hj) (hK₁.trans (hsize hj)) hoff Subset.rfl
        (Edge.Dense.Icc_off hs (mem hj.le) (mem2 hj))))
  refine ⟨fun j => E j ∩ {w | Blocks f n (off I) (3 / 4) (y j) w}, hS, fun j hj w hw =>
    ⟨hK₁.trans (hsize hj), hw.2, (hE j hj).2.1 w hw.1⟩, ?_⟩
  refine hR (law f) n N y _ (fun j _ => lt j) hS fun q k hq hqk hk => ?_
  have hkN : k < N := by omega
  obtain ⟨e1, -, e3⟩ := hE k hkN
  have hT := mem hkN.le
  have hT2 := mem2 hkN
  have hK := hK₁.trans (hsize hkN)
  set l := y (k - q)
  set r := y (k + q + 1)
  have hl : l ∈ off I := mem (by omega)
  have hr : r ∈ off I := mem (by omega)
  have h3 : 2 * l ≤ y k := by rw [← hy]; exact mono (by omega)
  have h4 : 2 * (2 * y k) ≤ r := by rw [← hy, ← hy]; exact mono (by omega)
  have h5 := hsum (k - q) k (by omega) (by omega)
  have h6 := hsum (k + 1) (k + q + 1) (by omega) (by omega)
  rw [Nat.sub_sub_self hqk] at h5
  rw [show k + q + 1 - (k + 1) = q by omega, hy k] at h6
  have hJ : (Icc l r ∩ off I).OrdConnected := ordConnected_Icc.inter hoff
  have hsubJ : Icc (y k) (2 * y k) ⊆ Icc l r ∩ off I :=
    subset_inter (Icc_subset_Icc (by linarith [pos (k - q)]) (by linarith [pos k]))
      (Edge.Dense.Icc_off hs hT hT2)
  have g1 := countField_mono (Ico_subset_Icc_self.trans (hsubJ.trans inter_subset_left)) _ e1
  have g2 := countField_mono inter_subset_left _
    (Edge.Dense.blocks_measurable (θ := 1 / 2) hf hs hn hT hT2 hK hJ inter_subset_right hsubJ)
  have g3 : MeasurableSet[countField (Icc l r)]
      (E k ∩ {w | Blocks f n (Icc l r ∩ off I) (1 / 2) (y k) w}) := by
    let _ : MeasurableSpace Batch := countField (Icc l r)
    exact g1.inter g2
  refine ⟨_, g3, ?_, ?_⟩
  · have h7 := e3 _ (1 / 2) hJ inter_subset_right hsubJ le_rfl (by norm_num)
    rw [probReal_compl_eq_one_sub (countField_le _ _ g3)] at h7
    linarith
  · refine (measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)).trans
      ((H₃ f I n (y k) (y k) (2 * y k) l r hf hs hn hT hT2 hK hT.1 hT2 le_rfl le_rfl hl.1 hr.1 h3
        h4).trans ?_)
    · exact ⟨hw.1.2, fun h => hw.2 ⟨hw.1.1, h⟩⟩
    · have b1 {v : ℝ} (hv : (q : ℝ) / 2 ≤ v) :
          Real.exp (-(κ * v)) ≤ Real.exp (-(κ / 2 * q)) :=
        Real.exp_le_exp.2 (neg_le_neg (by nlinarith))
      calc _ ≤ C₂ * (Real.exp (-(κ / 2 * q)) + Real.exp (-(κ / 2 * q))) := by
            gcongr C₂ * (?_ + ?_)
            exacts [b1 h5, b1 h6]
        _ = _ := by ring

end TameBins.Sure
