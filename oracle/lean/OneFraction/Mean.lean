import OneFraction.Few
import OneFraction.CutLow
import Mathlib.Tactic

/-! # The mean of the best gains in the blocks -/
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins SharpRisk Penalised TwoNormal PricedTree Penalised.Extreme.Fast.Bias

variable {f g : ℝ → ℝ} {n : ℕ} {F : ℝ → ℝ → ℝ} {η l r τ m M v : ℝ}

theorem total_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ℝ → ℝ → ℝ}
    (hG : ∀ l r, Integrable (fun X => G X l r) P) (k : ℕ) (l r : ℝ) :
    Integrable (fun X => total F τ (G X) k l r) P ∧
      ∫ X, total F τ (G X) k l r ∂P = total F τ (fun l r => ∫ X, G X l r ∂P) k l r := by
  induction k generalizing l r with
  | zero => exact ⟨hG l r, rfl⟩
  | succ k ih =>
    unfold total; split_ifs
    · exact ⟨hG l r, rfl⟩
    · refine ⟨(ih _ _).1.add (ih _ _).1, ?_⟩
      rw [integral_add (ih _ _).1 (ih _ _).1, (ih _ _).2, (ih _ _).2]

theorem total_nonneg {G : ℝ → ℝ → ℝ} (hG : ∀ x y, 0 ≤ G x y) (k : ℕ) (l r : ℝ) : 0 ≤ total F τ G k l r := by
  induction k generalizing l r with
  | zero => exact hG _ _
  | succ k ih =>
    unfold total; split_ifs
    · exact hG _ _
    · exact add_nonneg (ih _ _) (ih _ _)

/-- In every bin the mean best gain is at most the mean gain of pure noise. -/
theorem best_mean (hf : Dens f g) (hm0 : 0 < m) (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hF : Away F η) {δ κ : ℝ} {N₀ : ℕ} (hcut : ∀ q, η*m/M ≤ q → q ≤ 1-η*m/M → ∀ N ψ, Grid.Convex ψ →
      binMean q N (fun a => ψ (upE δ κ N₀ q N a)) ≤ ∫ z, ψ (z^2) ∂gaussianReal 0 1)
    (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) (J : ℕ) :
    ∫ X, best F (payUp f F δ κ N₀) v J l r (seen F X J l r) ∂iidLaw (densLaw f) n ≤ meanGain v J := by
  have := hf.prob
  have η0 := hF.pos
  have M0 : 0 < M := hm0.trans_le ((hm 0 (by simp)).trans (hM 0 (by simp)))
  have q0 := share_range hf.cont hm0 hm hM hF
  have qp : 0 < η*m/M := by positivity
  have hq : ∀ l r, 0 ≤ share f F l r ∧ share f F l r ≤ 1 := fun l r =>
    ⟨qp.le.trans (q0 l r).1, (q0 l r).2.trans (by linarith)⟩
  have id : Grid.Convex fun u => u := ⟨monotone_id, LipschitzWith.id, convexOn_id convex_univ⟩
  rw [seen_mean hF.proper J hlr h0 h1 (share_mass hf hm0 hm hF) hq n]
  have a := fun N => best_le (F := F) (E := payUp f F δ κ N₀) (t := v) (y := fun z => z^2) hq (by fun_prop) sq_int
    (fun l r N ψ hψ => by
      refine le_of_eq_of_le (binMean_congr (hq l r).1 (hq l r).2 N fun a ha => ?_) (hcut _ (q0 l r).1 (q0 l r).2 N ψ hψ)
      simp only [payUp, Nat.add_sub_cancel' ha]) J l r N id
  have p0 : 0 ≤ (densLaw f).real (Ico l r) := measureReal_nonneg
  have p1 : (densLaw f).real (Ico l r) ≤ 1 := measureReal_le_one
  refine (binMean_mono p0 p1 n fun N _ => a N).trans (le_of_eq ?_)
  rw [binMean_const]
  simp only [gainY_sq]; rfl

theorem total_mean (hf : Dens f g) (hm0 : 0 < m) (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hF : Away F η) {δ κ : ℝ} {N₀ : ℕ} (hcut : ∀ q, η*m/M ≤ q → q ≤ 1-η*m/M → ∀ N ψ, Grid.Convex ψ →
      binMean q N (fun a => ψ (upE δ κ N₀ q N a)) ≤ ∫ z, ψ (z^2) ∂gaussianReal 0 1)
    (hv : Bounded v) (hτ : 0 < τ) (hτ1 : η*τ ≤ 1) (J k : ℕ) :
    Integrable (fun X => total F τ (fun x y => best F (payUp f F δ κ N₀) v J x y (seen F X J x y)) k 0 1)
      (iidLaw (densLaw f) n) ∧
    ∫ X, total F τ (fun x y => best F (payUp f F δ κ N₀) v J x y (seen F X J x y)) k 0 1 ∂iidLaw (densLaw f) n ≤
      (v-1)*(1/(η*τ)) := by
  have := hf.prob
  have h := total_int (F := F) (τ := τ) (P := iidLaw (densLaw f) n)
    (G := fun X x y => best F (payUp f F δ κ N₀) v J x y (seen F X J x y))
    (fun l r => seen_int J l r (best F (payUp f F δ κ N₀) v J l r)) k 0 1
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have b := (bounded_iff v).1 hv J
  have := total_le (F := F) (G := fun l r => ∫ X, best F (payUp f F δ κ N₀) v J l r (seen F X J l r) ∂iidLaw (densLaw f) n)
    hF hτ one_pos (by rwa [sub_zero]) ((mean_nonneg v J).trans b)
    (fun x y a c d => (best_mean hf hm0 hm hM hF hcut a c d J).trans b) k
  rwa [sub_zero] at this
end OracleCount.OneFraction
