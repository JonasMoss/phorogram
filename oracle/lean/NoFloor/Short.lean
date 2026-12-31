import NoFloor.Gain
import Mathlib.Tactic

/-! Walk down a nearly best tree. Every bin has width at least v, or one random sum, taken over all
bins of width at most δ that few cuts can reach, is at least a large multiple of 1/width. -/
open Set MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.NoFloor
open AllowedBins CutTree

variable {F : Finset ℝ} {S : ℝ × ℝ → Set ℝ} {n d A : ℕ} {X : Fin n → ℝ} {t s u : CutTree}
  {η δ v l r price : ℝ} {ν : ℝ → ℝ → ℝ}

/-- The price for the exponent A. -/
def base (η : ℝ) (A : ℕ) : ℝ := 8*(A+1)*log (1/η)

/-- The weight of one leaf in the sum over trees. -/
def leafQ (η : ℝ) (A : ℕ) : ℝ≥0∞ := ENNReal.ofReal (exp (-(base η A/8)))

/-- The factor that turns the random sum into a bound on 1/width. -/
def factor (η δ v : ℝ) (A : ℕ) : ℝ := 1/(η*δ)*(v/(η*δ))^A*exp (base η A/4+1/4)

/-- The sum over all trees below [l,r) if this bin has width at most δ, and zero otherwise. -/
def shortSum (F : Finset ℝ) (q : ℝ≥0∞) (ν : ℝ → ℝ → ℝ) (δ l r : ℝ) (w : Batch) : ℝ≥0∞ :=
  if r-l ≤ δ then allTrees F q (ν l r) l r w else 0

theorem exp_base (hη : 0 < η) (k : ℕ) : exp (base η A*k/8) = ((η^k)⁻¹)^(A+1) := by
  rw [show base η A*k/8 = ((k*(A+1):ℕ):ℝ)*log (1/η) by unfold base; push_cast; ring,
    exp_natCast_mul, exp_log (by positivity), pow_mul, one_div, inv_pow]

/-- One short root. -/
theorem root (h : Stable price X t l r) (hn : 0 < n) (hη : 0 < η) (hη1 : η ≤ 1) {ν : ℝ} (hν : 0 < ν)
    (hS : ∀ e, S e ⊆ F) (hu : t.Uses S l r) (ht : t.Balanced η) (hlr : l < r) (hp : base η A ≤ price)
    (hδ : 0 < δ) (h1 : η*δ ≤ r-l) (hv : 0 < v) :
    ∀ e ∈ t.bins l r, v ≤ e.2-e.1 ∨
      ENNReal.ofReal (1/(e.2-e.1)) ≤ ENNReal.ofReal (factor η δ v A)*allTrees F (leafQ η A) ν l r (draw n X) := by
  intro e he
  refine (le_or_gt v (e.2-e.1)).imp_right fun hlt => ?_
  refine le_trans ?_ (mul_le_mul_right (h.large hn hη hν hS hu ht hlr hp) _)
  rw [← ENNReal.ofReal_mul (by unfold factor; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set k := (t.bins l r).card
  set y := η*δ with hy
  have hy0 : 0 < y := mul_pos hη hδ
  have hx : 0 < η^k := pow_pos hη k
  have h2 : η^k*y ≤ e.2-e.1 :=
    (mul_le_mul_of_nonneg_left h1 hx.le).trans (bin_width hη hη1 ht hlr e he)
  have h3 : 1 ≤ v/y*(η^k)⁻¹ := by
    rw [← div_eq_mul_inv, div_div, one_le_div (by positivity)]
    linarith
  have h4 : factor η δ v A*exp (base η A*k/8-base η A/4-1/4) = 1/y*(v/y)^A*exp (base η A*k/8) := by
    unfold factor
    rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [h4, exp_base hη]
  calc 1/(e.2-e.1) ≤ 1/(η^k*y) := one_div_le_one_div_of_le (by positivity) h2
    _ = 1/y*(η^k)⁻¹*1 := by field_simp
    _ ≤ 1/y*(η^k)⁻¹*(v/y*(η^k)⁻¹)^A := by gcongr; exact one_le_pow₀ h3
    _ = _ := by rw [mul_pow, pow_succ]; ring

theorem walk (hn : 0 < n) (hη : 0 < η) (hη1 : η ≤ 1) (hν : ∀ l r, 0 ≤ l → 0 < ν l r)
    (hS : ∀ e, S e ⊆ F) (hp : base η A ≤ price) (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ)
    (h : Stable price X t l r) (hu : t.Uses S l r) (ht : t.Balanced η) (hl : 0 ≤ l) (hlr : l < r)
    (h1 : η*δ ≤ r-l) (h2 : (1-η)^d*(r-l) ≤ δ) :
    ∀ e ∈ t.bins l r, v ≤ e.2-e.1 ∨ ENNReal.ofReal (1/(e.2-e.1)) ≤
      ENNReal.ofReal (factor η δ v A)*reach F (shortSum F (leafQ η A) ν δ) d l r (draw n X) := by
  have short {t : CutTree} {l r : ℝ} {d : ℕ} (h : Stable price X t l r) (hu : t.Uses S l r)
      (ht : t.Balanced η) (hl : 0 ≤ l) (hlr : l < r) (h1 : η*δ ≤ r-l) (h3 : r-l ≤ δ) :
      ∀ e ∈ t.bins l r, v ≤ e.2-e.1 ∨ ENNReal.ofReal (1/(e.2-e.1)) ≤
        ENNReal.ofReal (factor η δ v A)*reach F (shortSum F (leafQ η A) ν δ) d l r (draw n X) := by
    intro e he
    refine (root h hn hη hη1 (hν l r hl) hS hu ht hlr hp hδ h1 hv e he).imp_right fun h4 => h4.trans ?_
    gcongr
    refine le_trans (le_of_eq ?_) (reach_self d _)
    rw [shortSum, ite_eq_left h3]
  induction t generalizing l r d with
  | leaf =>
    rcases le_or_gt (r-l) δ with h3 | h3
    · exact short h hu ht hl hlr h1 h3
    · intro e he
      simp only [bins, Finset.mem_singleton] at he
      subst he
      exact .inl (hvδ.trans h3.le)
  | node p t u iht ihu =>
    rcases le_or_gt (r-l) δ with h3 | h3
    · exact short h hu ht hl hlr h1 h3
    obtain ⟨d, rfl⟩ : ∃ k, d = k+1 := by
      cases d with
      | zero => rw [pow_zero, one_mul] at h2; exact absurd h2 (not_le.2 h3)
      | succ d => exact ⟨d, rfl⟩
    obtain ⟨k1, k2⟩ := cut_in hη ht.1 hlr
    obtain ⟨s1, s2⟩ := h.children hη ht hlr
    have hw := sub_pos.2 hlr
    have hq : 0 ≤ 1-η := by linarith
    have hpF : p ∈ F := hS _ hu.1
    have side (q : ℝ) (a : η ≤ q) (b : q ≤ 1-η) :
        η*δ ≤ q*(r-l) ∧ (1-η)^d*(q*(r-l)) ≤ δ := by
      constructor
      · calc _ ≤ η*(r-l) := by gcongr
          _ ≤ _ := by gcongr
      · calc _ ≤ (1-η)^d*((1-η)*(r-l)) := by gcongr
          _ = (1-η)^(d+1)*(r-l) := by ring
          _ ≤ δ := h2
    have a := side p ht.1.1 (by linarith [ht.1.2])
    have b := side (1-p) ht.1.2 (by linarith [ht.1.1])
    have e1 : l+p*(r-l)-l = p*(r-l) := by ring
    have e2 : r-(l+p*(r-l)) = (1-p)*(r-l) := by ring
    have hsub : reach F (shortSum F (leafQ η A) ν δ) d l (l+p*(r-l)) (draw n X) +
        reach F (shortSum F (leafQ η A) ν δ) d (l+p*(r-l)) r (draw n X) ≤
        reach F (shortSum F (leafQ η A) ν δ) (d+1) l r (draw n X) := by
      refine le_trans ?_ le_add_self
      exact Finset.single_le_sum (f := fun p => reach F (shortSum F (leafQ η A) ν δ) d l (l+p*(r-l)) (draw n X) +
        reach F (shortSum F (leafQ η A) ν δ) d (l+p*(r-l)) r (draw n X)) (fun _ _ => zero_le) hpF
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · refine (iht s1 hu.2.1 ht.2.1 hl k1 (by rw [e1]; exact a.1) (by rw [e1]; exact a.2) e he).imp_right fun h4 => h4.trans ?_
      exact mul_le_mul_right (le_self_add.trans hsub) _
    · refine (ihu s2 hu.2.2 ht.2.2 (hl.trans k1.le) k2 (by rw [e2]; exact b.1) (by rw [e2]; exact b.2) e he).imp_right
        fun h4 => h4.trans ?_
      exact mul_le_mul_right (le_add_self.trans hsub) _

end OracleCount.NoFloor
