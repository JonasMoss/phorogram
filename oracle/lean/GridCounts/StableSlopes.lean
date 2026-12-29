module
public import GridCounts.StablePruneSlope
public import GridCounts.StableVariationLimit
import Mathlib.Tactic

/-! # Uniform slope stability of all near paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The exceptional set covers every overlapping pair of edges at once.
Both paths may be near optimal, with no prescribed relation between
their knot sets.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_slopes {R : ℝ} (hR : 1 ≤ R) :
    ∃ c > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m i n : ℕ⦄,
            turnNear S 0 (u*k) (c*q^6*ε^5*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (c*q^6*ε^5*L*u) (linePath p) y m →
            i < j → n < m → x i < y (n+1) → y n < x (i+1) →
            |edgeSlope (linePath p) (x i) (x (i+1)) -
             edgeSlope (linePath p) (y n) (y (n+1))| ≤ ε := by
  obtain ⟨C,hC,h⟩ := stable_variation_width R hR
  obtain ⟨D,hD,ha⟩ := stable_anchor hR
  have hR₀ := zero_lt_one.trans_le hR
  let d := min D (1/R)
  let c := d / (2*(6+72*C)^5)
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun q hq hq' => ?_⟩
  filter_upwards [h,ha (q/2) (half_pos hq) (by linarith),Ioo_mem_nhdsGT
    (show (0:ℝ) < 1/4 by norm_num)] with u h ha hu k hk hl hr ε hε hε'
  obtain ⟨hu,hu'⟩ := hu
  let s := q*ε/(6+72*C)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ ε/6 := by
    unfold s
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hC hε]
  have hT : 0 < s^2 := by positivity
  have hT' : s^2 ≤ ε/6 := (pow_le_of_le_one hs.le (by linarith) (by decide : 2 ≠ 0)).trans hs'
  have hT₁ : s^2 ≤ 1 := by linarith
  have he : C * √(6*s^2) ≤ (ε/6)/2*(q/2) := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 6),sqrt_sq hs.le]
    have hs₃ : √6 ≤ (3:ℝ) := by rw [sqrt_le_iff]; norm_num
    refine le_trans (b := C*(3*s)) (by gcongr) ?_
    unfold s
    field_simp
    linarith
  obtain ⟨E,hE,hb⟩ := stable_width_tail (by positivity : 0 < ε/6) he
    (h k hk hl hr _ (by positivity) (by linarith))
  let L := (k:ℝ)*u
  have hL : 0 < L := zero_lt_one.trans_le hl
  let γ := c*q^6*ε^5*L*u
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have heq : d*(q/2)*((s^2)^2*√(s^2))*L*u = γ := by
    rw [sqrt_sq hs.le]
    unfold γ s c
    field_simp
  have hγ' : γ ≤ (s^2)^2*u := by
    rw [← heq,sqrt_sq hs.le]
    have h₁ : d*L ≤ 1 := (mul_le_mul_of_nonneg_left hr hd.le).trans
      ((le_div_iff₀ hR₀).mp (min_le_right D (1/R)))
    have h₂ : d*L*(q/2)*s ≤ 1 :=
      (mul_le_of_le_one_left hs.le ((mul_le_of_le_one_left (by positivity) h₁).trans
        (by linarith : q/2 ≤ 1))).trans (by linarith)
    calc
      _ = d*L*(q/2)*s*((s^2)^2*u) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h₂
  have hsγ : √(γ/u) ≤ s^2 := (sqrt_le_iff.mpr ⟨hT.le,(div_le_iff₀ hu).mpr hγ'⟩)
  have hγ₀ : γ ≤ 1/4 := hγ'.trans ((mul_le_of_le_one_left hu.le
    (pow_le_one₀ hT.le hT₁)).trans hu'.le)
  let Γ := D*(q/2)*((s^2)^2*√(s^2))*L*u
  have hΓ : γ ≤ Γ := by
    rw [← heq]
    unfold Γ d
    gcongr
    exact min_le_left _ _
  let F := {p | ¬commonTurns k u (s^2) Γ p}
  have hF : lineLaw.real F ≤ q/2 := ha k hk hl hr _ hT hT₁
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m i n hx hy hi hn hl' hr'
  have hf : commonTurns k u (s^2) Γ p := Classical.byContradiction fun h => hp (Or.inr h)
  have ht : commonTurns k u (s^2) γ p := fun _ _ _ _ hz hw =>
    hf (hz.mono hΓ) (hw.mono hΓ)
  have hw := hb p (fun h => hp (Or.inl h))
  exact (ht.slopes hu hγ hsγ hT hT' (fun _ _ hz => hw (hz.mono hγ₀))
    hx hy hi hn hl' hr').trans_eq (by ring)

end OracleCount.GridCone
