module
public import GridCounts.StableSignedHit
public import GridCounts.StableCellBudget
public import GridCounts.StableScale
public import GridCounts.JumpTruncate
import Mathlib.Tactic

/-! # Mean number of doubled cells forced at a signed price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each lattice route uses at most one bin per edge, so every signed
optimizer is near optimal at zero on a fine enough mesh. Each of its
occupied cells witnesses at most two of the forced intervals.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u R β D : ℝ} {k m : ℕ} {y : ℕ → ℝ} {p : Path × Path}

private theorem lattice_route_bound (hu : 0 < u) (hy : Route (latticeSites 0 u) 0 (u*k) y m) :
    (m:ℝ) ≤ k := by
  have h : ∑ _i ∈ range m, u ≤ ∑ i ∈ range m, (y (i+1)-y i) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    exact lattice_sep 0 hu _ (hy.mem i hi'.le) _ (hy.mem _ hi') (hy.inc i hi')
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub,hy.left,hy.right,sub_zero,mul_comm u] at h
  exact le_of_mul_le_mul_right h hu

theorem signedHit_near (hu : 0 < u) (hr : (k:ℝ)*u ≤ R)
    (ht : 4*R ≤ (1/u)^((1:ℝ)/5)) (hβ : |β| ≤ 1)
    (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) y m) :
    turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) y m := by
  obtain ⟨x,j,hx,_,he⟩ := mem_routeCosts.mp (hy.minimum (P:=fun _ _ => True) trivial
    (sampleSites_finite 0 0 (u*k) hu) (fee (linePath p) id 0)).1
  have hc := hb.best x j (hx.left.trans hy.left.symm) (hx.right.trans hy.right.symm) hx.mem hx.inc
  rw [fee_path_price,fee_path_price _ _ (linePrice u β),he] at hc
  have hd : |(j:ℝ)-m| ≤ k :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (lattice_route_bound hu hx),
      (sub_le_self _ (Nat.cast_nonneg _)).trans (lattice_route_bound hu hy)⟩
  have hf : ((j:ℝ)-m)*linePrice u β ≤ 1/4 := by
    unfold linePrice
    rw [← mul_assoc]
    have h := (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul hd hβ (abs_nonneg _) (Nat.cast_nonneg _)))
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (u^3)^((2:ℝ)/5))).trans ?_
    rw [mul_one]
    apply le_of_mul_le_mul_left _ (show 0 < (1/u)^((1:ℝ)/5) by positivity)
    rw [mul_left_comm _ (k:ℝ),(jump_units hu rfl).2.1]
    linarith only [hr,ht]
  refine ⟨hy,?_⟩
  linarith only [hc,hf]

theorem signedHit_card {S : Set ℝ} {L v : ℝ} (hy : Route S 0 L y m)
    (hb : BestPath S (fee (linePath p) id v) y m) (hD : 0 < D) (J : Finset ℕ) :
    (J.filter fun i : ℕ => signedHit S L (i*D) (i*D+2*D) v p).card ≤
      2*(occupiedCells D y m).card := by
  let A := occupiedCells D y m
  have hsub : (J.filter fun i : ℕ => signedHit S L (i*D) (i*D+2*D) v p) ⊆
      A ∪ A.image Nat.pred := by
    intro i hi
    obtain ⟨l,hl,h₀,h₁⟩ := (mem_filter.mp hi).2 hy hb
    have hmem (n : ℕ) (hn : n*D ≤ y l) (hn' : y l < (n+1:ℝ)*D) : n ∈ A :=
      mem_image.mpr ⟨l,mem_range.mpr (Nat.lt_succ_of_le hl),Nat.floor_eq_on_Ico n _
        ⟨(le_div_iff₀ hD).mpr hn,(div_lt_iff₀ hD).mpr hn'⟩⟩
    rcases lt_or_ge (y l) ((i+1:ℝ)*D) with h|h
    · exact mem_union_left _ (hmem i h₀.le h)
    have h' := hmem (i+1) (by push_cast; exact h) (by push_cast; linarith)
    exact mem_union_right _ (mem_image.mpr ⟨_,h',rfl⟩)
  rw [two_mul (occupiedCells D y m).card]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem stable_signed_hit_budget (hR : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β : ℝ, |β| ≤ 1 → ∀ D : ℝ, 0 < D → 2*D ≤ 1 → ∀ J : Finset ℕ,
        ∑ i ∈ J, lineLaw.real {p | signedHit (latticeSites 0 u) (u*k) (i*D) (i*D+2*D)
          (linePrice u β) p} ≤ C/√D := by
  obtain ⟨C,hC,h⟩ := stable_cell_mean hR
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop (4*R)]
    with u h hu ht k hk hl hr β hβ D hD hd J
  change 0 < u at hu
  obtain ⟨V,hi,he,ha⟩ := h k hk hl hr D hD (by linarith only [hR,hd])
  let E (i : ℕ) := {p | signedHit (latticeSites 0 u) (u*k) (i*D) (i*D+2*D) (linePrice u β) p}
  let f (i : ℕ) := (E i).indicator fun _ => (1:ℝ)
  have hm (i : ℕ) : MeasurableSet (E i) :=
    measurableSet_signedHit (sampleSites_finite 0 0 (u*k) hu) _ _ _
  have hj (i) (_ : i ∈ J) : Integrable (f i) lineLaw := (integrable_const _).indicator (hm i)
  have hp : ∀ᵐ p ∂lineLaw, ∑ i ∈ J, f i p ≤ 2*V p := by
    filter_upwards [ha] with p hp
    obtain ⟨y,h₀,h₁,hb⟩ := lineBins_attained hk hu β p
    have hy := hb.route h₀ h₁
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (signedHit_card hy hb hD J)
    push_cast at hc
    simp only [f,E,Set.indicator,sum_boole]
    exact hc.trans (mul_le_mul_of_nonneg_left (hp.2 (signedHit_near hu hr ht hβ hy hb))
      (by norm_num))
  have hb := integral_mono_ae (integrable_finsetSum _ hj) (hi.const_mul 2) hp
  rw [integral_finsetSum _ hj,integral_const_mul] at hb
  rw [mul_div_assoc]
  exact (sum_congr rfl fun i _ =>
    (integral_indicator_one (μ:=lineLaw) (hm i)).symm).trans_le
      (hb.trans (mul_le_mul_of_nonneg_left he (by norm_num)))

end OracleCount.GridCone
