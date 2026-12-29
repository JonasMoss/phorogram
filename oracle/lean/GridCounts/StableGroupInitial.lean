module
public import GridCounts.StableDeleteRare
public import GridCounts.StableSlideWideRun
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # A suitable initial width for a group of rival knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Start at a bin of width at least b but at most half the long-bin threshold.
Deletion controls small widths and the truncated-width bound controls large ones.
-/

open Real MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def initialBad (b D : ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+2 ≤ m ∧ ¬(b ≤ y (i+1)-y i ∧ y (i+1)-y i ≤ D/2)

private theorem initialBad_cover {s b D Z : ℝ} (hb : b ≤ s) (hZ : Z ≤ D/2)
    (W : ℝ → ℝ) (a : ℝ) (y : ℕ → ℝ) (m : ℕ) :
    initialBad b D y m ⊆ deleteExceptions W s a y m ∪ wideStarts Z 1 y m := by
  intro i hi
  obtain ⟨hi,hi',h⟩ := mem_filter.mp hi
  rcases lt_or_ge (y (i+1)-y i) b with hl|hl
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl (hl.le.trans hb)⟩)
  have hw := hZ.trans_lt (lt_of_not_ge (fun he => h ⟨hl,he⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨hi,i,i+1,by omega,by omega,by omega,
    by omega,by omega,hw⟩)

theorem stable_initial_width {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let b := 1/((2:ℝ)^(80*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄,
            turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) y m →
            ((initialBad b D y m).card:ℝ) ≤ ε*L*t := by
  obtain ⟨a,ha,g,hg,h₁⟩ := stable_delete hR (half_pos hε) (half_pos hq)
  obtain ⟨K,hK,h₂⟩ := stable_wide_starts hR (half_pos hq)
  have hR' := zero_lt_one.trans_le hR
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  refine ⟨min g 1,lt_min hg one_pos,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hpow.eventually_ge_atTop (1/a^2),
    hpow.eventually_ge_atTop (K/(ε/2))] with d hd ha' hK'
  filter_upwards [h₁,h₂,stable_large_scale.eventually_ge_atTop (2^d),
    Ioo_mem_nhdsGT (show (0:ℝ) < (1/4)/R by positivity)] with u h₁ h₂ ht hu k hk hl hr
  intro t L D b
  have hu₀ := hu.1
  have ht₀ : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hb : b ≤ a^2/t^2 := by
    unfold b
    rw [← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (sq_nonneg _)
    exact (div_le_iff₀' (sq_pos_of_pos ha)).mp
      (ha'.trans (pow_le_pow_right₀ (by norm_num) (show d ≤ 80*d by omega)))
  let Z := ((2:ℝ)^d/t)^2
  have hZ : Z ≤ D/2 := by
    unfold Z D
    rw [div_pow,← pow_mul,div_right_comm _ (t^2) 2]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ k hk hl hr Z (by unfold Z; positivity)
    (pow_le_one₀ (by positivity) ((div_le_one ht₀).mpr ht))
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp y m hy
  have hsmall := he p (fun h => hp (Or.inl h))
    (hy.mono (by gcongr; exact min_le_left _ _))
  have htol : min g 1*L*u ≤ 1/4 := calc
    _ ≤ 1*R*u := by gcongr; exact min_le_right _ _
    _ ≤ _ := by rw [one_mul]; exact ((lt_div_iff₀' hR').mp hu.2).le
  have hlarge := hf p (fun h => hp (Or.inr h)) 1 one_pos (hy.mono htol)
  unfold Z at hlarge
  rw [Nat.cast_one,mul_one,sqrt_sq (by positivity),div_div_eq_mul_div,mul_div_right_comm] at hlarge
  have hK'' : K/2^d ≤ ε/2 :=
    (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' (half_pos hε)).mp hK')
  have hlarge' := hlarge.trans (mul_le_mul_of_nonneg_right
    (hK''.trans (le_mul_of_one_le_right (half_pos hε).le hl)) ht₀.le)
  have hcnt := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card
    (initialBad_cover hb hZ (linePath p) (a/t^2) y m)).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcnt
  exact hcnt.trans ((add_le_add hsmall hlarge').trans_eq (by ring))

end OracleCount.GridCone
