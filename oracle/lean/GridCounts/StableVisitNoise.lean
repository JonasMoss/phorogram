module
public import GridCounts.StableSlideNoise
public import GridCounts.StableCellNoise
import Mathlib.Tactic

/-! # Noise from a visited cell to the next right endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Control both consecutive cells by the selection estimate, once with
no offset and once shifted by one cell width. The test covers every
lattice site in the occupied cell, whether or not the route uses it.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitCellNoise (u D K : ℝ) (W : ℝ → ℝ) (i : ℕ) :=
  ∃ b ∈ latticeSites 0 u ∩ Set.Ico (i*D) (i*D+D), K*√D < |W (i*D+2*D) - W b|

theorem visitCellNoise.cover {u D r : ℝ} {M i : ℕ} {W : ℝ → ℝ}
    (hD : 0 < D) (hm : D = M*u) (h : visitCellNoise u D (3*r) W i) :
    cellOsc u (0+i*D) D r W ∨ cellOsc u (D+i*D) D r W := by
  obtain ⟨b,⟨hb,hl,hr⟩,hlarge⟩ := h
  have h₁ : i*D+D ∈ latticeSites 0 u := by
    refine ⟨((i:ℤ)+1)*M,?_⟩
    rw [hm]
    push_cast
    ring
  have h₂ : i*D+2*D ∈ latticeSites 0 u := by
    refine ⟨((i:ℤ)+2)*M,?_⟩
    rw [hm]
    push_cast
    ring
  rw [zero_add,add_comm D]
  by_contra! hc
  have h₃ : |W b - W (i*D)| < r*√D :=
    lt_of_not_ge fun he => hc.1 ⟨b,⟨hb,hl,hr.le⟩,he⟩
  have h₄ : |W (i*D+D) - W (i*D)| < r*√D :=
    lt_of_not_ge fun he => hc.1 ⟨_,⟨h₁,by linarith,le_rfl⟩,he⟩
  have h₅ : |W (i*D+2*D) - W (i*D+D)| < r*√D :=
    lt_of_not_ge fun he => hc.2 ⟨_,⟨h₂,by linarith,by linarith⟩,he⟩
  rw [abs_sub_comm] at h₃
  linarith only [hlarge,h₃,h₄,h₅,abs_sub_le (W (i*D+2*D)) (W (i*D+D)) (W b),
    abs_sub_le (W (i*D+D)) (W (i*D)) (W b)]

theorem stable_visit_noise_rate {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ A : ℝ, 1 ≤ A → ∃ K > (0:ℝ), K ≤ C*A ∧
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {D : ℝ} {M : ℕ}, 0 < D → D ≤ δ → D = M*u →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) y m →
            (((occupiedCells D y m).filter (visitCellNoise u D K (linePath p))).card:ℝ) ≤ (C/A)/√D := by
  obtain ⟨C,hC,hsel⟩ := stable_cell_select hR (half_pos hq)
  refine ⟨180+2*C,by positivity,?_⟩
  intro A hA
  have hA₀ := zero_lt_one.trans_le hA
  let J := ⌈A⌉₊
  have hJ : A ≤ (2:ℝ)^J := by
    refine (Nat.le_ceil A).trans ?_
    exact_mod_cast (Nat.lt_two_pow_self (n:=J)).le
  let r := 20*((J:ℝ)+1)
  refine ⟨3*r,by unfold r; positivity,?_,1/2^(2*J),by positivity,?_⟩
  · unfold r J
    linarith only [Nat.ceil_lt_add_one hA₀.le,hA,mul_pos hC hA₀]
  filter_upwards [hsel,self_mem_nhdsWithin] with u hsel hu k hk hl hr D M hD hd hm
  change 0 < u at hu
  let T (p : Path × Path) (y : ℕ → ℝ) (m : ℕ) (a : ℝ) :=
    (occupiedCells D y m).filter fun i : ℕ => cellOsc u (a+i*D) D r (linePath p)
  have sel (a : ℝ) : ∃ E : Set (Path × Path), lineLaw.real E ≤ q/2 ∧ ∀ p ∉ E,
      ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) y m →
        ((T p y m a).card:ℝ) ≤ C/(2^J*√D) := by
    have hs : cellSmall a D J (fun i => {W | cellNoise u (a+i*D) D r 1 W}) := by
      simpa only [Nat.cast_one,one_mul] using cellNoise_small (n:=1) (r:=r) (J:=J)
        hu hD (by simpa only [Nat.cast_one,one_mul] using slide_exp J) a
    obtain ⟨E,hE,h⟩ := hsel k hk hl hr D hD J ((le_div_iff₀ (by positivity)).mp hd) a _ hs
    refine ⟨E,hE,?_⟩
    intro p hp y m hy
    refine h p hp hy _ (filter_subset _ _) ?_
    intro i hi
    change cellNoise u (a+i*D) D r 1 (slopeTrace (a+i*D) (a+((i:ℝ)+1)*D) p)
    refine ⟨0,zero_lt_one,?_⟩
    rw [Nat.cast_zero,zero_mul,add_zero,add_one_mul,← add_assoc,
      cellOsc_trace le_rfl le_rfl]
    exact (mem_filter.mp hi).2
  obtain ⟨E,hE,he⟩ := sel 0
  obtain ⟨F,hF,hf⟩ := sel D
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp y m hy
  have hs : (occupiedCells D y m).filter (visitCellNoise u D (3*r) (linePath p)) ⊆
      T p y m 0 ∪ T p y m D := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_union.mpr ((h.cover hD hm).imp (fun h => mem_filter.mpr ⟨hi,h⟩)
      (fun h => mem_filter.mpr ⟨hi,h⟩))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  refine hc.trans ((add_le_add (he p (fun h => hp (.inl h)) hy)
    (hf p (fun h => hp (.inr h)) hy)).trans ?_)
  rw [← add_div,← div_div]
  exact div_le_div_of_nonneg_right
    (div_le_div₀ (by positivity) (by linarith) hA₀ hJ) (sqrt_nonneg D)

theorem stable_visit_noise {R q ε : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hε : 0 < ε) :
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {D : ℝ} {M : ℕ}, 0 < D → D ≤ δ → D = M*u →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) y m →
            (((occupiedCells D y m).filter (visitCellNoise u D K (linePath p))).card:ℝ) ≤ ε/√D := by
  obtain ⟨C,hC,h⟩ := stable_visit_noise_rate hR hq
  let A := max 1 (C/ε)
  have hA : 1 ≤ A := le_max_left _ _
  have he : C/A ≤ ε := (div_le_iff₀' (zero_lt_one.trans_le hA)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀' hε).mp (le_max_right _ _))
  obtain ⟨K,hK,_,δ,hδ,hw⟩ := h A hA
  refine ⟨K,hK,δ,hδ,?_⟩
  filter_upwards [hw] with u hw k hk hl hr D M hD hd hm
  obtain ⟨E,hE,h'⟩ := hw k hk hl hr hD hd hm
  exact ⟨E,hE,fun p hp _ _ hy => (h' p hp hy).trans
    (div_le_div_of_nonneg_right he (sqrt_nonneg D))⟩

end OracleCount.GridCone
