module

public import GridH1.CountOrder

/-! # Occupied counts on grids with at most n^{1/3} cells

Using every grid cell gives expected loss at most (∫ |f'|² + 1)/G². The lower loss
bound for few bins then applies even to bounded G, since every nonempty sample
in (0,1) occupies at least one bin. The density may have zeros. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ}

/-- A majorant of G² times the loss of the partition into grid cells. -/
theorem grid_cells_cheap (h : Dens f g) {n G : ℕ} (hG : 0 < G) (hGn : (G:ℝ)^3 ≤ n) :
    ∃ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) ∧ Integrable D (iidLaw (densLaw f) n) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ (∫ x in (0:ℝ)..1, g x ^ 2) + 1 ∧
      ∀ X, ∃ C, PartitionOn (OnGrid G) C ∧ (G:ℝ)^2*lossOf f X C ≤ D X := by
  have := h.prob
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hGn
  have hn : 0 < n := by exact_mod_cast hn'
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let x (i : ℕ) := (i:ℝ)/G
  have h0 : x 0 = 0 := by simp [x]
  have h1 : x G = 1 := div_self hG'.ne'
  have hw (i) : x (i+1) - x i = 1/G := by unfold x; push_cast; ring
  have hv (i) (hi : i ∈ Finset.range G) :=
    h.mass_var hn (l := x i) (r := x (i+1)) (by unfold x; positivity)
      (sub_nonneg.mp (by rw [hw]; positivity))
      ((div_le_one hG').mpr (by exact_mod_cast Finset.mem_range.mp hi))
  let V (X : Fin n → ℝ) := ∑ i ∈ Finset.range G, massErr f X (x i) (x (i+1))^2
  have hi : Integrable V (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => (hv i hi).1
  refine ⟨fun X => Γ + (G:ℝ)^3*V X, fun X => by unfold V; positivity,
    (integrable_const _).add (hi.const_mul _), ?_, fun X => ?_⟩
  · have hm : ∫ X, V X ∂iidLaw (densLaw f) n ≤ 1/n := by
      unfold V
      rw [integral_finsetSum _ fun i hi => (hv i hi).1]
      refine (Finset.sum_le_sum fun i hi => (hv i hi).2).trans_eq ?_
      rw [← Finset.sum_div, Finset.sum_range_sub (fun i => prim f (x i)), h0, h1,
        h.prim_one, prim_zero, sub_zero]
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_)
    rw [← mul_div_assoc, mul_one, div_le_one hn']
    exact hGn
  · obtain ⟨C, hC, hl⟩ := knots_patch h X hG (a := fun i => i) G
      (fun i _ => Nat.lt_succ_self i) (fun _ hi => hi)
    change Patch _ (x 0) (x G) C at hC
    rw [h0, h1] at hC
    refine ⟨C, ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩,
      (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_eq ?_⟩
    have e : Γ = ∑ i ∈ Finset.range G, ∫ z in x i..x (i+1), g z ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => h.sq _ _, h0, h1]
    dsimp only [V]
    rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (G:ℝ)^2*((x (i+1) - x i)^2*(∫ z in x i..x (i+1), g z ^ 2) +
      massErr f X (x i) (x (i+1))^2/(x (i+1) - x i)) = _
    rw [hw]
    field_simp

private theorem lower_grid_cells (h : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    0 < G → (G:ℝ) ≤ (n:ℝ)^(1/3:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*G} ≤ δ := by
  obtain ⟨a, ha, hfew⟩ := few_bins_loss h hne
  let K := (∫ x in (0:ℝ)..1, g x ^ 2) + 1
  have hK : 0 < K := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one' ℝ)
      fun x => sq_nonneg (g x)
    unfold K; positivity
  let b := 2*K/δ
  have hb : 0 < b := by positivity
  refine ⟨√(a/b)/3, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn G hG hGn
  have hcube : (G:ℝ)^3 ≤ n := by rw [(cube_scale n).2.1]; gcongr
  obtain ⟨D, hD0, hDi, hDm, hDc⟩ := grid_cells_cheap h hG hcube
  refine dens_markov h (E := univ) (by simp; positivity) hDi hD0 hb
    (hDm.trans_eq (by change K = δ/2*b; unfold b; field_simp)) ?_
  filter_upwards [h.reg n] with X hX _ hDX
  obtain ⟨B, hB, hcount, hne'⟩ := min_no_empty h.cont X hG
  obtain ⟨m, t, s⟩ := hB.1.gridSeq hG
  have hm : (m:ℝ) ≤ 3*gridMinOf f G X := by
    let i : Fin n := ⟨0, hn⟩
    obtain ⟨e, he, hi⟩ := hB.1.covers _ (Ioo_subset_Ico_self (hX.mem i))
    have ho : 0 < occupied X B := by
      rw [occupied, Finset.card_pos]
      refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
      rw [sampleMass_card]
      exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)) (by positivity)
    have := seq_le_twice s hG X hne'
    rw [hcount]
    exact_mod_cast (show m ≤ 3*occupied X B by omega)
  obtain ⟨C, hC, hl⟩ := hDc X
  have hfit : (G:ℝ)^2*lossOf f X B ≤ b :=
    ((mul_le_mul_of_nonneg_left (gridFit_lossOf h.cont hB hC) (sq_nonneg _)).trans hl).trans hDX.le
  have hlow := hfew n X B hB.1.free m (s.pos hG) (seq_card s)
  have hbound : √(a/b)*G ≤ m := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.cast_nonneg m) ?_
    refine le_of_mul_le_mul_right ?_ hb
    calc (√(a/b)*G)^2*b = a*G^2 := by
          rw [mul_pow, sq_sqrt (by positivity)]
          field_simp
      _ ≤ (m:ℝ)^2*lossOf f X B*G^2 := mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
      _ = (m:ℝ)^2*(G^2*lossOf f X B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfit (sq_nonneg _)
  linarith

/-- Uniform lower bound in probability on the least occupied count for coarse grids. -/
theorem grid_small_all_probability (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    0 < G → (G:ℝ) ≤ (n:ℝ)^(1/3:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*G} ≤ δ := by
  obtain ⟨x, hx, hx'⟩ := hne
  have h1 := lower_grid_cells h.dens ⟨x, hx, by rwa [ext_eq hx]⟩ hδ
  simpa only [(ext_counts f _ _).1, h.law_ext] using h1

end OracleCount.GridH1
