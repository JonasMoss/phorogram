module

public import SampleMenu.Total
public import SampleMenu.Crude

/-! # One error for all menus

`menu_uniform`: the least losses on the menus of all placements close to r differ by one random
error with a small mean. `menu_crude`: one random variable with a bounded second moment bounds the
least losses on the menus of all placements. The placement may depend on the sample. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c l w : ℝ} {G : ℕ → ℕ}

/-- Bins of width between 2 w and 4 w. -/
theorem bins_exist (hw : 0 < w) {N : ℕ} (hN : 0 < N) (h10 : 10*w ≤ 1/N) :
    ∃ B : ℕ, 0 < B ∧ 2*w ≤ 1/((N*B:ℕ):ℝ) ∧ 1/((N*B:ℕ):ℝ) ≤ 4*w := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : 5 ≤ 1/(2*w*N) := by
    rw [le_div_iff₀ hN'] at h10
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 := Nat.floor_le (show 0 ≤ 1/(2*w*N) by linarith)
  have h3 := Nat.lt_floor_add_one (1/(2*w*N))
  set B := ⌊1/(2*w*N)⌋₊
  have h4 : 4 < (B:ℝ) := by linarith
  have h5 : 0 < B := by exact_mod_cast (by linarith : (0:ℝ) < B)
  refine ⟨B, h5, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ (by positivity)]
    push_cast; linarith
  · rw [div_lt_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : 0 < w * N := by positivity
    nlinarith

/-- The indices of the bins in the blocks outside A. -/
def outside (N B : ℕ) (A : Finset ℕ) : Finset ℕ :=
  ((Finset.range N \ A) ×ˢ Finset.range B).image fun p => p.1*B + p.2

theorem outside_inj (N B : ℕ) (A : Finset ℕ) : Set.InjOn (fun p : ℕ × ℕ => p.1*B + p.2)
    (((Finset.range N \ A) ×ˢ Finset.range B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p hp q hq h
  have h1 := Finset.mem_range.1 (Finset.mem_product.1 hp).2
  have h2 := Finset.mem_range.1 (Finset.mem_product.1 hq).2
  dsimp only at h
  have hB : 0 < B := by omega
  have e1 : (p.1*B + p.2)/B = p.1 := by
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt h1, add_zero]
  have e2 : (q.1*B + q.2)/B = q.1 := by
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt h2, add_zero]
  have e3 : p.1 = q.1 := by rw [← e1, ← e2, h]
  refine Prod.ext e3 ?_
  rw [e3] at h; omega

theorem outside_sub (N B : ℕ) (A : Finset ℕ) : outside N B A ⊆ Finset.range (N*B) := by
  intro i hi
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  have h3 := Finset.mem_range.1 (Finset.mem_sdiff.1 h1).1
  have h4 := Finset.mem_range.1 h2
  refine Finset.mem_range.2 ?_
  calc p.1*B + p.2 < p.1*B + B := by omega
    _ = (p.1+1)*B := by ring
    _ ≤ N*B := Nat.mul_le_mul_right B h3

theorem outside_card (N B : ℕ) (A : Finset ℕ) :
    (outside N B A).card = (Finset.range N \ A).card * B := by
  rw [outside, Finset.card_image_of_injOn (outside_inj N B A), Finset.card_product,
    Finset.card_range]

theorem crudeSum_eq (g : ℝ → ℝ) (n N B : ℕ) (w : ℝ) (χ : ℕ → ℝ) (A : Finset ℕ) :
    crudeSum g n N B w χ A =
      ∑ i ∈ outside N B A, (χ i + winBias g n w ((i:ℝ)/((N*B:ℕ):ℝ))) := by
  rw [outside, Finset.sum_image (outside_inj N B A), Finset.sum_product, crudeSum]

/-- The conditions of `few_bins` for the points of a grid. -/
theorem grid_cond {L : ℕ} (hL : 0 < L) (h : 2*w ≤ 1/(L:ℝ)) {i : ℕ} (hi : i < L) :
    (i:ℝ)/L ≤ (i:ℝ)/L ∧ (i:ℝ)/L ≤ 1 ∧ (i:ℝ)/L + 8*w ≤ ((i:ℝ)+4)/L := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  refine ⟨le_rfl, (div_le_one hL').2 (by exact_mod_cast hi.le), ?_⟩
  have e : ((i:ℝ)+4)/L = (i:ℝ)/L + 4*(1/L) := by ring
  rw [e]; linarith

/-- **A crude bound for all placements.** -/
theorem menu_crude (hD : Dens f g) (hc : 0 < c) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧
      Integrable U (iidLaw (densLaw f) n) ∧
      Integrable (fun X => U X ^ 2) (iidLaw (densLaw f) n) ∧
      ∫ X, U X ^ 2 ∂iidLaw (densLaw f) n ≤ C * cb n ^ 2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ s, Placement s c →
        n * knotLoss f X (placed s (G n)) ≤ U X := by
  obtain ⟨M, hM, hfew⟩ := few_bins hD
  obtain ⟨T₁, hT₁, hsize⟩ := sizes hc hl hG
  have hS := supBd_pos g
  let β : ℝ := 64*(2/(c*l))^2 * (4*supBd g)
  have hβ : 0 ≤ β := by positivity
  let L₀ : ℝ := c*(l+1)
  have hL₀ : 0 < L₀ := by positivity
  refine ⟨2*(L₀^2*M) + 2*β^2, ?_⟩
  have hw0 : Tendsto (fun n => 1/(c*G n)) atTop (𝓝 0) :=
    ((crit_atTop hl hG).const_mul_atTop hc).const_div_atTop 1
  have hw1 := (hw0.const_mul 8).const_mul (supBd g)
  rw [mul_zero, mul_zero] at hw1
  have hw2 := hw0.const_mul 10
  rw [mul_zero] at hw2
  filter_upwards [hsize T₁ le_rfl, hw1.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hw2.eventually_le_const one_pos, ((count_atTop hl hG).atTop_div_const hc).eventually_ge_atTop 1]
    with n sz h1 h2 h3
  have := hD.prob
  have hn : 0 < n := by have := sz.two; omega
  have hcb := cb_pos hn
  have hGr : (0:ℝ) < G n := by exact_mod_cast sz.G_pos
  set w := 1/(c*G n) with hwd
  have hw : 0 < w := by positivity
  have hnw : 1 ≤ n * w := h3.trans_eq (by rw [hwd]; field_simp)
  obtain ⟨B, hB, b1, b2⟩ := bins_exist hw one_pos (by simpa using h2)
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hBr : (B:ℝ) ≤ L₀ * cb n := by
    have h4 : 2*w*B ≤ 1 := by
      rw [le_div_iff₀ (by push_cast; positivity)] at b1
      push_cast at b1; linarith
    have h5 : 2 * (B:ℝ) ≤ c * G n := by
      have : 2*w*B = 2*B/(c*G n) := by rw [hwd]; ring
      rw [this, div_le_one (by positivity)] at h4
      exact h4
    have := mul_le_mul_of_nonneg_left sz.up hc.le
    simp only [L₀]; linarith
  obtain ⟨χ, c0, c1, c2, -⟩ := hfew n (1*B) w 1 0 (fun i => (i:ℝ)/((1*B:ℕ):ℝ)) sz.two hw hnw h1
    (by omega) (fun i hi => grid_cond (by omega) b1 hi) one_pos
  have hsi : Integrable (fun X => ∑ i ∈ Finset.range B, χ i X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i _ => (c2 i).1
  have hsq : Integrable (fun X => (B:ℝ) * ∑ i ∈ Finset.range B, χ i X ^ 2)
      (iidLaw (densLaw f) n) := (integrable_finsetSum _ fun i _ => (c2 i).2.1).const_mul _
  have hle (X : Fin n → ℝ) : (∑ i ∈ Finset.range B, χ i X + β * cb n)^2 ≤
      2 * ((B:ℝ) * ∑ i ∈ Finset.range B, χ i X ^ 2) + 2*(β*cb n)^2 := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range B) (f := fun i => χ i X)
    rw [Finset.card_range] at h4
    nlinarith [sq_nonneg (∑ i ∈ Finset.range B, χ i X - β * cb n)]
  have hbd : Integrable (fun X => 2 * ((B:ℝ) * ∑ i ∈ Finset.range B, χ i X ^ 2) +
      2*(β*cb n)^2) (iidLaw (densLaw f) n) := (hsq.const_mul 2).add (integrable_const _)
  have hU2 : Integrable (fun X => (∑ i ∈ Finset.range B, χ i X + β * cb n)^2)
      (iidLaw (densLaw f) n) := by
    refine hbd.mono' ((hsi.aestronglyMeasurable.add aestronglyMeasurable_const).pow 2)
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X
  refine ⟨fun X => ∑ i ∈ Finset.range B, χ i X + β * cb n, fun X => add_nonneg
    (Finset.sum_nonneg fun i _ => c0 i X) (by positivity), hsi.add (integrable_const _), hU2,
    ?_, ?_⟩
  · refine (integral_mono hU2 hbd hle).trans ?_
    have e := integral_add (hsq.const_mul 2) (integrable_const (μ := iidLaw (densLaw f) n)
      (2*(β*cb n)^2))
    rw [integral_const, probReal_univ, one_smul] at e
    refine e.trans_le ?_
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => (c2 i).2.1]
    have h4 : ∑ i ∈ Finset.range B, ∫ X, χ i X ^ 2 ∂iidLaw (densLaw f) n ≤ B * M := by
      refine (Finset.sum_le_card_nsmul _ _ M fun i _ => (c2 i).2.2).trans_eq ?_
      rw [Finset.card_range, nsmul_eq_mul]
    have hM0 : 0 ≤ M := by linarith
    calc _ ≤ 2*((B:ℝ)*(B*M)) + 2*(β*cb n)^2 := by gcongr
      _ = 2*((B:ℝ)^2*M) + 2*(β*cb n)^2 := by ring
      _ ≤ 2*((L₀*cb n)^2*M) + 2*(β*cb n)^2 := by gcongr
      _ = _ := by ring
  · filter_upwards [c1] with X hX s hs
    obtain ⟨p, hp, hpm, he⟩ := hs.exists_mesh hc sz.G_pos
    rw [he]
    have h4 := sample_upper (f := f) (g := g) (X := X) (χ := fun i => χ i X) (A := ∅) (ε := 0)
      (m := fun _ => 0) (d := fun _ => 0) (V := fun _ => 0) (Φ := fun _ => 0) (χ' := fun _ => 0)
      hD.cont hp one_pos (Finset.empty_subset _)
      (fun i hi => placed_gap hs hc sz.G_pos hp hpm hwd hi) hw hB b1 b2 hX (by simp) (by simp)
      (by simp)
    refine h4.trans ?_
    rw [crudeSum]
    simp only [Finset.sum_empty, mul_zero, add_zero, zero_add, Finset.sdiff_empty,
      Finset.range_one, Finset.sum_singleton, zero_mul]
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    have h5 := overlap (e := fun t => g t ^ 2) (fun t => sq_nonneg _) (hD.sq) (L := 1*B) (by omega)
      (x := fun i => (i:ℝ)/((1*B:ℕ):ℝ)) (y := fun i => winEnd w ((i:ℝ)/((1*B:ℕ):ℝ))) fun i hi => by
        obtain ⟨-, h6, h7⟩ := grid_cond (by omega) b1 hi
        exact ⟨le_rfl, le_min h6 (by linarith), min_le_min le_rfl h7⟩
    simp only [winBias]
    rw [← Finset.mul_sum]
    rw [one_mul] at h5
    have h7 : (n:ℝ) * (8*w)^2 ≤ 64*(2/(c*l))^2 * cb n := by
      have := sz.sq hc hl
      rw [← hwd] at this
      linarith
    have h8 : 4 * ∫ t in (0:ℝ)..1, g t ^ 2 ≤ 4 * supBd g := by unfold supBd; linarith
    have h9 : 0 ≤ (n:ℝ) * (8*w)^2 := by positivity
    calc _ ≤ (n:ℝ) * (8*w)^2 * (4 * supBd g) := mul_le_mul_of_nonneg_left
          (by simpa only [one_mul] using h5.trans h8) h9
      _ ≤ 64*(2/(c*l))^2 * cb n * (4 * supBd g) := by gcongr
      _ = _ := by simp only [β]; ring

end OracleCount.SampleMenu
