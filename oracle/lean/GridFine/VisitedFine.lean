module

public import GridCounts.VisitedGrid

/-! Knots on a grid of up to n^2 cells. The number of blocks of D grid cells
that contain a knot of a minimizer has mean at most a constant times
√(n^{1/3} G/D) + 1, as long as a block holds a constant number of observations
per unit of 1/n. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

theorem visited_grid_fine : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 16 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ,
    4*T ≤ (G:ℝ) → ∀ D : ℕ, 0 < D → 4*G ≤ n*D →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw linearLaw n ≤ A*(√(T*G/D)+1) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g →
        (visited g m D:ℝ) ≤ V X := by
  obtain ⟨A₀,hA₀,hcomp⟩ := common_comparator
  obtain ⟨A,hA,hvis⟩ := visited_cells A₀ hA₀
  refine ⟨4*A+2,by positivity,?_⟩
  intro n T hT hn G hG D hD hGn
  have hT' : 0 < T := by linarith
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  obtain ⟨d,J,hd,hJ,hj⟩ := upper_scales (by linarith : 2 ≤ T) hn
  have hs : Scales n T d J := ⟨hn,hd,fun j h => (hj j h).1,fun j h => (hj j h).2.1⟩
  have hwd := width_pos d
  have hd1 : width d ≤ 1/T := by
    have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero,pow_zero,sqrt_one,div_one,sqrt_le_left hT'.le,hn] at h
    rw [le_div_iff₀ hT']
    have : T^2*(width d*T) ≤ T^2*1 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hd2 : 1/(2*T) ≤ width d := by
    have h := width_mul d
    push_cast at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  by_cases hcase : 2*width d ≤ (D:ℝ)/G
  · refine ⟨fun _ => √(T*G/D)+1,integrable_const _,fun _ => by positivity,?_,?_⟩
    · have h9 : ∫ _, (√(T*G/D)+1) ∂iidLaw linearLaw n = √(T*G/D)+1 := by simp
      rw [h9]
      have := sqrt_nonneg (T*G/D)
      nlinarith
    · refine ae_of_all _ fun X B _ m g s => (visited_trivial s hD).trans ?_
      have h1 : (G:ℝ)/D ≤ T := by
        have h2 : 1/T ≤ (D:ℝ)/G := by
          have e : 2*(1/(2*T)) = 1/T := by field_simp
          linarith
        rw [div_le_div_iff₀ hT' hG'] at h2
        rw [div_le_iff₀ (by linarith)]
        linarith
      have h2 : (G:ℝ)/D ≤ √(T*G/D) := by
        apply le_sqrt_of_sq_le
        rw [mul_div_assoc,sq]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
  · push Not at hcase
    obtain ⟨Δ,hΔ,hΔ0,hΔi,hΔm,hΔa⟩ := hcomp n T hT hn
    have hex : ∃ μ, 2*width (d+μ) ≤ (D:ℝ)/G := by
      refine ⟨J,?_⟩
      rw [le_div_iff₀ hG']
      have h4 : (4:ℝ)*G ≤ n*D := by exact_mod_cast hGn
      have hw := width_pos (d+J)
      nlinarith
    let μ := Nat.find hex
    have hμ : 2*width (d+μ) ≤ (D:ℝ)/G := Nat.find_spec hex
    have hμJ : μ ≤ J := by
      apply Nat.find_min' hex
      rw [le_div_iff₀ hG']
      have h4 : (4:ℝ)*G ≤ n*D := by exact_mod_cast hGn
      have hw := width_pos (d+J)
      nlinarith
    have hμ0 : μ ≠ 0 := fun h0 => by
      rw [h0,Nat.add_zero] at hμ
      linarith
    have hμ1 : (D:ℝ)/G < 2*width (d+(μ-1)) := not_le.mp (Nat.find_min hex (by omega : μ-1 < μ))
    obtain ⟨V,hV,hV0,hVm,hVa⟩ := hvis n T d J (by linarith) hs Δ hΔ hΔ0 hΔi hΔm μ hμJ
    have hbound : T*√((2:ℝ)^μ) ≤ 2*√(T*G/D) := by
      have e : (2:ℝ)^μ*width (d+(μ-1)) = 2*width d := by
        unfold width
        rw [pow_add,show μ = (μ-1)+1 by omega,pow_succ (2:ℝ),Nat.add_sub_cancel]
        calc _ = 2*(1/2:ℝ)^d*((2:ℝ)^(μ-1)*(1/2:ℝ)^(μ-1)) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
      have h2 : (2:ℝ)^μ*(D/G) ≤ 4*(1/T) := by
        have hp : (0:ℝ) < 2^μ := by positivity
        nlinarith
      have h3 : (2:ℝ)^μ ≤ 4*G/(T*D) := by
        rw [le_div_iff₀ (by positivity)]
        rw [mul_one_div,le_div_iff₀ hT',mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ hG'] at h2
        linarith
      have e2 : T = √(T^2) := (sqrt_sq hT'.le).symm
      have e3 : (2:ℝ) = √(2^2) := (sqrt_sq (by norm_num)).symm
      calc T*√((2:ℝ)^μ) = √(T^2)*√((2:ℝ)^μ) := by rw [← e2]
        _ = √(T^2*2^μ) := (sqrt_mul (by positivity) _).symm
        _ ≤ √(2^2*(T*G/D)) := by
          apply sqrt_le_sqrt
          calc _ ≤ T^2*(4*G/(T*D)) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = _ := by field_simp; norm_num
        _ = _ := by rw [sqrt_mul (by positivity),← e3]
    refine ⟨fun X => 2*V X+2,(hV.const_mul 2).add (integrable_const _),fun X => by
      have := hV0 X; positivity,?_,?_⟩
    · rw [integral_add (hV.const_mul 2) (integrable_const _),integral_const_mul]
      have h9 : ∫ _, (2:ℝ) ∂iidLaw linearLaw n = 2 := by simp
      have h1 := mul_le_mul_of_nonneg_left hbound hA
      have h2 := sqrt_nonneg (T*G/D)
      rw [h9]
      nlinarith
    · filter_upwards [hVa,hΔa] with X hX hΔX B hB m g s
      obtain ⟨C,hC,hCL⟩ := hΔX G hG
      have hL : (n:ℝ)*totalLoss X B ≤ Δ X :=
        (mul_le_mul_of_nonneg_left (by linarith [hB.bound C hC]) hn0.le).trans hCL
      have h1 := hX (OnGrid G) B hB.valid hL
      have h2 : (visited g m D:ℝ) ≤ 2*(((knotTimes B).image (cellOf (d+μ))).card:ℝ)+2 := by
        exact_mod_cast visited_cells_grid s hG0 hD hμ
      linarith

/-- Blocks of L D cells split into L blocks of D cells. -/
theorem visited_split (g : ℕ → ℕ) (m D : ℕ) {L : ℕ} (hL : 0 < L) :
    visited g m D ≤ L*visited g m (D*L) := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => x/L) ?_ L ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [Nat.div_div_eq_div_mul]
    exact Finset.mem_image_of_mem _ hi
  · intro b _
    have hsub : (((Finset.range (m+1)).image fun i => g i/D).filter fun x => x/L = b) ⊆
        Finset.Ico (b*L) (b*L+L) := by
      intro x hx
      obtain ⟨_,rfl⟩ := Finset.mem_filter.mp hx
      have h1 := Nat.div_mul_le_self x L
      have h2 := Nat.lt_div_mul_add (a := x) hL
      exact Finset.mem_Ico.mpr ⟨h1,h2⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Ico]; omega

/-- The same bound when blocks hold 1/L of the needed number of cells. -/
theorem visited_grid_split (L : ℕ) (hL : 0 < L) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 16 ≤ T →
    (n:ℝ) = T^3 → ∀ G : ℕ, 4*T ≤ (G:ℝ) → ∀ D : ℕ, 0 < D → 4*G ≤ n*(D*L) →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw linearLaw n ≤ A*(√(T*G/D)+1) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g →
        (visited g m D:ℝ) ≤ V X := by
  obtain ⟨A,hA,h⟩ := visited_grid_fine
  refine ⟨L*A,by positivity,fun n T hT hn G hG D hD hGn => ?_⟩
  obtain ⟨V,hV,hV0,hVm,hVa⟩ := h n T hT hn G hG (D*L) (by positivity) hGn
  refine ⟨fun X => L*V X,hV.const_mul _,fun X => mul_nonneg (Nat.cast_nonneg _) (hV0 X),?_,?_⟩
  · rw [integral_const_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hVm.trans ?_) (Nat.cast_nonneg _)
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hD' : (0:ℝ) < D := by exact_mod_cast hD
    have h1 : √(T*G/((D*L:ℕ):ℝ)) ≤ √(T*G/D) := by
      apply sqrt_le_sqrt
      push_cast
      apply div_le_div_of_nonneg_left (by have : 0 < T := by linarith
                                          positivity) hD'
      nlinarith
    gcongr
  · filter_upwards [hVa] with X hX B hB m g s
    have h1 := hX B hB m g s
    have h2 : (visited g m D:ℝ) ≤ L*(visited g m (D*L):ℝ) := by
      exact_mod_cast visited_split g m D hL
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))

end OracleCount.GridFine
