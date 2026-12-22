module

public import GridCounts.Visited
public import GridCounts.Levels
public import Count.Comparator
public import Count.UpperScale

/-! Knots on the grid. The number of blocks of D grid cells that contain a
knot of a minimizer has mean at most a constant times √(n^{1/3} G/D) + 1. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem visited_trivial {B : Bins} {G m : ℕ} {g : ℕ → ℕ} (s : GridSeq B G m g) {D : ℕ} (hD : 0 < D) :
    (visited g m D:ℝ) ≤ (G:ℝ)/D+1 := by
  have h : visited g m D ≤ G/D+1 := by
    have hsub : ((Finset.range (m+1)).image fun i => g i/D) ⊆ Finset.range (G/D+1) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have h1 := s.le_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) le_rfl
      rw [s.last] at h1
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right h1))
    exact (Finset.card_le_card hsub).trans (Finset.card_range _).le
  have h1 : ((G/D:ℕ):ℝ) ≤ (G:ℝ)/D := Nat.cast_div_le
  have h2 : (visited g m D:ℝ) ≤ ((G/D:ℕ):ℝ)+1 := by exact_mod_cast h
  linarith

theorem visited_cells_grid {B : Bins} {G m : ℕ} {g : ℕ → ℕ} (s : GridSeq B G m g) (hG : 0 < G)
    {D N : ℕ} (hD : 0 < D) (hw : 2*width N ≤ (D:ℝ)/G) :
    visited g m D ≤ 2*((knotTimes B).image (cellOf N)).card + 2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let y (i : ℕ) : ℝ := cdf ((g i:ℝ)/G)
  let I := (Finset.range m).filter fun i => 0 < g i
  have hI {i} (hi : i ∈ I) : i < m ∧ 0 < g i :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
  have hy {i} (hi : i ∈ I) : 0 < y i := by
    have : (0:ℝ) < g i := by exact_mod_cast (hI hi).2
    unfold y cdf; positivity
  have hyk {i} (hi : i ∈ I) : cellOf N (y i) ∈ (knotTimes B).image (cellOf N) := by
    refine Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨s.mem i (hI hi).1,?_⟩,rfl⟩)
    have : (0:ℝ) < g i := by exact_mod_cast (hI hi).2
    change 0 < (g i:ℝ)/G
    positivity
  have hclose {i j} (hi : i ∈ I) (hj : j ∈ I) (he : cellOf N (y i) = cellOf N (y j)) : g j ≤ g i + D := by
    have h1 := cellOf_mem (N := N) (hy hi)
    have h2 := cellOf_mem (N := N) (hy hj)
    rw [he] at h1
    have h3 := right_sub_left N (cellOf N (y j))
    by_contra! hlt
    have hlt' : (g i:ℝ)+D < g j := by exact_mod_cast hlt
    have h4 := gridCell_intensity hG (a := g i) (b := g j) (by omega)
    have h5 : ((D:ℝ)/G)/2 < ((g j:ℝ)-g i)/(2*G) := by
      rw [div_div,div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h6 : y j - y i ≤ width N := by linarith [h1.1,h2.2]
    change _ ≤ y j - y i at h4
    linarith
  have hsub : ((Finset.range (m+1)).image fun i => g i/D) ⊆
      (((knotTimes B).image (cellOf N)).biUnion fun h =>
        (I.filter fun i => cellOf N (y i) = h).image fun i => g i/D) ∪ {0,G/D} := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases him.eq_or_lt with rfl|him
    · rw [s.last]; simp
    rcases Nat.eq_zero_or_pos (g i) with h0|h0
    · rw [h0]; simp
    · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him,h0⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,hyk hiI,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiI,rfl⟩)⟩)
  have htwo (h : ℕ) : ((I.filter fun i => cellOf N (y i) = h).image fun i => g i/D).card ≤ 2 := by
    let F := (I.filter fun i => cellOf N (y i) = h).image fun i => g i/D
    by_cases hF : F.Nonempty
    · obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image F id hF
      have hs : F ⊆ {a,a+1} := by
        intro b hb
        have h1 : a ≤ b := hmin b hb
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hi1,hi2⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
        have h2 := Nat.div_le_div_right (c := D) (hclose hi1 hj1 (hi2.trans hj2.symm))
        rw [Nat.add_div_right _ hD] at h2
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hs).trans Finset.card_le_two
    · have : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      change F.card ≤ 2
      rw [this]; simp
  calc visited g m D ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := add_le_add (Finset.card_biUnion_le.trans
        ((Finset.sum_le_card_nsmul _ _ 2 fun h _ => htwo h).trans (by rw [smul_eq_mul,mul_comm])))
        Finset.card_le_two

theorem visited_grid : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 16 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ,
    4*T ≤ (G:ℝ) → 4*G ≤ n → ∀ D : ℕ, 0 < D →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw linearLaw n ≤ A*(√(T*G/D)+1) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g →
        (visited g m D:ℝ) ≤ V X := by
  obtain ⟨A₀,hA₀,hcomp⟩ := common_comparator
  obtain ⟨A,hA,hvis⟩ := visited_cells A₀ hA₀
  refine ⟨4*A+2,by positivity,?_⟩
  intro n T hT hn G hG hGn D hD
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
      have h4 : (4:ℝ)*G ≤ n := by exact_mod_cast hGn
      have hw := width_pos (d+J)
      nlinarith
    let μ := Nat.find hex
    have hμ : 2*width (d+μ) ≤ (D:ℝ)/G := Nat.find_spec hex
    have hμJ : μ ≤ J := by
      apply Nat.find_min' hex
      rw [le_div_iff₀ hG']
      have h4 : (4:ℝ)*G ≤ n := by exact_mod_cast hGn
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

end OracleCount
