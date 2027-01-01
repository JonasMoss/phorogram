module

public import GridH1.VisitSmall

/-! # Visited dyadic cells, for curves with few cells of large energy

The estimates of `CurveCells`, `VisitCells` and `VisitSmall` in `GridH1`, with `Few` in place of a
bound for the total energy. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1

/-- Visited cells of depth d+m: their number has mean at most A T √(2^m). -/
theorem few_cells (A₀ : ℝ) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T →
    Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g → ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw (densLaw f) n) → ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J,
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(T*√((2:ℝ)^m)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧
          √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) →
        ((P.image (cellOf (d+m))).card:ℝ) ≤ V X := by
  obtain ⟨M,hM,hnode⟩ := node_factor (β := 0) le_rfl (by norm_num)
  obtain ⟨A,hA,hgood⟩ := good_few hA₀ le_rfl (by norm_num) hM hnode
  obtain ⟨R,hR,hrare⟩ := rare_leaves_at
  refine ⟨20*(A+3*R+1),by positivity,?_⟩
  intro n T d J hT hs f g hf D hD0 hDi hDm m hm
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hG (i : ℕ) : ∃ F : (Fin n → ℝ) → ℝ, i ≤ m → Integrable F (iidLaw (densLaw f) n) ∧
      (∀ X, 0 ≤ F X) ∧
      ∫ X, F X ∂iidLaw (densLaw f) n ≤ (A+3*R+1)*(T*√((2:ℝ)^i)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧
          √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) →
        ((P.image (cellOf (d+i))).card:ℝ) ≤
          2*F X + 1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ) := by
    by_cases hi : i ≤ m
    swap
    · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
    obtain ⟨U,hU,hU0,hUm,hUa⟩ := hgood n T d J hT hs hf D hD0 hDi hDm i (hi.trans hm)
      (Finset.range (2^(d+i))) 1 1 one_pos (by simp) le_rfl
    obtain ⟨E,hE1,hE2,hE3⟩ := quiet_events_at (N := d+i) (le_refl (1:ℝ)) hT' hs.cube (hs.count i (hi.trans hm))
    obtain ⟨Z,hZ,hZ0,hZm,hZa⟩ := hrare n (d+i) hn 1 le_rfl E hE1 hE2 hf
    refine ⟨fun X => U X + Z X + T/5,fun _ => ⟨(hU.add hZ).add (integrable_const _),
      fun X => by have := hU0 X; have := hZ0 X; positivity,?_,?_⟩⟩
    · have e1 : ∫ X, (U X+Z X+T/5) ∂iidLaw (densLaw f) n = (∫ X, (U X+Z X) ∂iidLaw (densLaw f) n) +
          ∫ _, T/5 ∂iidLaw (densLaw f) n := integral_add (hU.add hZ) (integrable_const _)
      change ∫ X, (U X+Z X+T/5) ∂iidLaw (densLaw f) n ≤ _
      rw [e1,integral_add hU hZ]
      have h9 : ∫ _, T/5 ∂iidLaw (densLaw f) n = T/5 := by simp
      have h1 : 1 ≤ √((2:ℝ)^i) := one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
      have h2 : log n ≤ 3*(T-1) := by
        rw [hs.cube,log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      have h3 : R*(1+log n) ≤ 3*R*T := by nlinarith
      have h4 : (3*R+1)*T*1 ≤ (3*R+1)*T*√((2:ℝ)^i) := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [Real.one_rpow] at hUm
      rw [h9]
      linarith
    · filter_upwards [hUa,hZa,hf.reg n] with X hXU hXZ hX v hv P hP
      let S := P.image (cellOf (d+i))
      have hSlt (k) (hk : k ∈ S) : k < 2^(d+i) := by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨⟨h0,h1⟩,_⟩ := hP y hy
        exact cellOf_lt h0 h1
      have hgoodS := hXU v hv (S.filter fun k => times f X ∈ E k)
        (fun k hk => Finset.mem_range.mpr (hSlt k (Finset.mem_filter.mp hk).1)) fun k hk => by
          obtain ⟨hk,hkE⟩ := Finset.mem_filter.mp hk
          have hlt := hSlt k hk
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨⟨h0,h1⟩,hk⟩ := hP y hy
          exact ⟨hlt,hE3 _ hlt _ hkE,_,cellOf_mem h0,hk⟩
      have hbadS := hXZ S hSlt
      rw [nodes_cellOf _ _ (fun y hy => (hP y hy).1.1)] at hbadS
      have hsplit := Finset.card_filter_add_card_filter_not (s := S)
        (fun k => times f X ∈ E k)
      have hsplit' : (S.card:ℝ) = ((S.filter fun k => times f X ∈ E k).card:ℝ) +
          ((S.filter fun k => times f X ∉ E k).card:ℝ) := by exact_mod_cast hsplit.symm
      have hsum : ∑ l ∈ Finset.range (d+i+1), (P.image (cellOf l)).card ≤
          2^d + (∑ j ∈ Finset.range i, (P.image (cellOf (d+j))).card) + S.card := by
        rw [Finset.sum_range_succ,Finset.sum_range_add]
        have h1 : ∑ l ∈ Finset.range d, (P.image (cellOf l)).card ≤ 2^d := by
          calc _ ≤ ∑ l ∈ Finset.range d, 2^l := by
                refine Finset.sum_le_sum fun l _ => ?_
                have h2 : P.image (cellOf l) ⊆ Finset.range (2^l) := by
                  intro k hk
                  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
                  obtain ⟨⟨h0,h1⟩,_⟩ := hP y hy
                  exact Finset.mem_range.mpr (cellOf_lt h0 h1)
                exact (Finset.card_le_card h2).trans (Finset.card_range _).le
            _ ≤ _ := by
              rw [Nat.geomSum_eq (by norm_num)]
              have := Nat.one_le_two_pow (n := d)
              omega
        exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
      have hsum' : ((∑ l ∈ Finset.range (d+i+1), (P.image (cellOf l)).card : ℕ):ℝ) ≤
          2*T + (∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ)) + S.card := by
        refine le_trans (Nat.cast_le.mpr hsum) ?_
        push_cast
        linarith [hs.root]
      have hpast : 0 ≤ ∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h5 := hU0 X
      have h6 := hZ0 X
      change (S.card:ℝ) ≤ 2*(U X+Z X+T/5) +
        1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ)
      linarith
  choose F hF using hG
  refine ⟨fun X => 2*∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*F i X,?_,?_,?_,?_⟩
  · exact (integrable_finsetSum _ fun i hi =>
      ((hF i (Finset.mem_range_succ_iff.mp hi)).1.const_mul _)).const_mul _
  · intro X
    have := Finset.sum_nonneg fun i hi => mul_nonneg (by positivity : (0:ℝ) ≤ (6/5)^(m-i))
      ((hF i (Finset.mem_range_succ_iff.mp hi)).2.1 X)
    linarith
  · rw [integral_const_mul,integral_finsetSum _ fun i hi =>
      ((hF i (Finset.mem_range_succ_iff.mp hi)).1.const_mul _)]
    simp_rw [integral_const_mul]
    have h1 : ∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*∫ X, F i X ∂iidLaw (densLaw f) n ≤
        (A+3*R+1)*T*∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*√((2:ℝ)^i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h2 := (hF i (Finset.mem_range_succ_iff.mp hi)).2.2.1
      calc _ ≤ (6/5:ℝ)^(m-i)*((A+3*R+1)*(T*√((2:ℝ)^i))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left (geometric_past m) (by positivity : 0 ≤ (A+3*R+1)*T)
    linarith
  · have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, i ≤ m → ∀ v : ℝ → ℝ,
      Few v d J (D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧
          √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) →
        ((P.image (cellOf (d+i))).card:ℝ) ≤ 2*F i X +
          1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ) := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i ≤ m
      · filter_upwards [(hF i hi).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hi h).elim
    filter_upwards [hall] with X hX v hv P hP
    exact past_sum (V := fun i => ((P.image (cellOf (d+i))).card:ℝ)) (F := fun i => F i X) m
      (fun i hi => (hF i hi).2.1 X) fun i hi => hX i hi v hv P hP

/-- Visited cells of every depth up to d+J, with one bound for all depths. -/
theorem few_cells_all {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∃ H : ℕ → (Fin n → ℝ) → ℝ, (∀ i ≤ d+J, Integrable (H i) (iidLaw (densLaw f) n) ∧
      (∀ X, 0 ≤ H i X) ∧ ∫ X, H i X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^i))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ P : Finset ℝ,
        Knots f X v P → ∀ i ≤ d+J, ((P.image (cellOf i)).card:ℝ) ≤ H i X := by
  obtain ⟨A, hA, h⟩ := few_cells A₀ hA₀
  refine ⟨A+2, by positivity, fun n T d J hT hTd hs {f g} hf D hD0 hDi hDm => ?_⟩
  have := hf.prob
  have hT' : 0 < T := by linarith
  have key (i : ℕ) (hi : i ≤ d+J) : ∃ V : (Fin n → ℝ) → ℝ,
      Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ (A+2)*(√T*√((2:ℝ)^i)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ P : Finset ℝ,
        Knots f X v P → ((P.image (cellOf i)).card:ℝ) ≤ V X := by
    have hp : 0 ≤ √T*√((2:ℝ)^i) := by positivity
    rcases lt_or_ge i d with hid | hid
    · refine ⟨fun _ => 2^i, integrable_const _, fun _ => by positivity, ?_, ?_⟩
      · rw [integral_const, probReal_univ, one_smul]
        have h1 : (2:ℝ)^i ≤ 2*(√T*√((2:ℝ)^i)) := by
          have h2 : √((2:ℝ)^i) ≤ 2*√T := by
            rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hT'.le]
            have : (2:ℝ)^i ≤ 2^d := pow_le_pow_right₀ (by norm_num) hid.le
            linarith [hs.root]
          calc (2:ℝ)^i = √((2:ℝ)^i)*√((2:ℝ)^i) := (mul_self_sqrt (by positivity)).symm
            _ ≤ 2*√T*√((2:ℝ)^i) := by gcongr
            _ = _ := by ring
        nlinarith
      · refine ae_of_all _ fun X v _ P hP => ?_
        have := Finset.card_le_card (image_cell_lt (fun y hy => (hP y hy).1) i)
        rw [Finset.card_range] at this
        change _ ≤ (2:ℝ)^i
        exact_mod_cast this
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hid
      obtain ⟨V, h1, h2, h3, h4⟩ := h n T d J hT hs hf D hD0 hDi hDm m (by omega)
      refine ⟨V, h1, h2, h3.trans ?_, h4⟩
      have h5 : T*√((2:ℝ)^m) ≤ √T*√((2:ℝ)^(d+m)) := by
        rw [pow_add, sqrt_mul (by positivity), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
        calc T = √T*√T := (mul_self_sqrt hT'.le).symm
          _ ≤ _ := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left h5 hA]
  choose! H hH using key
  refine ⟨H, fun i hi => ⟨(hH i hi).1, (hH i hi).2.1, (hH i hi).2.2.1⟩, ?_⟩
  have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, i ≤ d+J → ∀ v : ℝ → ℝ,
      Few v d J (D X) → ∀ P : Finset ℝ, Knots f X v P →
      ((P.image (cellOf i)).card:ℝ) ≤ H i X := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ≤ d+J
    · filter_upwards [(hH i hi).2.2.2] with X hX _ using hX
    · exact ae_of_all _ fun X h => (hi h).elim
  filter_upwards [hall] with X hX v hv P hP i hi using hX i hi v hv P hP

/-- The number of visited cells in a fixed set S₀ of share at most μ. -/
theorem visited_in {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ N ≤ d+J, ∀ (S₀ : Finset ℕ) (μ : ℝ), 0 < μ → μ ≤ 1 → (S₀.card:ℝ) ≤ μ*2^N →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^N)*μ^(1/8:ℝ) + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ P : Finset ℝ,
        Knots f X v P → ((P.image (cellOf N) ∩ S₀).card:ℝ) ≤ V X := by
  obtain ⟨A, hA, hall⟩ := few_cells_all hA₀
  obtain ⟨M, hM, hnode⟩ := node_factor (β := 3/20) (by norm_num) (by norm_num)
  obtain ⟨A', hA', hgood⟩ := good_few hA₀ (by norm_num) (by norm_num) hM hnode
  obtain ⟨R, hR, hvis⟩ := visited_scales
  refine ⟨2+84*A'+R+6*A, by positivity, ?_⟩
  intro n T d J hT hTd hs f g hf D hD0 hDi hDm N hN S₀ μ hμ hμ1 hS₀
  have := hf.prob
  have hT' : 0 < T := by linarith
  rcases lt_or_ge N d with hNd | hNd
  · refine ⟨fun _ => S₀.card, integrable_const _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      have h1 := few_above hT' hs.root hNd hμ hμ1 (show (1/8:ℝ) ≤ 1 by norm_num) hS₀
      have hlog : 0 ≤ log n := log_natCast_nonneg n
      have h2 : 0 ≤ (84*A'+R+6*A)*(√T*√((2:ℝ)^N)*μ^(1/8:ℝ)) := by positivity
      have h3 : 0 ≤ (2+84*A'+R+6*A)*(1+log n) := by positivity
      linarith
    · refine ae_of_all _ fun X v _ P _ => ?_
      exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNd
  have hmJ : m ≤ J := by omega
  obtain ⟨H, hH, hHa⟩ := hall n T d J hT hTd hs hf D hD0 hDi hDm
  obtain ⟨U, hU, hU0, hUm, hUa⟩ := hgood n T d J hT hs hf D hD0 hDi hDm m hmJ S₀ μ (skip μ+1)
    hμ hS₀ (by linarith [Nat.cast_nonneg (α := ℝ) (skip μ)])
  obtain ⟨V, h1, h2, h3, h4⟩ := hvis hT' hTd hs hmJ hA hA' hμ (skip_le hμ hμ1) (upper_levels hμ hμ1 _)
    hf (fun X v _ W => Few v d J (D X) ∧ W ⊆ S₀) U H hU hU0 hUm hH
    (by filter_upwards [hUa] with X hX v P W hQ S hS using hX v hQ.1 S (hS.trans hQ.2))
    (by filter_upwards [hHa] with X hX v P W hQ hP using hX v hQ.1 P hP)
  refine ⟨V, h1, h2, h3, ?_⟩
  filter_upwards [h4] with X hX v hv P hP
  have h5 := hX v P _ ⟨hv, Finset.inter_subset_right⟩ hP Finset.inter_subset_left
  exact h5.1

end OracleCount.PilotFine
