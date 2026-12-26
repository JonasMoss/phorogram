module

public import GridCounts.Visited
public import GridH1.Push

/-! # Visited dyadic cells, for curves of bounded energy

`visited_cells` in `GridCounts` with a curve in place of a partition: if a curve of bounded energy
agrees with the centered count at the points of P, then the number of dyadic cells of depth d+m that
contain a point of P has mean at most A T √(2^m). Nothing refers to the density any more, so the
bound passes to every density that is bounded below, in probability time. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

private theorem curve_cells_lin (A₀ : ℝ) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T →
    Scales n T d J → ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw linearLaw n) → ∫ X, D X ∂iidLaw linearLaw n ≤ A₀*T → ∀ m ≤ J,
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw linearLaw n ≤ A*(T*√((2:ℝ)^m)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧
          |before (sampleTimes n X) y - (n:ℝ)*y - √(n:ℝ)*v y| ≤ √(n*width (d+m))) →
        ((P.image (cellOf (d+m))).card:ℝ) ≤ V X := by
  obtain ⟨A,hA,hgood⟩ := good_cells_near A₀ hA₀
  obtain ⟨R,hR,hrare⟩ := rare_leaves
  refine ⟨20*(A+3*R+1),by positivity,?_⟩
  intro n T d J hT hs D hD hD0 hDi hDm m hm
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hG (i : ℕ) : ∃ F : (Fin n → ℝ) → ℝ, i ≤ m → Integrable F (iidLaw linearLaw n) ∧
      (∀ X, 0 ≤ F X) ∧
      ∫ X, F X ∂iidLaw linearLaw n ≤ (A+3*R+1)*(T*√((2:ℝ)^i)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧
          |before (sampleTimes n X) y - (n:ℝ)*y - √(n:ℝ)*v y| ≤ √(n*width (d+m))) →
        ((P.image (cellOf (d+i))).card:ℝ) ≤
          2*F X + 1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ) := by
    by_cases hi : i ≤ m
    swap
    · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
    obtain ⟨U,hU,hU0,hUm,hUa⟩ := hgood n T d J hT hs i (hi.trans hm) D hD hD0 hDi hDm
    obtain ⟨E,hE1,hE2,hE3⟩ := quiet_events (N := d+i) hT' hs.cube (hs.count i (hi.trans hm))
    obtain ⟨Z,hZ,hZ0,hZm,hZa⟩ := hrare n (d+i) hn E hE1 hE2
    refine ⟨fun X => U X + Z X + T/5,fun _ => ⟨(hU.add hZ).add (integrable_const _),
      fun X => by have := hU0 X; have := hZ0 X; positivity,?_,?_⟩⟩
    · have e1 : ∫ X, (U X+Z X+T/5) ∂iidLaw linearLaw n = (∫ X, (U X+Z X) ∂iidLaw linearLaw n) +
          ∫ _, T/5 ∂iidLaw linearLaw n := integral_add (hU.add hZ) (integrable_const _)
      change ∫ X, (U X+Z X+T/5) ∂iidLaw linearLaw n ≤ _
      rw [e1,integral_add hU hZ]
      have h9 : ∫ _, T/5 ∂iidLaw linearLaw n = T/5 := by simp
      have h1 : 1 ≤ √((2:ℝ)^i) := one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
      have h2 : log n ≤ 3*(T-1) := by
        rw [hs.cube,log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      have h3 : R*(1+log n) ≤ 3*R*T := by nlinarith
      have h4 : (3*R+1)*T*1 ≤ (3*R+1)*T*√((2:ℝ)^i) := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [h9]
      linarith
    · filter_upwards [hUa,hZa,linearLaw_pi_interior n] with X hXU hXZ hX v hv P hP
      let S := P.image (cellOf (d+i))
      have hSlt (k) (hk : k ∈ S) : k < 2^(d+i) := by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨⟨h0,h1⟩,_⟩ := hP y hy
        exact cellOf_lt h0 h1
      have hgoodS := hXU v hv (S.filter fun k => sampleTimes n X ∈ E k)
        fun k hk => by
          obtain ⟨hk,hkE⟩ := Finset.mem_filter.mp hk
          have hlt := hSlt k hk
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨⟨h0,h1⟩,hk⟩ := hP y hy
          exact ⟨hlt,hE3 _ hlt _ hkE,_,cellOf_mem h0,hk.trans (sqrt_le_sqrt
            (mul_le_mul_of_nonneg_left (width_anti.antitone (Nat.add_le_add_left hi d)) hn0.le))⟩
      have hbadS := hXZ S hSlt
      rw [nodes_cellOf _ _ (fun y hy => (hP y hy).1.1)] at hbadS
      have hsplit := Finset.card_filter_add_card_filter_not (s := S)
        (fun k => sampleTimes n X ∈ E k)
      have hsplit' : (S.card:ℝ) = ((S.filter fun k => sampleTimes n X ∈ E k).card:ℝ) +
          ((S.filter fun k => sampleTimes n X ∉ E k).card:ℝ) := by exact_mod_cast hsplit.symm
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
    have h1 : ∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*∫ X, F i X ∂iidLaw linearLaw n ≤
        (A+3*R+1)*T*∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*√((2:ℝ)^i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h2 := (hF i (Finset.mem_range_succ_iff.mp hi)).2.2.1
      calc _ ≤ (6/5:ℝ)^(m-i)*((A+3*R+1)*(T*√((2:ℝ)^i))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left (geometric_past m) (by positivity : 0 ≤ (A+3*R+1)*T)
    linarith
  · have hall : ∀ᵐ X ∂iidLaw linearLaw n, ∀ i, i ≤ m → ∀ v : ℝ → ℝ,
      HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧
          |before (sampleTimes n X) y - (n:ℝ)*y - √(n:ℝ)*v y| ≤ √(n*width (d+m))) →
        ((P.image (cellOf (d+i))).card:ℝ) ≤ 2*F i X +
          1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ) := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i ≤ m
      · filter_upwards [(hF i hi).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hi h).elim
    filter_upwards [hall] with X hX v hv P hP
    exact past_sum (V := fun i => ((P.image (cellOf (d+i))).card:ℝ)) (F := fun i => F i X) m
      (fun i hi => (hF i hi).2.1 X) fun i hi => hX i hi v hv P hP

/-- At the times F(X), allow an error of one terminal-cell standard deviation in counts. -/
theorem curve_cells_near (A₀ : ℝ) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T →
    Scales n T d J → ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J,
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(T*√((2:ℝ)^m)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧ |before (times f X) y - (n:ℝ)*y - √(n:ℝ)*v y| ≤ √(n*width (d+m))) →
        ((P.image (cellOf (d+m))).card:ℝ) ≤ V X := by
  obtain ⟨A, hA, h⟩ := curve_cells_lin A₀ hA₀
  refine ⟨A, hA, fun n T d J hT hs {f g lam} hf D hD hD0 hDi hDm m hm => ?_⟩
  have hq := hf.ofLin_preserving n
  have hp := toLin_preserving hf.toDens n
  have e1 : ∫ Y, D (hf.ofLin Y) ∂iidLaw linearLaw n = ∫ X, D X ∂iidLaw (densLaw f) n := by
    rw [← hq.map_eq, integral_map hq.measurable.aemeasurable hD.aestronglyMeasurable]
  obtain ⟨V, h1, h2, h3, h4⟩ := h n T d J hT hs (D ∘ hf.ofLin) (hD.comp hq.measurable)
    (fun _ => hD0 _) (hq.integrable_comp_of_integrable hDi) (e1.le.trans hDm) m hm
  refine ⟨V ∘ toLin f, hp.integrable_comp_of_integrable h1, fun X => h2 _, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ h3
    conv_rhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ h1.aestronglyMeasurable)]
    rfl
  · filter_upwards [hp.quasiMeasurePreserving.ae h4, hf.reg n] with X hX hR
    simpa only [toLin_times hR, Function.comp, hf.ofLin_toLin hR] using hX

theorem curve_cells (A₀ : ℝ) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T →
    Scales n T d J → ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J,
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(T*√((2:ℝ)^m)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        (∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧ √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) →
        ((P.image (cellOf (d+m))).card:ℝ) ≤ V X := by
  obtain ⟨A,hA,h⟩ := curve_cells_near A₀ hA₀
  refine ⟨A,hA,fun n T d J ht hs {f g lam} hf D hd hp hi he m hm => ?_⟩
  obtain ⟨V,i,p,b,u⟩ := h n T d J ht hs hf D hd hp hi he m hm
  refine ⟨V,i,p,b,?_⟩
  filter_upwards [u] with X hu v hv P hP
  apply hu v hv P
  intro y hy
  obtain ⟨loc,hit⟩ := hP y hy
  exact ⟨loc,by rw [← hit,sub_self,abs_zero]; exact sqrt_nonneg _⟩

end OracleCount.GridH1
