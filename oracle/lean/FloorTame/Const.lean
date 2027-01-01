import FloorTame.Tree
import TameRisk.Pieces.Cuts

/-! # Piecewise constant densities

If f is constant between finitely many points, there is a tree with the cost C log n / n whose intervals have mass at least
2K log n / n. Only intervals with one of the points inside are cut, and each level has boundedly many of them. -/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (L2Dens MonoPieces)
open TameRate (PiecewiseConstant)
open GeneralPilot (unitVol)
open Good

variable {f : ℝ → ℝ} {n j k : ℕ} {K F s : ℝ} {E : Finset ℝ}

theorem const_mono (h : PiecewiseConstant f) : MonoPieces f := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E, fun a b ha hab hb hj => ?_⟩
  obtain ⟨c, hc⟩ := hE a b ha hab hb hj
  exact Or.inl fun x hx y hy _ => by rw [hc x hx, hc y hy]

/-- f is bounded almost everywhere. -/
theorem const_bound (h : PiecewiseConstant f) : ∃ F : ℝ, 0 < F ∧ ∀ᵐ x ∂unitVol, f x ≤ F := by
  obtain ⟨E, hE⟩ := h
  refine ⟨1 + ∑ a ∈ TameRisk.Pieces.ends E, ∑ b ∈ TameRisk.Pieces.ends E, |f ((a+b)/2)|, by positivity, ?_⟩
  filter_upwards [TameRisk.Pieces.cover_ae E] with x hx
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hx
  have hab := h1.1.trans h1.2
  obtain ⟨c, hc⟩ := hE a b (TameRisk.Pieces.ends_mem ha).1 hab (TameRisk.Pieces.ends_mem hb).2 h2
  have e : f x = f ((a+b)/2) := by rw [hc x h1, hc _ ⟨by linarith, by linarith⟩]
  have b1 := single_le_sum (f := fun b => |f ((a+b)/2)|) (fun _ _ => abs_nonneg _) hb
  have b2 := single_le_sum (f := fun a => ∑ b ∈ TameRisk.Pieces.ends E, |f ((a+b)/2)|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) ha
  rw [e]
  linarith [le_abs_self (f ((a+b)/2))]

/-- The peak of a bounded density. -/
theorem peak_bounded (h : L2Dens f) (hF : 0 ≤ F) (hb : ∀ᵐ x ∂unitVol, f x ≤ F) {t : ℝ} (ht : 0 ≤ t) :
    peak f t ≤ F*t := by
  refine peak_le ht fun A hA _ h1 => ?_
  calc _ ≤ ∫ x in A, F*f x := by
        refine integral_mono_ae (h.int_two.mono_set hA) ((h.int_one.mono_set hA).const_mul F) ?_
        filter_upwards [ae_mono (Measure.restrict_mono hA le_rfl) hb] with x hx
        have := h.nonneg x
        change f x ^ 2 ≤ F*f x
        nlinarith
    _ = F*∫ x in A, f x := integral_const_mul _ _
    _ ≤ _ := by gcongr

/-- A point of E is inside the interval. -/
def Hit (E : Finset ℝ) (j k : ℕ) : Prop := ∃ p ∈ E, p ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)

open Classical in
/-- At most one interval of a level contains a given point. -/
theorem hit_sum (E : Finset ℝ) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k ∈ range (2^j), (if Hit E j k then c else 0) ≤ E.card*c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have : ∀ k ∈ {k ∈ range (2^j) | Hit E j k}, ∃ p ∈ E, p ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) :=
    fun k hk => (mem_filter.mp hk).2
  choose! p hp hp2 using this
  exact_mod_cast card_le_card_of_injOn p hp fun a ha b hb e => by
    rw [← number_eq (Set.Ioo_subset_Ioc_self (hp2 a ha)), ← number_eq (Set.Ioo_subset_Ioc_self (hp2 b hb)), e]

/-- Nothing to cut. -/
theorem rest_zero (h : L2Dens f) (hE : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → Disjoint (Set.Ioo a b) (E : Set ℝ) →
    ∃ c, ∀ x ∈ Set.Ioo a b, f x = c) (hk : k < 2^j) (hh : ¬ Hit E j k) : rest f (j,k) ≤ 0 := by
  have h2 : (0:ℝ) < 2^j := by positivity
  obtain ⟨c, hc⟩ := hE _ _ (by positivity) (cell_lt j k) ((div_le_one h2).mpr (by exact_mod_cast hk))
    (Set.disjoint_left.mpr fun x hx hxE => hh ⟨x, hxE, hx⟩)
  calc _ ≤ mass (fun x => (f x - c)^2) (j,k) := rest_le_const h.int_one h.int_two hk c
    _ ≤ mass (fun _ => (0:ℝ)) (j,k) := mass_mono (sub_sq_int h.int_one h.int_two c) (integrableOn_const (by simp)) hk
        fun x hx => by rw [hc x hx]; simp
    _ = 0 := by rw [mass_const, mul_zero]

theorem mass_bounded (h : L2Dens f) (hb : ∀ᵐ x ∂unitVol, f x ≤ F) (hk : k < 2^j) :
    mass f (j,k) ≤ F*(2^j)⁻¹ ∧ rest f (j,k) ≤ F^2*(2^j)⁻¹ := by
  have hb' := ae_mono (Measure.restrict_mono (cell_sub hk) le_rfl) hb
  have hv : volume.real (cell (j,k)) = (2^j)⁻¹ := by
    have := mass_const 1 j k
    simpa [mass] using this
  have hf : volume (cell (j,k)) ≠ ⊤ := ((measure_mono (cell_sub hk)).trans_lt (by simp)).ne
  constructor
  · calc _ ≤ ∫ _ in cell (j,k), F := integral_mono_ae (h.int_one.mono_set (cell_sub hk)) (integrableOn_const hf) hb'
      _ = _ := by rw [setIntegral_const, hv, smul_eq_mul, mul_comm]
  · calc _ ≤ ∫ x in cell (j,k), f x ^ 2 := sub_le_self _ (by positivity)
      _ ≤ ∫ _ in cell (j,k), F^2 := by
          refine integral_mono_ae (h.int_two.mono_set (cell_sub hk)) (integrableOn_const hf) ?_
          filter_upwards [hb'] with x hx
          exact pow_le_pow_left₀ (h.nonneg x) hx 2
      _ = _ := by rw [setIntegral_const, hv, smul_eq_mul, mul_comm]

/-- **The tree of a piecewise constant density.** -/
theorem const_tree (h : L2Dens f) (hc : PiecewiseConstant f) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ T, IsTree n T ∧ (∀ i ∈ T, 2*K*Real.log n/n ≤ mass f i) ∧ flatCost f n T ≤ C*(Real.log n/n) := by
  classical
  obtain ⟨F, hF, hb⟩ := const_bound hc
  obtain ⟨C1, hC1, hpr⟩ := prune h (const_mono hc) hK
  obtain ⟨E, hE⟩ := hc
  set c : ℝ := (E.card : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set D := 2 + 100*c*F + c*F^2
  have hD : 0 < D := by positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, D*(Real.log n/n) < 1/9 := by
    have := log_div_zero.const_mul D
    rw [mul_zero] at this
    exact this.eventually_lt_const (by norm_num)
  refine ⟨3*D + C1*F, by positivity, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop 3, hpr, log_div_zero.eventually_le_const (show (0:ℝ) < 1/3 by norm_num)]
    with n hs hn hpr h3
  have hn0 : (0:ℝ) < n := by positivity
  have hL := Survey.one_le_log hn
  obtain ⟨m, hm3, hm1, hm2, hm4⟩ := other_count hn h3
  have hLm := Survey.one_le_log hm3
  have hm0 : (0:ℝ) < m := by positivity
  set s := Real.log m/m with hsd
  have hs0 : 0 < s := by positivity
  obtain ⟨T, hT, hcost⟩ := any_tree (n := m) h (by omega) (a := fun i => if Hit E i.1 i.2 then 2*F*s else 0)
    (A := c*(2*F*s)) (E := c*(F^2*(1/(m:ℝ))^2)) (fun j k _ => by dsimp only; split_ifs <;> positivity)
    (fun j k hk hcut => by
      have hq : (0:ℝ) < 2^j := by positivity
      have hp0 := price_nonneg h (n := m) hk
      by_cases hh : Hit E j k
      · rw [ite_eq_left hh]
        obtain ⟨b1, b2⟩ := mass_bounded h hb hk
        have b3 := (cut_two (by omega) (Good.mass_nonneg (fun x _ => h.nonneg x) hk) hcut).1.trans b2
        have b4 : (s*2^j)^2 ≤ F^2 := by
          rw [← div_eq_mul_inv, le_div_iff₀ hq] at b3
          calc _ = s^2*2^j*2^j := by ring
            _ ≤ _ := b3
        have b5 : s*2^j ≤ F := le_of_sq_le_sq b4 hF.le
        have b6 : 2^j*mass f (j,k) ≤ F := by
          calc _ ≤ 2^j*(F*(2^j)⁻¹) := by gcongr
            _ = F := by field_simp
        rw [Good.price_eq, ← hsd]
        nlinarith [mul_le_mul_of_nonneg_left b5 hs0.le, mul_le_mul_of_nonneg_left b6 hs0.le]
      · exact absurd (hp0.trans_lt hcut) (not_lt.mpr (rest_zero h hE hk hh)))
    (fun j => hit_sum E j (by positivity))
    (fun j hj => (sum_le_sum fun k hk => by
      by_cases hh : Hit E j k
      · rw [ite_eq_left hh]
        exact (mass_bounded h hb (mem_range.mp hk)).2.trans (by gcongr)
      · rw [ite_eq_right hh]; exact rest_zero h hE (mem_range.mp hk) hh).trans (hit_sum E j (by positivity)))
  have hc : cost f m T ≤ D*(Real.log n/n) := by
    have a1 : s ≤ Real.log n/n := hm1.trans (by gcongr)
    have a2 : Real.log m*s ≤ 2*(Real.log n/n) := by
      calc _ ≤ 2*Real.log n*(1/n) := by gcongr
        _ = _ := by ring
    have a3 : (1/(m:ℝ))^2 ≤ Real.log n/n := by
      have b1 : 1/(m:ℝ) ≤ s := by rw [hsd]; gcongr
      have b2 : 1/(m:ℝ) ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast (by omega : 1 ≤ m)
      have b3 : 0 ≤ 1/(m:ℝ) := by positivity
      nlinarith
    refine hcost.trans ?_
    calc _ = 2*s + 50*c*F*(Real.log m*s) + c*F^2*(1/(m:ℝ))^2 := by rw [← hsd]; ring
      _ ≤ 2*(Real.log n/n) + 50*c*F*(2*(Real.log n/n)) + c*F^2*(Real.log n/n) := by gcongr
      _ = _ := by ring
  obtain ⟨S, hS1, hS2, hS3⟩ := hpr m T hm2 hT (hc.trans_lt hs)
  refine ⟨S, hS1, hS2, hS3.trans ?_⟩
  have h6 : C1*peak f (Real.log n/n) ≤ C1*(F*(Real.log n/n)) := by
    gcongr; exact peak_bounded h hF.le hb (by positivity)
  linarith

end OracleCount.PrunedTree.FloorTame
