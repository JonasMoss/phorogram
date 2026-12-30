module
public import GridCounts.StableRegionalLocal
import Mathlib.Tactic

/-! # Counting rare descendants with a local Poisson bound

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Control the nonquiet descendants simultaneously on all chosen sets.
The tree weight remains observable on its root.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem regional_cell (d h k : ℕ) :
    treeCell (d+h) h k = Ioc (left d k) (right d k) := by
  unfold treeCell right left width
  rw [pow_add]
  push_cast
  simp only [div_pow,one_pow]
  congr 1 <;> field_simp

theorem regional_rare :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n d h k : ℕ, 0 < n → 1 ≤ d → k < 2^d → ∀ E : ℕ → Set Batch,
      (∀ l, MeasurableSet[regionField (treeCell (d+h) 0 l)] (E l)) →
      (∀ l, (poissonSample uniformTime n).real (E l)ᶜ ≤ 2*exp (-21)) →
      ∃ Z : Batch → ℝ, Measurable[regionField (Ioc (left d k) (right d k))] Z ∧ (∀ X, 0 ≤ Z X) ∧
        (∀ p : ℕ, Integrable (fun X => Z X ^ p) (poissonSample uniformTime n) ∧
          (∫ X, Z X ^ p ∂poissonSample uniformTime n) ≤ (p.factorial : ℝ) * (1+C)) ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ A : Finset ℕ, (∀ l ∈ A, l/2^h = k) →
          ((A.filter fun l => sampleTimes n X ∉ E l).card:ℝ) ≤ Z (sampleTimes n X) + (nodes h A:ℝ)/10 := by
  refine ⟨1,le_rfl,?_⟩
  intro n d h k hn _ _ E hE hp
  let q : ℝ≥0∞ := ENNReal.ofReal (exp (-2))
  let F (k : ℕ) (w : Batch) : ℝ≥0∞ := if w ∈ E k then 1 else ENNReal.ofReal (exp 20)
  have hq : q*3 ≤ 1 := by
    have h1 : exp (-2)*3 ≤ 1 := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (2:ℝ)]
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  have hF (k) : Measurable[regionField (treeCell (d+h) 0 k)] (F k) :=
    Measurable.ite (hE k) measurable_const measurable_const
  have hEm (k) : MeasurableSet (E k) := region_le measurableSet_Ioc _ (hE k)
  have hFE (k) : ∫⁻ w, F k w ∂poissonSample uniformTime n ≤ 3 := by
    have hle (w) : F k w ≤ 1 + (E k)ᶜ.indicator (fun _ => ENNReal.ofReal (exp 20)) w := by
      by_cases h : w ∈ E k
      · simp [F,h]
      · simp [F,h]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_indicator_const (hEm k).compl,lintegral_one,
      measure_univ,← ofReal_measureReal,← ENNReal.ofReal_mul (exp_pos _).le]
    have h1 : exp 20*(poissonSample uniformTime n).real (E k)ᶜ ≤ 2 := by
      calc _ ≤ exp 20*(2*exp (-21)) := mul_le_mul_of_nonneg_left (hp k) (exp_pos _).le
        _ = 2*exp (-1) := by rw [mul_left_comm,← exp_add]; norm_num
        _ ≤ 2 := by linarith [exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]
    calc _ ≤ (1:ℝ≥0∞) + ENNReal.ofReal 2 := add_le_add le_rfl (ENNReal.ofReal_le_ofReal h1)
      _ = 3 := by norm_num
  obtain ⟨Z,hZ,hZ0,hZI,hae⟩ := regional_log (A:=treeCell (d+h) h k) hn measurableSet_Ioc
    (treeSum q F h k) (treeSum_measurable hF h k) (treeSum_mean hF hq hFE h k)
  rw [regional_cell] at hZ
  refine ⟨Z,hZ,hZ0,hZI,?_⟩
  filter_upwards [hae] with X hX A hA
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp [nodes,hZ0 (sampleTimes n X)]
  have h1 := tree_path (q := q) (le_trans (le_mul_of_one_le_right zero_le (by norm_num)) hq) F
    (sampleTimes n X) h k A hne hA
  set b := (A.filter fun l => sampleTimes n X ∉ E l).card
  have h2 : ∏ l ∈ A, F l (sampleTimes n X) = ENNReal.ofReal (exp 20)^b := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun l => sampleTimes n X ∉ E l)]
    rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (exp 20)),
      Finset.prod_eq_one (s := A.filter fun l => ¬ sampleTimes n X ∉ E l),mul_one,Finset.prod_const]
    · intro l hl
      have := (Finset.mem_filter.mp hl).2
      exact ite_eq_left (not_not.mp this)
    · intro l hl
      exact ite_eq_right (Finset.mem_filter.mp hl).2
  rw [h2,← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),← exp_natCast_mul,← exp_natCast_mul,← exp_add] at h1
  have h3 := hX _ h1
  have h4 := hZ0 (sampleTimes n X)
  linarith

theorem regional_cells :
    ∃ D : ℝ, 0 < D ∧ ∀ n d h k : ℕ, ∀ T : ℝ, 0 < T → (n:ℝ) = T^3 →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+h) →
      ∃ Z : Batch → ℝ, Measurable[regionField (Ioc (left d k) (right d k))] Z ∧ (∀ X, 0 ≤ Z X) ∧
        Integrable (fun X => Z X ^ 4) (poissonSample uniformTime n) ∧
        (∫ X, Z X ^ 4 ∂poissonSample uniformTime n) ≤ D ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ P : Finset ℝ, (∀ y ∈ P, y ∈ Ioc (left d k) (right d k)) →
          let S := P.image (cellOf (d+h))
          (S.card:ℝ) ≤ 2*(((S.filter (QuietCell n T (sampleTimes n X) (d+h))).card:ℝ) + Z (sampleTimes n X)) +
            1/5 * ∑ i ∈ Finset.range h, ((P.image (cellOf (d+i))).card:ℝ) := by
  obtain ⟨D,hD,hrare⟩ := regional_rare
  refine ⟨((4:ℕ).factorial:ℝ)*(1+D),by positivity,?_⟩
  intro n d h k T hT hn hd hk hcount
  have hn' : 0 < n := Nat.cast_pos.mp (by rw [hn]; positivity)
  obtain ⟨E,hE,hp,hq⟩ := quiet_events hT hn hcount
  obtain ⟨Z,hZ,hZ0,hZi,hZa⟩ := hrare n d h k hn' hd hk E hE hp
  refine ⟨Z,hZ,hZ0,(hZi 4).1,(hZi 4).2,?_⟩
  filter_upwards [hZa] with X hX P hP S
  have h0 (y) (hy : y ∈ P) := (left_nonneg _ _).trans_lt (hP y hy).1
  have hS (l) (hl : l ∈ S) : l/2^h = k := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hl
    rw [cellOf_div (by omega) (h0 y hy),Nat.add_sub_cancel,cellOf_eq (hP y hy)]
  have he := hX S hS
  rw [show nodes h S = _ from nodes_cellOf_local d h P h0, Finset.sum_range_succ] at he
  push_cast at he
  have hsub : (S.filter fun l => sampleTimes n X ∈ E l) ⊆
      S.filter (QuietCell n T (sampleTimes n X) (d+h)) := by
    intro l hl
    obtain ⟨hl,hgood⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hl,hq l (descendant_lt hk (mem_descendants.mpr (hS l hl))) _ hgood⟩
  have hb := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)
  have hsum := congrArg Nat.cast (Finset.card_filter_add_card_filter_not
    (s := S) (p := fun l => sampleTimes n X ∈ E l)) (α := ℕ) (β := ℝ)
  push_cast at hsum
  have hpast : 0 ≤ ∑ i ∈ Finset.range h, ((P.image (cellOf (d+i))).card:ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  change _ ≤ Z (sampleTimes n X) + (_ + (S.card:ℝ))/10 at he
  linarith [hZ0 (sampleTimes n X), Nat.cast_nonneg (α := ℝ) S.card]

private theorem regional_geometric {m : ℕ} {V : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ≤ m, V i ≤ 2*(D*√((2:ℝ)^i)) + 1/5*∑ j ∈ Finset.range i, V j) :
    V m ≤ 20*D*√((2:ℝ)^m) := by
  refine (past_sum m (fun _ _ => by positivity) h).trans ?_
  simp_rw [mul_left_comm _ D,← Finset.mul_sum]
  calc
    _ ≤ 2*(D*(10*√((2:ℝ)^m))) := by gcongr; exact geometric_past m
    _ = _ := by ring

theorem regional_quiet :
    ∃ D : ℝ, 0 < D ∧ ∀ n d m k : ℕ, ∀ T : ℝ, 0 < T → (n:ℝ) = T^3 →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+m) →
      ∃ Z : Batch → ℝ, Measurable[regionField (Ioc (left d k) (right d k))] Z ∧ (∀ X, 0 ≤ Z X) ∧
        Integrable (fun X => Z X ^ 4) (poissonSample uniformTime n) ∧
        (∫ X, Z X ^ 4 ∂poissonSample uniformTime n) ≤ D ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ P : Finset ℝ,
          (∀ y ∈ P, y ∈ Ioc (left d k) (right d k)) → ∀ B : ℝ, 0 ≤ B →
          (∀ j ≤ m, (((P.image (cellOf (d+j))).filter
            (QuietCell n T (sampleTimes n X) (d+j))).card:ℝ) ≤ B * √((2:ℝ)^j)) →
          ((P.image (cellOf (d+m))).card:ℝ) ≤ 20*(Z (sampleTimes n X)+B)*√((2:ℝ)^m) := by
  obtain ⟨D,hD,hrare⟩ := regional_cells
  refine ⟨3*D,by positivity,?_⟩
  intro n d m k T hT hn hd hk hm
  have hcount (j) (hj : j ≤ m) : 1 ≤ (n:ℝ)*width (d+j) :=
    hm.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (Nat.cast_nonneg n))
  choose! W hWm hW0 hWi hWb hWa using fun j hj => hrare n d j k T hT hn hd hk (hcount j hj)
  obtain ⟨Z,hZm,hZ0,hZi,hZb,hZw⟩ := regional_fourth (P:=poissonSample uniformTime n)
    (A:=Ioc (left d k) (right d k)) (m := m) measurableSet_Ioc (fun _ => {0})
    (fun j _ => W j) hD.le (fun j _ => by rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by decide))
    (fun j hj _ _ => hWm j hj) (fun j hj _ _ => hWi j hj)
    (fun j hj _ _ => hWb j hj)
  refine ⟨Z,hZm,hZ0,hZi,hZb,?_⟩
  have hall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hWa j hj
  filter_upwards [hall] with X hX P hP B hB hQ
  refine regional_geometric (V := fun j => ((P.image (cellOf (d+j))).card:ℝ))
    (add_nonneg (hZ0 (sampleTimes n X)) hB) ?_
  intro j hj
  have hw : W j (sampleTimes n X) ≤ Z (sampleTimes n X) * √((2:ℝ)^j) := by
    rw [mul_comm]
    refine (hZw j hj 0 (Finset.mem_singleton_self _) (sampleTimes n X)).trans
      (mul_le_mul_of_nonneg_right ?_ (hZ0 (sampleTimes n X)))
    apply le_sqrt_of_sq_le
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  refine (hX j hj P hP).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  rw [add_mul,add_comm (Z (sampleTimes n X) * _)]
  exact add_le_add (hQ j hj) hw

end OracleCount.GridCone
