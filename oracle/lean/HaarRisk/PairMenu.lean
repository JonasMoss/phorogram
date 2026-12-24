module

public import HaarRisk.Pair
public import Information.Design
public import SharpRisk.Joining
import Mathlib.Tactic

/-! Assemble a deterministic menu of genuine histograms. Each base cell has
three options: leave it uncut or cut at 40% or 60%. The menu can be fixed
before observing the sample, with one ternary digit per base cell. -/

open MeasureTheory Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive
open Information SharpRisk GeneralPilot

variable {f g : ℝ → ℝ} {n N k T : ℕ}

/-- Finite menu on a subinterval attaining the indicated loss for each sample. -/
private def attainable (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) (cap : ℕ)
    (cost : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ L : Finset Bins, (∀ C ∈ L, Patch (fun _ => True) l r C) ∧ L.card ≤ cap ∧
    ∀ X : Fin n → ℝ, ∃ C ∈ L, n * lossOf f X C = cost X

private theorem chain (f : ℝ → ℝ) (n : ℕ) {x : ℕ → ℝ} (hx : Monotone x)
    (cost : ℕ → (Fin n → ℝ) → ℝ) (cap J : ℕ)
    (h : ∀ j < J, attainable f n (x j) (x (j+1)) cap (cost j)) :
    attainable f n (x 0) (x J) (cap^J) (fun X => ∑ j ∈ Finset.range J, cost j X) := by
  induction J with
  | zero =>
    refine ⟨{∅},?_,by simp,fun X => ⟨∅,by simp,by simp [lossOf]⟩⟩
    intro C hc
    obtain rfl := Finset.mem_singleton.mp hc
    exact patch_empty _
  | succ J ih =>
    obtain ⟨A,hA,ha,hxa⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨B,hB,hb,hxb⟩ := h J (Nat.lt_succ_self J)
    let join := fun p : Bins × Bins => p.1 ∪ p.2
    refine ⟨(A ×ˢ B).image join,?_,?_,?_⟩
    · intro C hc
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha',hb'⟩ := Finset.mem_product.mp hab
      exact (hA a ha').append (hB b hb') (hx (Nat.zero_le J)) (hx (Nat.le_succ J))
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, pow_succ]
      exact Nat.mul_le_mul ha hb
    · intro X
      obtain ⟨a,ha',ea⟩ := hxa X
      obtain ⟨b,hb',eb⟩ := hxb X
      refine ⟨a ∪ b, Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha',hb'⟩,rfl⟩,?_⟩
      dsimp only at ea ⊢
      rw [(hA a ha').lossOf_append (hB b hb'),mul_add,ea,eb,Finset.sum_range_succ]

private theorem cell (f : ℝ → ℝ) (n : ℕ) {l t u r : ℝ}
    (ht : l < t) (ht' : t < r) (hu : l < u) (hu' : u < r) :
    attainable f n l r 3 (fun X => n * blockLoss f X l t u r) := by
  let whole : Bins := {(l,r)}
  let cut (s : ℝ) : Bins := {(l,s)} ∪ {(s,r)}
  have split (s) (h : l < s) (h' : s < r) :
      Patch (fun _ => True) l r (cut s) ∧ ∀ X : Fin n → ℝ,
        lossOf f X (cut s) = cutLoss f X l s r := by
    have a := Patch.singleton (allowed := fun _ => True) h trivial trivial
    have b := Patch.singleton (allowed := fun _ => True) h' trivial trivial
    refine ⟨a.append b h.le h'.le,fun X => ?_⟩
    rw [show cut s = {(l,s)} ∪ {(s,r)} by rfl, a.lossOf_append b]
    simp [lossOf,cutLoss]
  refine ⟨{whole, cut t, cut u},?_,?_,?_⟩
  · intro C hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    · exact Patch.singleton (ht.trans ht') trivial trivial
    · exact (split t ht ht').1
    · exact (split u hu hu').1
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))
  · intro X
    dsimp only [blockLoss]
    rcases min_choice (binLossOf f X l r) (min (cutLoss f X l t r) (cutLoss f X l u r)) with h|h
    · exact ⟨whole, by simp, by rw [h]; simp [whole,lossOf]⟩
    rw [h]
    rcases min_choice (cutLoss f X l t r) (cutLoss f X l u r) with h'|h'
    · exact ⟨cut t, by simp, by rw [h', (split t ht ht').2]⟩
    · exact ⟨cut u, by simp, by rw [h', (split u hu hu').2]⟩

private theorem rate_bound (hT : 0 < T) {rate : ℝ} (hr : (T:ℝ) * Real.log 3 < rate) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ, 0 < z → z ≤ (3^(T^2))^(blocks T n) →
      Real.log z ≤ widthScale n * rate := by
  have ht := (blocks_ratio T).mul_const ((T:ℝ)^2 * Real.log 3)
  have hs : 1/(T:ℝ) * ((T:ℝ)^2 * Real.log 3) < rate := by
    convert hr using 1
    field_simp
  filter_upwards [ht.eventually_lt_const hs, eventually_gt_atTop 0] with n hn hn' z hz h
  refine (Real.log_le_log (by positivity : (0:ℝ) < z) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow,Nat.cast_pow]
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  rw [mul_comm (widthScale n), ← div_le_iff₀ hm]
  rw [mul_div_right_comm]
  exact hn.le

/-- A menu fixed before the data can realize the exact three-way minimum
simultaneously in all cells. The budget is uniform in the deterministic
layout, including layouts chosen to suit the target density. -/
theorem pair_menu (hD : Dens f g) (hT : 0 < T) {rate : ℝ} (hr : (T:ℝ) * Real.log 3 < rate) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℕ, (∀ J < blocks T n, 0 < b J ∧ b J ≤ T^2) →
      menuBound f n (widthScale n * rate)
        ((∑ J ∈ Finset.range (blocks T n), pairCost f n (blocks T n) J (b J)) / widthScale n) := by
  filter_upwards [rate_bound hT hr, eventually_gt_atTop 0] with n hc hn b hb
  let N := blocks T n
  have hN : 0 < N := blocks_pos hT hn
  let L := fun J (X : Fin n → ℝ) => ∑ i ∈ Finset.range (b J), pairBlock f X N (b J) J i
  let x := fun j : ℕ => (j:ℝ)/N
  have hx : Monotone x := by
    intro i j h
    unfold x
    gcongr
  have patch (J : ℕ) (hj : J < N) : attainable f n (x J) (x (J+1)) (3^(T^2)) (L J) := by
    obtain ⟨hk,hk'⟩ := hb J hj
    have each (i : ℕ) (_ : i < b J) :
        attainable f n (node N (b J) J i) (node N (b J) J (i+1)) 3
          (fun X => pairBlock f X N (b J) J i) := by
      have hw := node_strict hN hk J (Nat.lt_succ_self i)
      unfold pairBlock
      apply cell <;> linarith
    have h := chain f n (x := node N (b J) J) (fun _ _ h => node_mono N (b J) J h)
      (fun i X => pairBlock f X N (b J) J i) 3 (b J) each
    rw [node_first, node_end N J hk] at h
    obtain ⟨A,hA,ha,hit⟩ := h
    unfold x
    rw [Nat.cast_succ]
    exact ⟨A,hA,ha.trans (Nat.pow_le_pow_right (by decide) hk'),hit⟩
  have hall := chain f n hx L (3^(T^2)) N patch
  unfold x at hall
  rw [Nat.cast_zero, zero_div, div_self (by positivity : (N:ℝ) ≠ 0)] at hall
  obtain ⟨A,hA,ha,hit⟩ := hall
  have hne : A.Nonempty := by
    obtain ⟨B,h,_⟩ := hit (fun _ => 0)
    exact ⟨B,h⟩
  have hi (J : ℕ) (hj : J ∈ Finset.range N) (i : ℕ) (hi : i ∈ Finset.range (b J)) :
      Integrable (fun X : Fin n → ℝ => pairBlock f X N (b J) J i) (sampleLaw f n) :=
    pairBlock_integrable hD hn hN (hb J (Finset.mem_range.mp hj)).1 (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hi)
  have hiL (J : ℕ) (hj : J ∈ Finset.range N) : Integrable (L J) (sampleLaw f n) :=
    integrable_finsetSum _ (hi J hj)
  refine ⟨A,fun B h => ?_,hc _ (Finset.card_pos.mpr hne) ha,
    fun X => (∑ J ∈ Finset.range N, L J X) / widthScale n,
    (integrable_finsetSum _ hiL).div_const _,?_,?_⟩
  · have h' := hA B h
    exact ⟨h'.proper,h'.knots,h'.sep,h'.covers⟩
  · intro X
    obtain ⟨B,h,e⟩ := hit X
    refine ⟨B,h,le_of_eq ?_⟩
    dsimp only at e ⊢
    rw [← e, eq_div_iff (show widthScale n ≠ 0 by unfold widthScale; positivity)]
    rw [mul_right_comm,← pow_succ,scale_cube]
  · rw [integral_div,integral_finsetSum _ hiL]
    refine le_of_eq (congrArg (fun a => a / widthScale n) (Finset.sum_congr rfl ?_))
    intro J hj
    unfold L
    rw [integral_finsetSum _ (hi J hj)]
    rfl

end OracleCount.HaarRisk.Adaptive
