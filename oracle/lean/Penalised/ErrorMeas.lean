module
public import Penalised.SumBaseline
public import Penalised.RoundLoss
import Mathlib.Tactic

/-! Rational windows suffice for the empirical infimum. Rounding down preserves
unit spacing and the strict-left assignment even for samples on bin edges. -/
open Set Filter Topology MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

namespace BlockRound
variable {a b x w F p q : ℝ} {J n G : ℕ} {l : List Bin} {f : ℝ → ℝ}

private def formula (f : ℝ → ℝ) (n : ℕ) (F p q a b m : ℝ) :=
  let g := m/(b-a)
  let u := prim (ext f) b - prim (ext f) a
  let v := prim (fun z => ext f z ^ 2) b - prim (fun z => ext f z ^ 2) a
  n * (-(b-a)*(g-F)^2 + q*(v+(m-u)^2/(b-a)-u^2/(b-a))) + p*g*(1-m)

private theorem formula_eq (hf : H1Density f) (X : Fin n → ℝ) (hw : 0 < w)
    (ha : 0 ≤ x+w*a) (hb : x+w*b ≤ 1) (hab : a < b) :
    empiricalBlockCost f X x w F p q (a,b) =
      formula f n F p q (x+w*a) (x+w*b) (sampleMass X (x+w*a) (x+w*b)) := by
  have hu : x+w*a < x+w*b := by gcongr
  have he : binLossOf f X (x+w*a) (x+w*b) = binLossOf (ext f) X (x+w*a) (x+w*b) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hu.le] at hz
    simp only [ext_eq (Icc_subset_Icc ha hb hz)]
  rw [loss_centered hf.dens.cont hu 0] at he
  have h₂ : Continuous (fun z => ext f z ^ 2) := hf.dens.cont.pow 2
  simp only [massErr,sub_zero,zero_mul,← prim_sub h₂] at he
  simp only [empiricalBlockCost]
  rw [show (∫ z in (x+w*a)..(x+w*b), (f z - sampleHeight X (x+w*a) (x+w*b))^2) =
      _ from he]
  rfl

private theorem fixed (hf : H1Density f) (hw : 0 < w)
    (ha : 0 ≤ x+w*a) (hb : x+w*b ≤ 1) (hab : a < b) :
    Measurable (fun X : Fin n → ℝ => empiricalBlockCost f X x w F p q (a,b)) := by
  simp_rw [formula_eq hf _ hw ha hb hab]
  have hm := measurable_sampleMass n (x+w*a) (x+w*b)
  unfold formula
  fun_prop

private theorem count_fixed (X : Fin n → ℝ) (hw : 0 < w) (ha : 0 ≤ a) :
    ∀ᶠ G : ℕ in atTop, leftCDF X (x+w*GridApprox.left G a) = leftCDF X (x+w*a) := by
  have he : ∀ᶠ G : ℕ in atTop, ∀ i, X i < x+w*GridApprox.left G a ↔ X i < x+w*a := by
    apply eventually_all.mpr
    intro i
    by_cases hi : X i < x+w*a
    · filter_upwards [((GridApprox.left_tendsto ha).const_mul w |>.const_add x).eventually_const_lt hi]
        with G h using iff_of_true h hi
    · filter_upwards [eventually_gt_atTop 0] with G hG
      exact iff_of_false (fun h => hi (h.trans_le (by have := GridApprox.left_le hG ha; gcongr))) hi
  filter_upwards [he] with G hG
  simp_rw [leftCDF,hG]

private theorem bin_lim (hf : H1Density f) (X : Fin n → ℝ) (hw : 0 < w)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : x+w*b ≤ 1) (hab : a < b) :
    Tendsto (fun G => empiricalBlockCost f X x w F p q (GridApprox.edge G (a,b))) atTop
      (𝓝 (empiricalBlockCost f X x w F p q (a,b))) := by
  have hu := ha.trans hab.le
  have h₁ := ((GridApprox.left_tendsto ha).const_mul w).const_add x
  have h₂ := ((GridApprox.left_tendsto hu).const_mul w).const_add x
  have hc : ContinuousAt (fun z : ℝ × ℝ =>
      formula f n F p q z.1 z.2 (sampleMass X (x+w*a) (x+w*b))) (x+w*a,x+w*b) := by
    have hne : (x+w*b)-(x+w*a) ≠ 0 := sub_ne_zero.mpr (by gcongr : x+w*a < x+w*b).ne'
    have ht := prim_cont hf.dens.cont
    have ht' := prim_cont (hf.dens.cont.pow 2)
    unfold formula
    fun_prop (disch := exact hne)
  rw [formula_eq hf X hw (by positivity) hb hab]
  apply (hc.tendsto.comp (h₁.prodMk_nhds h₂)).congr'
  filter_upwards [count_fixed (x := x) X hw ha,count_fixed (x := x) X hw hu,
    (GridApprox.left_tendsto ha).eventually_lt (GridApprox.left_tendsto hu) hab,
    eventually_gt_atTop 0] with G hl hr hg hG
  have hh : x+w*GridApprox.left G b ≤ 1 := le_trans (by have := GridApprox.left_le hG hu; gcongr) hb
  simp only [GridApprox.edge,Function.comp_apply]
  rw [formula_eq hf X hw (by unfold GridApprox.left; positivity) hh hg,
    sampleMass_eq X (show x+w*GridApprox.left G a ≤ x+w*GridApprox.left G b by gcongr),
    sampleMass_eq X (show x+w*a ≤ x+w*b by gcongr),hl,hr]

private theorem tiles_limit (hf : H1Density f) (hw : 0 < w)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : x+w*b ≤ 1) (h : Tiles a b l) :
    Measurable (fun X : Fin n → ℝ => total (empiricalBlockCost f X x w F p q) l) ∧
    ∀ X : Fin n → ℝ, Tendsto
      (fun G => total (empiricalBlockCost f X x w F p q) (l.map (GridApprox.edge G))) atTop
      (𝓝 (total (empiricalBlockCost f X x w F p q) l)) := by
  induction h with
  | nil => simp [total]
  | @cons a r b l har ht ih =>
    have hr : x+w*r ≤ 1 := le_trans (by have := ht.ordered; gcongr) hb
    obtain ⟨hm,hl⟩ := ih (by linarith) hb
    exact ⟨(fixed hf hw (by positivity) hr (by linarith : a < r)).add hm,fun X =>
      (bin_lim hf X hw hx ha hr (by linarith : a < r)).add (hl X)⟩

private theorem tiles_round (h : Tiles a b l) (ha : 0 ≤ a) (hG : 0 < G) :
    Tiles (GridApprox.left G a) (GridApprox.left G b) (l.map (GridApprox.edge G)) := by
  induction h with
  | nil => exact Tiles.nil _
  | @cons a r b l har ht ih =>
    refine Tiles.cons ?_ (ih (by linarith))
    change GridApprox.left G a + 1 ≤ GridApprox.left G r
    have he := Nat.floor_mono (show a*G+G ≤ r*G by
      simpa [add_mul] using mul_le_mul_of_nonneg_right har (Nat.cast_nonneg (α := ℝ) G))
    rw [Nat.floor_add_natCast (by positivity)] at he
    unfold GridApprox.left
    rw [div_add_one (by positivity),← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)

private def decode (d : ℕ × List (ℕ × ℕ)) : List Bin :=
  d.2.map (fun e => ((e.1:ℝ)/d.1,(e.2:ℝ)/d.1))

private def codes (J : ℕ) := {d : ℕ × List (ℕ × ℕ) | Tiles 0 J (decode d)}

private theorem coded {l : List Bin} (h : Tiles 0 J l) (hG : 0 < G) :
    ∃ d : codes J, decode d.val = l.map (GridApprox.edge G) := by
  let d := (G,l.map fun e => (⌊e.1*(G:ℝ)⌋₊,⌊e.2*(G:ℝ)⌋₊))
  have he : decode d = l.map (GridApprox.edge G) := by
    simp only [decode,d,List.map_map]
    rfl
  refine ⟨⟨d,?_⟩,he⟩
  change Tiles 0 J (decode d)
  rw [he]
  have hz : GridApprox.left G 0 = 0 := by simp [GridApprox.left]
  have hj : GridApprox.left G J = J := by
    unfold GridApprox.left
    rw [← Nat.cast_mul,Nat.floor_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  simpa only [hz,hj] using tiles_round h le_rfl hG

private theorem inf_eq {A B : Type} [Nonempty A] (u : A → ℝ) (v : B → ℝ)
    (hs : ∀ b, ∃ a, u a = v b) (hd : ∀ z, (∀ b, z ≤ v b) → ∀ a, z ≤ u a) :
    (⨅ a, u a) = ⨅ b, v b := by
  by_cases hv : BddBelow (range v)
  · obtain ⟨z,hz⟩ := hv
    have hu : BddBelow (range u) :=
      ⟨z,by rintro _ ⟨a,rfl⟩; exact hd z (fun b => hz (mem_range_self b)) a⟩
    have hn : Nonempty B := by
      by_contra! h
      obtain ⟨a⟩ := ‹Nonempty A›
      exact (lt_add_one (u a)).not_ge (hd _ (fun b => isEmptyElim b) a)
    apply le_antisymm
    · apply le_ciInf
      intro b
      obtain ⟨a,he⟩ := hs b
      exact (ciInf_le hu a).trans_eq he
    · exact le_ciInf (hd _ (ciInf_le ⟨z,hz⟩))
  · have hu : ¬ BddBelow (range u) := by
      intro h
      apply hv
      exact h.mono (by rintro _ ⟨b,rfl⟩; exact hs b)
    rw [Real.iInf_of_not_bddBelow hu,Real.iInf_of_not_bddBelow hv]

end BlockRound

open BlockRound in
theorem empiricalBlockValue_measurable {n J : ℕ} {f : ℝ → ℝ} {x w F p q : ℝ}
    (hf : H1Density f) (hw : 0 < w) (hl : 0 ≤ x) (hr : x+w*J ≤ 1) :
    Measurable (fun X : Fin n → ℝ => empiricalBlockValue f X x w F p q J) := by
  let A := {l // Tiles 0 J l}
  obtain ⟨l,ht,_⟩ := attained 0 0 0 J 0
  let _ : Nonempty A := ⟨⟨l,ht⟩⟩
  let V := fun (X : Fin n → ℝ) (l : List Bin) => total (empiricalBlockCost f X x w F p q) l
  have he (X : Fin n → ℝ) : empiricalBlockValue f X x w F p q J =
      ⨅ d : codes J, V X (decode d.val) := by
    apply inf_eq (fun l : A => V X l.val) _ (fun d => ⟨⟨_,d.property⟩,rfl⟩)
    intro z hz l
    apply ge_of_tendsto ((tiles_limit (F := F) (p := p) (q := q) hf hw hl le_rfl hr l.property).2 X)
    filter_upwards [eventually_gt_atTop 0] with G hG
    obtain ⟨d,hd⟩ := coded l.property hG
    rw [← hd]
    exact hz d
  simp_rw [he]
  exact Measurable.iInf fun d => (tiles_limit hf hw hl le_rfl hr d.property).1

theorem empiricalBlockSum_measurable {n k J : ℕ} {f : ℝ → ℝ} {x F : Fin k → ℝ} {w p q : ℝ}
    (hf : H1Density f) (hw : 0 < w) (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i + w*J ≤ 1) :
    Measurable (fun X : Fin n → ℝ => empiricalBlockSum f X x F w p q J) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    empiricalBlockValue_measurable hf hw (hl i) (hr i))

end OracleCount.Penalised.Local
