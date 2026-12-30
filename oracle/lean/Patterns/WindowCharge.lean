module
public import Patterns.WindowDebit
import Mathlib.Tactic

/-! # The capped local charge detects every invisible tree

See oracle/notes/split-patterns.md, section 7.2. In relative window
coordinates the charge pays for clipped bias. A distant marked point
instead raises a bounded potential from zero to one. Its increase
across a single leaf never exceeds the capped charge.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

variable {x y z A δ : ℝ}

def due (a s : ℝ) (v : ℝ → ℝ) (x y : ℝ) :=
  debit a s v (a+s*x) (a+s*y)

private theorem due_eq (hs : 0 < s) (hx : x < 1) (hy : 0 < y) :
    due a s v x y = min 1 (bill 1 v (a+s*x) (a+s*y)) := by
  have hx' := mul_lt_mul_of_pos_left hx hs
  rw [due,debit,ite_eq_left ⟨by linarith,by linarith [mul_pos hs hy]⟩]

theorem pays_bias (hs : 0 < s) (hs' : s ≤ 1) (hxy : x < y) :
    s^3/12 * localCube x y ≤ due a s v x y := by
  by_cases h : x < 1 ∧ 0 < y
  · rw [due_eq hs h.1 h.2,raw v (by gcongr),localCube]
    have h₀ : 0 ≤ cap 0 1 y - cap 0 1 x := sub_nonneg.mpr
      (min_le_min le_rfl (max_le_max le_rfl hxy.le))
    have h₁ : cap 0 1 y - cap 0 1 x ≤ 1 := by unfold cap; grind
    have h₂ : cap 0 1 y - cap 0 1 x ≤ y-x := by unfold cap; grind
    apply le_min
    · have hi := pow_le_one₀ (mul_nonneg hs.le h₀)
        ((mul_le_of_le_one_right hs.le h₁).trans hs') (n := 3)
      rw [mul_pow] at hi
      linarith
    · apply le_add_of_le_of_nonneg
      · rw [show a+s*y-(a+s*x) = s*(y-x) by ring,mul_pow]
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₂ 3) (pow_pos hs 3).le]
      · exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (by gcongr))
  · have hh : cap 0 1 y = cap 0 1 x := by unfold cap; grind
    simp only [localCube,hh,sub_self,zero_pow (by decide : 3 ≠ 0),mul_zero]
    exact debit_nonneg

private def levelAt (a s b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  2*(v (a+s*x) - b - 1) - (s*x + 4)

private def potential (a s b z : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0 then 0 else if z ≤ x then 1 else cap 0 1 (levelAt a s b v x)

private theorem between (a s b z : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    potential a s b z v x ∈ Icc (0:ℝ) 1 := by
  unfold potential cap
  simp only [mem_Icc]
  split_ifs <;> grind

private theorem increment {b : ℝ} (hs : 0 < s) (hz : z ∈ Ioo (0:ℝ) 1)
    (high : 1 ≤ levelAt a s b v z)
    (left : ∀ t, t ≤ 0 → -4 ≤ s*t → v (a+s*t) - b ≤ 1)
    (hxy : x < y) (hgap : z ≤ x ∨ y ≤ z) :
    potential a s b z v y - potential a s b z v x ≤ due a s v x y := by
  obtain ⟨hx₀,hx₁⟩ := between a s b z v x
  obtain ⟨hy₀,hy₁⟩ := between a s b z v y
  by_cases hx : z ≤ x
  · have hh : potential a s b z v x = 1 := by
      rw [potential,ite_eq_right (not_le.mpr (hz.1.trans_le hx)),ite_eq_left hx]
    exact le_trans (by linarith : _ ≤ (0:ℝ)) debit_nonneg
  have hy := hgap.resolve_left hx
  by_cases h : y ≤ 0
  · have hh : potential a s b z v y = 0 := by rw [potential,ite_eq_left h]
    exact le_trans (by linarith : _ ≤ (0:ℝ)) debit_nonneg
  have hpos := not_le.mp h
  have hl : a+s*x < a+s*y := by gcongr
  rw [due_eq hs (hxy.trans_le (hy.trans hz.2.le)) hpos]
  refine le_min (by linarith) ?_
  rw [raw v hl]
  have hd := sub_pos.mpr hl
  have hn := div_nonneg (sq_nonneg (v (a+s*y) - v (a+s*x))) hd.le
  by_cases hlong : 4 ≤ a+s*y-(a+s*x)
  · linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hlong 3]
  have lx : min 1 (levelAt a s b v x) ≤ potential a s b z v x := by
    by_cases h₀ : x ≤ 0
    · have hh : -4 ≤ s*x := by linarith [mul_pos hs hpos]
      apply le_trans (min_le_right _ _) (le_trans _ hx₀)
      unfold levelAt
      linarith [left x h₀ hh]
    rw [potential,ite_eq_right h₀,ite_eq_right hx,cap]
    exact min_le_min le_rfl (le_max_right _ _)
  have ly : potential a s b z v y ≤ max 0 (levelAt a s b v y) := by
    rw [potential,ite_eq_right h]
    split
    · rename_i hzy
      rw [hy.antisymm hzy]
      exact high.trans (le_max_right _ _)
    · exact min_le_right _ _
  have hp : levelAt a s b v y - levelAt a s b v x ≤
      (v (a+s*y) - v (a+s*x))^2 / (a+s*y-(a+s*x)) := by
    rw [le_div_iff₀ hd]
    unfold levelAt
    linarith only [sq_nonneg (v (a+s*y) - v (a+s*x) - (a+s*y-(a+s*x)))]
  have hc : 0 ≤ (a+s*y-(a+s*x))^3/12 := by positivity
  rcases le_total 1 (levelAt a s b v x) with h₁|h₁
  · rw [min_eq_left h₁] at lx
    linarith
  rw [min_eq_right h₁] at lx
  rcases le_total 0 (levelAt a s b v y) with h₂|h₂
  · rw [max_eq_right h₂] at ly
    linarith
  · rw [max_eq_left h₂] at ly
    linarith

private theorem pays_noise {b : ℝ} {t : PTree S} (hs : 0 < s) (hl : l ≤ 0) (hr : 1 ≤ r)
    (hz : z ∈ Ioo (0:ℝ) 1) (he : z ∈ t.marks l r)
    (high : 1 ≤ levelAt a s b v z)
    (left : ∀ x, x ≤ 0 → -4 ≤ s*x → v (a+s*x) - b ≤ 1) :
    1 ≤ t.fold (due a s v) l r := by
  have eq : 1 = potential a s b z v r - potential a s b z v l := by
    simp [potential,hl,show ¬r ≤ 0 by linarith,show z ≤ r from hz.2.le.trans hr]
  rw [eq]
  apply lower_charge
  intro e h
  have hlr := hl.trans_lt (zero_lt_one.trans_le hr)
  exact increment hs hz high left (t.inside hlr h).2.1 (t.gap hlr h he)

private theorem physical_due (t : PTree S) (a L : ℝ) (hs : 0 < s) (v : ℝ → ℝ) :
    t.fold (debit a s v) 0 L = t.fold (due a s v) ((0-a)/s) ((L-a)/s) := by
  have h := change_root t (debit a s v) a s ((0-a)/s) ((L-a)/s)
  rw [mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne',add_sub_cancel,add_sub_cancel] at h
  exact h

/-- The height 12 is fixed. Distant cuts cost at least one in the
capped charge, and the target costs less than one even with the margin. -/
theorem capped_of_mismatch (S : ι → Pattern) (u : PTree T) {σ : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∃ g > (0:ℝ),
    ∀ (a s c L : ℝ) (w v : ℝ → ℝ), 0 ≤ a → a+s ≤ L → a ≤ c → c ≤ a+s →
      η ≤ s → s ≤ 1 → Patch u A 12 δ c a s w v → ∀ t : PTree S,
        ¬ Match (u.marks 0 1) (clipMarks (t.marks ((0-a)/s) ((L-a)/s))) σ →
        u.fold (bill 1 v) a (a+s) + g ≤ t.fold (debit a s v) 0 L := by
  obtain ⟨A,hA,ρ,hρ,alt⟩ := gap_of_mismatch S u hσ
  obtain ⟨m,hm,hw⟩ := u.min_width
  let g := min (1/4) (η^3*ρ/24)
  have hg : 0 < g := lt_min (by norm_num) (by positivity)
  obtain ⟨δ,hδ,hsmall⟩ := exists_between
    (lt_min zero_lt_one (by positivity : 0 < g*η*m^2/4))
  obtain ⟨hd,he⟩ := lt_min_iff.mp hsmall
  have hsq : 4*δ^2 ≤ g*η*m^2 := by nlinarith
  refine ⟨A,hA,δ,hδ,g,hg,?_⟩
  intro a s c L w v ha hL hc hc' hs hs' hpatch t miss
  have hp := hη.trans_le hs
  let l := (0-a)/s
  let r := (L-a)/s
  have hl : l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  have hr : 1 ≤ r := (one_le_div hp).mpr (by linarith)
  let V := fun x => v (a+s*x)-w c
  have near (x : ℝ) (hx : |a+s*x-c| ≤ 5) :
      |V x - tent (u.marks 0 1) A 12 x| ≤ δ := by
    have hx' := hpatch.2 _ hx
    rw [show (a+s*x-a)/s = x by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hp.ne']] at hx'
    exact hx'
  have inside (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |a+s*x-c| ≤ 5 := by
    have h₀ := mul_nonneg hp.le hx.1
    have h₁ := mul_le_of_le_one_right hp.le hx.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have small (x : ℝ) (hx : x ∈ u.marks 0 1) : |V x| ≤ δ := by
    obtain ⟨h₁,h₂⟩ := u.marks_in hx
    have hx' : cap 0 1 x ∈ u.marks 0 1 := by
      rwa [cap,max_eq_right h₁,min_eq_right h₂]
    simpa only [tent_zero hx',sub_zero] using near x (inside x ⟨h₁,h₂⟩)
  have upper := target_le hg hη hs hm hw hsq small
  rw [normalized u v a (w c) hp,physical_due t a L hp v]
  change u.fold (cost s V) 0 1 + g ≤ t.fold (due a s v) l r
  rcases alt l r hl hr t miss with ⟨z,hz,far⟩|bias
  · have h₀ : A ≤ |0-z| := far 0 (Or.inl rfl)
    have h₁ : A ≤ |1-z| := far 1 (Or.inr (Or.inl rfl))
    have hz₀ : z ≠ 0 := by rintro rfl; simp at h₀; linarith
    have hz₁ : z ≠ 1 := by rintro rfl; simp at h₁; linarith
    obtain ⟨hz,hmk⟩ := (hz.resolve_left hz₀).resolve_left hz₁
    have hi := near z (inside z hz)
    rw [tent_far hA hz far] at hi
    have big : 1 ≤ levelAt a s (w c) v z := by
      unfold levelAt
      unfold V at hi
      linarith [(abs_le.mp hi).1,mul_le_of_le_one_right hp.le hz.2]
    have left (x : ℝ) (hx : x ≤ 0) (hb : -4 ≤ s*x) : v (a+s*x)-w c ≤ 1 := by
      have eq : cap 0 1 x ∈ u.marks 0 1 := Or.inl (by simp [cap,max_eq_left hx])
      have h := near x (abs_le.mpr ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hx]⟩)
      rw [tent_zero eq,sub_zero] at h
      exact (le_abs_self _).trans (h.trans hd.le)
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hz.1 hz₀.symm,lt_of_le_of_ne hz.2 hz₁⟩
    refine le_trans ?_ (pays_noise hp hl hr hz' hmk big left)
    have hu : u.fold cube 0 1 ≤ 1 := by
      simpa using cube_total (b := 1) u (fun e he => by
        obtain ⟨h₁,_,h₂⟩ := u.inside zero_lt_one he
        linarith)
    have hb := mul_le_of_le_one_right (pow_pos hp 3).le hu
    linarith only [upper,hb,pow_le_one₀ hp.le hs' (n := 3),show g ≤ 1/4 from min_le_left _ _]
  · refine le_trans ?_ (t.fold_order (f := fun x y => s^3/12*localCube x y)
      (fun e he => pays_bias hp hs' (t.inside (hl.trans_lt (zero_lt_one.trans_le hr)) he).2.1))
    rw [fold_mul]
    linarith only [upper,show g ≤ η^3*ρ/24 from min_le_right _ _,
      mul_le_mul_of_nonneg_left bias (pow_pos hp 3).le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hs 3) hρ.le]

theorem capped_gap (hinv : ¬ Visible S (u.marks 0 1)) (hη : 0 < η) :
    ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∃ g > (0:ℝ),
    ∀ (a s c L : ℝ) (w v : ℝ → ℝ), 0 ≤ a → a+s ≤ L → a ≤ c → c ≤ a+s →
      η ≤ s → s ≤ 1 → Patch u A 12 δ c a s w v → ∀ t : PTree S,
        u.fold (bill 1 v) a (a+s) + g ≤ t.fold (debit a s v) 0 L := by
  unfold Visible at hinv
  push Not at hinv
  obtain ⟨σ,hσ,fail⟩ := hinv
  obtain ⟨A,hA,δ,hδ,g,hg,h⟩ := capped_of_mismatch S u hσ hη
  refine ⟨A,hA,δ,hδ,g,hg,?_⟩
  intro a s c L w v ha hL hc hc' hs hs' hpatch t
  have hp := hη.trans_le hs
  exact h a s c L w v ha hL hc hc' hs hs' hpatch t
    (fail _ _ t (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
      ((one_le_div hp).mpr (by linarith)))

#print axioms capped_gap

end OracleCount.Patterns.Window
