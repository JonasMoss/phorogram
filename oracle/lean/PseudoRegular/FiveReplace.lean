module

public import PseudoRegular.FiveSplice
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : Set ℝ} {B D K : Bins} {a : ℝ}

/-- A single ordered pair of adjacent, equal-width bins inside one test block. -/
def FivePair (a : ℝ) (B : Bins) : Prop :=
  ∃ b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+28 ∧
    (b,c) ∈ B ∧ (c,d) ∈ B ∧ c-b = d-c

/-- Every bin lying fully inside this block survives the change from B to D. -/
def KeepsOn (a : ℝ) (B D : Bins) : Prop :=
  ∀ e ∈ B, a ≤ e.1 → e.2 ≤ a+28 → e ∈ D

theorem KeepsOn.trans (h : KeepsOn a B D) (h' : KeepsOn a D K) : KeepsOn a B K :=
  fun e he hl hr => h' e (h e he hl hr) hl hr

theorem FivePair.keep (h : FivePair a B) (h' : KeepsOn a B D) : FivePair a D := by
  obtain ⟨b,c,d,hb,hc,hd,hr,h1,h2,he⟩ := h
  exact ⟨b,c,d,hb,hc,hd,hr,h' _ h1 hb.le (hd.trans hr).le,
    h' _ h2 (hb.trans hc).le hr.le,he⟩

theorem fiveCenter_true (i : Fin 5) : fiveCenter true i = 4*(i.val+1:ℝ) := by
  fin_cases i <;> norm_num [fiveCenter]

private theorem four_crossings (h : FivePattern true a Z)
    (hb : ThinNear false Z B) (hk : KeepsOn a B D) :
    ∃ f : Fin 4 → ℝ × ℝ, Function.Injective f ∧ (∀ i, f i ∈ D) ∧
      (∀ i, |(f i).1 - (a + 4*i.val + 4)| ≤ 0.001) ∧
      (∀ i, |(f i).2 - (a + 4*i.val + 8)| ≤ 0.001) := by
  have he (i : Fin 4) : ∃ e ∈ B, |e.1 - (a + 4*i.val + 4)| ≤ 0.001 ∧
      |e.2 - (a + 4*i.val + 8)| ≤ 0.001 := by
    have h1 : a + 4*i.val+4 = a + fiveCenter true i.castSucc := by
      rw [fiveCenter_true,Fin.val_castSucc]; ring
    have h2 : a + 4*i.val+8 = a + fiveCenter true i.succ := by
      rw [fiveCenter_true,Fin.val_succ,Nat.cast_add_one]; ring
    rw [h1,h2]
    exact h.cross hb _ _ (by linarith) (by linarith)
  choose f hf h1 h2 using he
  refine ⟨f,?_,?_,h1,h2⟩
  · have hmono : StrictMono (fun i => (f i).1) := by
      intro i j hij
      have hij' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
      linarith [(abs_le.mp (h1 i)).2,(abs_le.mp (h1 j)).1]
    exact fun i j h => hmono.injective (congrArg Prod.fst h)
  · intro i
    have hi : (i.val:ℝ) < 4 := by exact_mod_cast i.isLt
    exact hk _ (hf i) (by linarith [(abs_le.mp (h1 i)).1,Nat.cast_nonneg (α := ℝ) i.val])
      (by linarith [(abs_le.mp (h2 i)).2])

private theorem keeps_other_blocks {l r b c d : ℝ} {i : ℕ}
    (hl : 28*i ≤ l) (hr : r ≤ 28*i+28) (j : ℕ) (hne : j ≠ i) :
    KeepsOn (28*j) D (insertFour (outerBins D l r) l b c d r) := by
  intro e he he1 he2
  apply insertFour_subset
  refine Finset.mem_filter.mpr ⟨he,?_⟩
  rcases hne.lt_or_gt with hj|hj
  · have : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hj
    left; linarith
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj
    right; linarith

private theorem four_removal (h : ThinCover Z D) {f : Fin 4 → ℝ × ℝ}
    (hi : Function.Injective f) (hf : ∀ i, f i ∈ D)
    (h1 : ∀ i, |(f i).1 - (a + 4*i.val + 4)| ≤ 0.001)
    (h2 : ∀ i, |(f i).2 - (a + 4*i.val + 8)| ≤ 0.001) :
    let K := outerBins D (f 0).1 (f 3).2
    K.card + 4 ≤ D.card ∧ thinCubes K + 4*3.998^3/12 ≤ thinCubes D := by
  have hl : |(f 0).1 - (a + 4)| ≤ 0.001 := by simpa using h1 0
  have hr : |(f 3).2 - (a + 12 + 8)| ≤ 0.001 := by convert h2 3 using 1; norm_num
  refine h.outer_four hf hi (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · linarith [(abs_le.mp hl).2,(abs_le.mp (h2 i)).1,Nat.cast_nonneg (α := ℝ) i.val]
  · have hi : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 from Nat.le_of_lt_succ i.isLt)
    linarith [(abs_le.mp hr).1,(abs_le.mp (h1 i)).2]
  · linarith [(abs_le.mp (h1 i)).2,(abs_le.mp (h2 i)).1]

/-- Replace one marked block in the current cover, using just the four
crossings of the original near-minimizer. This preserves all bins in every
other block, so it may be iterated without maintaining near-optimality. -/
theorem FivePattern.replace {i : ℕ} (h : FivePattern true (28*i) Z)
    (hb : ThinNear false Z B) (hd : ThinCover Z D) (hk : KeepsOn (28*i) B D) :
    ∃ K, ThinCover Z K ∧ K.card ≤ D.card ∧ thinCubes K ≤ thinCubes D + 1/2 ∧
      FivePair (28*i) K ∧ ∀ j : ℕ, j ≠ i → KeepsOn (28*j) D K := by
  obtain ⟨f,hi,hf,h1,h2⟩ := four_crossings h hb hk
  obtain ⟨hc,hu⟩ := four_removal hd hi hf h1 h2
  obtain ⟨w,hw,he⟩ := h.1
  let l := (f 0).1
  let r := (f 3).2
  let b := w 1
  let c := w 2
  let d := w 3
  have hl : |l - (28*i + 4)| ≤ 0.001 := by simpa [l] using h1 0
  have hr : |r - (28*i + 12 + 8)| ≤ 0.001 := by convert h2 3 using 1; norm_num [r]
  have hb' : |b - (28*i + 8)| ≤ 0.001 := (hw 1).2
  have hc' : |c - (28*i + 12)| ≤ 0.001 := (hw 2).2
  have hd' : |d - (28*i + 16)| ≤ 0.001 := (hw 3).2
  rw [abs_le] at hl hr hb' hc' hd'
  have h₁ : l < b := by linarith
  have h₂ : b < c := by linarith
  have h₃ : c < d := by linarith
  have h₄ : d < r := by linarith
  let A := outerBins D l r
  refine ⟨insertFour A l b c d r, ?_, (insertFour_card _ _ _ _ _ _).trans hc, ?_, ?_,
    keeps_other_blocks (by linarith) (by linarith)⟩
  · exact hd.splice_four (hd.left_boundary (hf 0)) (hd.right_boundary (hf 3))
      (hd.knots _ (hf 0)).2.1 (hw 1).1 (hw 2).1 (hw 3).1 (hd.knots _ (hf 3)).2.2
      h₁ h₂ h₃ h₄
  · refine (insertFour_cubes A h₁.le h₂.le h₃.le h₄.le (by linarith) (by linarith)
      (by linarith) (by linarith)).trans ?_
    change thinCubes A + 4*3.998^3/12 ≤ thinCubes D at hu
    linarith only [hu]
  · have heq : 2*c = b + d := he rfl
    exact ⟨b,c,d,by linarith,h₂,h₃,by linarith,by simp [insertFour],by simp [insertFour],
      by linarith⟩

end OracleCount.PseudoRegular
