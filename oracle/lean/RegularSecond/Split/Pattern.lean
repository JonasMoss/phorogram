module
public import RegularSecond.Split.Geometry

/-! # Integer and half-integer phases

On the integer menu the perturbation at 1 is invisible. On the full
family it can force the fractional part close to 1/2. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineFormula LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {A D d ε η κ T : ℝ} {rev : Bool} {B : Family} {N : ℕ} {P L R : Curve}


def Allowed (rev : Bool) (B : Family) := fixedGrids ⊆ B ∧ (rev = true → B ⊆ fixedGrids)

def narrow (rev : Bool) (B : Family) := if rev then integerGrids else B
def wide (rev : Bool) (B : Family) := if rev then B else integerGrids
def bonus (rev : Bool) (D : ℝ) := if rev then 24*D else 4*D
def applyLens (rev : Bool) (P L : Curve) : Curve := fun h a => P h a + if rev then L h a else 0

structure Pattern (rev : Bool) (B : Family) (N : ℕ) (D ε η T : ℝ) (Q : Curve) : Prop where
  top : ∀ G ∈ B, Core N G → Q G.1 G.2 ≤ 60*D*LineValues.scale N
  focus : 7*D*LineValues.scale N ≤ Q (point N (offset rev)) 0
  quiet : ∀ G ∈ narrow rev B, Core N G → band N η G.1 → T ≤ |1/G.1-N| →
    Q G.1 G.2 ≤ 6*D*LineValues.scale N
  upper : ∀ G ∈ wide rev B, Core N G → band N η G.1 →
    Q G.1 G.2 ≤ (bonus rev D + 2*ε)*LineValues.scale N
  integer : ∀ G ∈ integerGrids, Core N G → band N η G.1 → Q G.1 G.2 ≤ 12*D*LineValues.scale N
  lower : ∀ m : ℕ, Win N (point m (offset (!rev))) → band N η (point m (offset (!rev))) →
    (bonus rev D - 2*ε)*LineValues.scale N ≤ Q (point m (offset (!rev))) 0

theorem no_half {m : ℕ} : ¬ phase (1/2) (min κ (1/8)) (1/(m:ℝ)) := by
  rintro ⟨j,h⟩
  rw [one_div_one_div] at h
  obtain ⟨h1,h2⟩ := abs_le.mp (h.trans (min_le_right _ _))
  rcases le_or_gt m j with h|h
  · linarith [show (m:ℝ) ≤ j by exact_mod_cast h]
  · linarith [show (j:ℝ)+1 ≤ m by exact_mod_cast h]

theorem pattern (hB : Allowed rev B) (hn : 2 ≤ N) (hD : 0 < D) (he : 0 < ε)
    (hη0 : 0 < η) (hk : 0 < κ) (hη : η ≤ min κ (1/8))
    (hw : Waves rev N D ε κ T P) (hl : Lens N (20*D) ε η (min κ (1/8)) L) :
    Pattern rev B N D ε η T (applyLens rev P L) := by
  have hs := LineValues.scale_pos hn
  have hp := mul_pos hD hs
  have he' := mul_pos he hs
  have hm {h : ℝ} (h0 : band N η h) : band N κ h :=
    h0.trans (mul_le_mul_of_nonneg_right (hη.trans (min_le_left _ _)) (by positivity))
  have hz : Win N (1/(N:ℝ)) := win_self (by omega)
  cases rev
  · refine ⟨fun G _ h => ?_,by simpa [applyLens,point] using hw.high,
      fun G _ h _ ht => by simpa [applyLens] using hw.low G.1 G.2 h ht, ?_,
      fun G _ h _ => by simpa [applyLens] using hw.top G.1 G.2 h,?_⟩
    · simp [applyLens]
      linarith [hw.top G.1 G.2 h]
    · rintro _ ⟨m,hmo,rfl⟩ h h'
      have e := (abs_le.mp (hw.cancel _ h (hm h') ⟨m,by simp [offset,hk.le]⟩)).2
      simp [bonus, applyLens] at e ⊢
      linarith
    · intro m h h'
      have e := (abs_le.mp (hw.cancel _ h (hm h') ⟨m,by simp [offset,point,hk.le]⟩)).1
      simp [bonus,applyLens] at e ⊢
      linarith
  · have e0 (G : ℝ × ℝ) (h : G ∈ B) : G.2 = 0 := (hB.2 rfl h).2
    have hz' : band N η (1/(N:ℝ)) → L (1/(N:ℝ)) 0 = 0 := fun hb => hl.miss _ hz hb no_half

    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [applyLens,ite_true,wide,narrow,bonus,offset,Bool.not_true,Bool.false_eq_true,ite_false]
    · intro G hg h
      rw [e0 _ hg]
      linarith [hw.top G.1 0 h,hl.top _ h]
    · have eq := hz' (by simp [band]; positivity)
      have e := hw.high
      simp only [offset,ite_true,add_zero] at e
      unfold point
      rw [add_zero,eq,add_zero]
      exact e
    · rintro _ ⟨m,_,rfl⟩ h hb ht
      dsimp only
      rw [hl.miss _ h hb no_half, add_zero]
      exact hw.low _ _ h ht
    · intro G hg h hb
      rw [e0 _ hg]
      by_cases hc : phase (1/2) (min κ (1/8)) G.1
      · obtain ⟨m,hc⟩ := hc
        have hph : phase (offset (!true)) κ G.1 := ⟨m,hc.trans (min_le_left _ _)⟩
        linarith [(abs_le.mp (hw.cancel _ h (hm hb) hph)).2,hl.near _ h hb]
      · rw [hl.miss _ h hb hc]
        linarith [hw.top _ 0 h]
    · rintro _ ⟨m,_,rfl⟩ h hb
      dsimp only
      rw [hl.miss _ h hb no_half,add_zero]
      exact hw.top _ _ h
    · intro m h hb
      have e := (abs_le.mp (hw.cancel _ h (hm hb)
        ⟨m,by simp [offset,point,hk.le]⟩)).1
      linarith [hl.high _ h hb ⟨m, by simp [point]⟩]

end OracleCount.RegularSecond.Split
