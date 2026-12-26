module

public import GridH1.FittedTurns

/-! A jump against the local slope needs an exceptional interval.
The determinant at a nearby rational center sets a minimum width. -/
open Set MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G m N z i j : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a l t r : ℝ} {O : Set ℝ} {S : Finset ℕ}

/-- No Calm witness can lie in the pair or within one pair length of it. -/
theorem reverse_isolated (fit : GridFit f X G P) (hf : Dens f g)
    (calm : OracleCount.Calm g a A B O) (hl : A ≤ l) (hr : r ≤ B)
    (e : (l,t) ∈ P) (d : (t,r) ∈ P)
    (rev : a*(sampleHeight X t r - sampleHeight X l t) < 0) :
    ∀ y ∈ Icc A B, l-y ≤ r-l → y-r ≤ r-l → y ∈ O := by
  intro y hy yl yr
  by_contra ho
  have lt := (fit.1.proper _ e).2.1
  have tr := (fit.1.proper _ d).2.1
  have slope := calm.near hf hl (lt.trans tr) hr hy ho yl yr
  have gap := run_mean_gap hf slope lt tr
  have merge := merge_contraction fit hf.cont e d
  change |sampleHeight X t r - sampleHeight X l t - (runMean f t r - runMean f l t)| ≤
    |runMean f t r - runMean f l t| at merge
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha] at gap
    have h : 0 ≤ runMean f t r - runMean f l t := by
      linarith [(abs_le.mp gap).1,mul_nonneg ha (sub_nonneg.mpr (lt.trans tr).le)]
    rw [abs_of_nonneg h] at merge
    exact rev.not_ge (mul_nonneg ha (by linarith [(abs_le.mp merge).1]))
  · rw [abs_of_nonpos ha] at gap
    have h : runMean f t r - runMean f l t ≤ 0 := by
      linarith [(abs_le.mp gap).2,mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr (lt.trans tr).le)]
    rw [abs_of_nonpos h] at merge
    exact rev.not_ge (mul_nonneg_of_nonpos_of_nonpos ha (by linarith [(abs_le.mp merge).2]))

theorem off_center_width (seq : GridSeq P G m s) (hn : 0 < n) (hg : 0 < G)
    (hi : i < m) {p q : ℕ} (hq : 0 < q)
    (ne : seqHeight X G s i ≠ (p:ℝ)/(((n:ℝ)/G)*q)) :
    1 ≤ (n:ℝ)*q*((s (i+1):ℝ)/G-(s i:ℝ)/G) *
      |seqHeight X G s i - (p:ℝ)/(((n:ℝ)/G)*q)| := by
  let b := gridCum X G (s (i+1)) - gridCum X G (s i)
  let D := s (i+1)-s i
  have hd : 0 < D := Nat.sub_pos_of_lt (seq.lt i hi)
  let ν := (n:ℝ)/G
  have hv : 0 < ν := by unfold ν; positivity
  have eq : seqHeight X G s i - (p:ℝ)/(ν*q) = ((b:ℝ)*q-p*D)/(ν*q*D) := by
    rw [← bin_density hn hg seq X i hi]
    change (b:ℝ)/D/ν - _ = _
    field_simp
  have det : b*q ≠ p*D := by
    intro h
    have e : (b:ℝ)*q = p*D := by exact_mod_cast h
    rw [e,sub_self,zero_div] at eq
    exact ne (sub_eq_zero.mp eq)
  have one : (1:ℝ) ≤ |(b:ℝ)*q-p*D| := by
    rcases lt_or_gt_of_ne det with h|h
    · have : (b:ℝ)*q+1 ≤ p*D := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (p:ℝ)*D+1 ≤ b*q := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have scale : (n:ℝ)*q*((s (i+1):ℝ)/G-(s i:ℝ)/G) = ν*q*D := by
    unfold D ν
    rw [Nat.cast_sub (seq.lt i hi).le]
    ring
  rw [scale,eq,abs_div,abs_of_pos (by positivity : 0 < ν*q*D),
    mul_div_cancel₀ _ (by positivity : ν*q*D ≠ 0)]
  exact one

private theorem step_down {h : ℕ → ℝ} (lt : i < j) (drop : h j < h i) :
    ∃ k, i ≤ k ∧ k < j ∧ h (k+1) < h k := by
  by_contra! no
  exact drop.not_ge (show h i ≤ h j from by
    clear drop
    suffices ∀ t, i ≤ t → t ≤ j → h i ≤ h t from this j lt.le le_rfl
    intro t it
    induction t, it using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t it ih => exact fun tj => (ih (by omega)).trans (no t it tj))

theorem FittedExcursion.reverse (exc : FittedExcursion X P G m N s A B C R v w H η O S z i j)
    (lt : i < j) (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) :
    ∃ k, i ≤ k ∧ k < j ∧ a*(seqHeight X G s (k+1)-seqHeight X G s k) < 0 := by
  obtain ⟨up,down⟩ := exc.turns lt geom seq fit hf calm hn hg hA
  have h := geom.budget
  rcases lt_or_gt_of_ne geom.slope with ha|ha
  · obtain ⟨l,r,il,lr,rj,mv⟩ := up
    obtain ⟨k,lk,kr,d⟩ := step_down (h := fun t => -seqHeight X G s t) lr (by linarith)
    exact ⟨k,il.trans lk,kr.trans_le rj,mul_neg_of_neg_of_pos ha (by linarith)⟩
  · obtain ⟨l,r,il,lr,rj,mv⟩ := down
    obtain ⟨k,lk,kr,d⟩ := step_down (h := seqHeight X G s) lr (by linarith)
    exact ⟨k,il.trans lk,kr.trans_le rj,mul_neg_of_pos_of_neg ha (by linarith)⟩

end OracleCount.GridH1
