module

public import GridH1.FittedRuns

/-! Each charged interval contains a large rise and a large fall. -/
open Set MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G m N z i j : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a : ℝ} {O : Set ℝ} {S : Finset ℕ}

def Rise (h : ℕ → ℝ) (η : ℝ) (i j : ℕ) : Prop :=
  ∃ l r, i ≤ l ∧ l < r ∧ r ≤ j ∧ η/2 < h r - h l

private theorem rise_of_range {h : ℕ → ℝ} (he : 0 < η) (hv : 0 ≤ v)
    (endpts : h i - h j ≤ v) {l r : ℕ} (hl : i ≤ l ∧ l ≤ j) (hr : i ≤ r ∧ r ≤ j)
    (large : v+η < h r - h l) : Rise h η i j := by
  by_contra no
  have small (k t : ℕ) (ik : i ≤ k) (kt : k ≤ t) (tj : t ≤ j) : h t - h k ≤ η/2 := by
    rcases kt.eq_or_lt with eq|lt
    · rw [eq,sub_self]; positivity
    exact le_of_not_gt fun bad => no ⟨k,t,ik,lt,tj,bad⟩
  -- For a downward excursion the complementary pieces must rise.
  rcases le_total l r with le|le
  · have := small l r hl.1 le hr.2
    linarith
  linarith [small i r le_rfl hr.1 hr.2,small l j hl.1 hl.2 le_rfl]

theorem FittedExcursion.turns (exc : FittedExcursion X P G m N s A B C R v w H η O S z i j)
    (lt : i < j) (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) :
    Rise (seqHeight X G s) η i j ∧ Rise (fun t => -seqHeight X G s t) η i j := by
  obtain ⟨⟨k,_,bi⟩,⟨_,_,bj⟩,ci,_,endpt,x,hx,y,hy,bad⟩ := exc
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  have mem : (s i:ℝ)/G ∈ Ioc (left N z) (right N z) := by
    rw [← ci]
    exact cellOf_mem (hA.trans_le bi.left)
  have len := (sub_le_sub endpt mem.1.le).trans_eq (right_sub_left _ _)
  have ij := p.ordered seq lt.le bj.idx
  have li := (p i bi.idx).1.1.le
  have jr := (p j bj.idx).1.2.le
  obtain ⟨y',hy',ho,close⟩ := bi.good
  have loc : (k:ℝ)/G ∈ Icc ((s i:ℝ)/G) ((s (j+1):ℝ)/G) :=
    ⟨bi.loc.1,bi.loc.2.trans (grid_le G (seq.le_of_le (Nat.succ_le_succ lt.le) bj.idx))⟩
  have bound := calm_variation hf calm bi.left (li.trans (ij.trans jr)) bj.right loc hy' ho close
  have variation := intervalIntegral.integral_mono_interval li ij jr
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.int _ _).abs
  have gap : 2*(∫ z in u i..u j, |g z|)+v < 1/(((n:ℝ)/G)*R^2)/4 := by
    linarith only [geom.spacing,variation,bound,mul_le_mul_of_nonneg_left len (abs_nonneg a)]
  have ends := abs_le.mp (p.band_run seq fit hf hn hg lt.le bj.idx bi.resonant bj.resonant gap).1
  obtain ⟨l,il,lj,ex⟩ := inner_bin (X := X) seq fit.1 lt.le bj.idx hx
  obtain ⟨r,ir,rj,ey⟩ := inner_bin (X := X) seq fit.1 lt.le bj.idx hy
  rw [ex,ey] at bad
  have up : seqHeight X G s i - seqHeight X G s j ≤ v := by linarith only [ends]
  have down : -seqHeight X G s i - -seqHeight X G s j ≤ v := by linarith only [ends]
  rcases lt_abs.mp bad with h|h
  · exact ⟨rise_of_range geom.budget geom.thick up ⟨ir,rj⟩ ⟨il,lj⟩ h,
      rise_of_range geom.budget geom.thick down ⟨il,lj⟩ ⟨ir,rj⟩ (by linarith only [h])⟩
  · exact ⟨rise_of_range geom.budget geom.thick up ⟨il,lj⟩ ⟨ir,rj⟩ (by linarith only [h]),
      rise_of_range geom.budget geom.thick down ⟨ir,rj⟩ ⟨il,lj⟩ (by linarith only [h])⟩

theorem packRank_shrink {E F : ℕ → ℕ → Prop}
    (shrink : ∀ i j, i < j → E i j → ∃ l r, i ≤ l ∧ l < r ∧ r ≤ j ∧ F l r) :
    packRank E m ≤ packRank F m := by
  suffices ∀ t k, Packed E t k → k ≤ packRank F t from this _ _ (packRank_spec E m)
  intro t k p
  induction p with
  | nil => exact Nat.zero_le _
  | @step i j t k _ lt e le ih =>
    obtain ⟨l,r,il,lr,rj,f⟩ := shrink i j lt e
    exact (Nat.succ_le_of_lt ((ih.trans (packRank_mono F il)).trans_lt
      (packRank_lt lr f))).trans (packRank_mono F (rj.trans le))

/-- A move uses only complete bins and is independent of the selected sites. -/
def cellMove (G m N : ℕ) (s : ℕ → ℕ) (h : ℕ → ℝ) (η : ℝ) (z l r : ℕ) : Prop :=
  r < m ∧ left N z < (s l:ℝ)/G ∧ (s (r+1):ℝ)/G ≤ right N z ∧ η/2 < h r - h l

def turnCount (G m N : ℕ) (s : ℕ → ℕ) (h : ℕ → ℝ) (η : ℝ) (z : ℕ) :=
  min (packRank (cellMove G m N s h η z) m)
    (packRank (cellMove G m N s (fun t => -h t) η z) m)

theorem fittedCharge_le_turns (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) :
    fittedCharge X P G m N s A B C R v w H η O S ≤
      ∑ z ∈ patchCells P N A B, (turnCount G m N s (seqHeight X G s) η z : ℝ) := by
  apply Finset.sum_le_sum
  intro z _
  let E := FittedExcursion X P G m N s A B C R v w H η O S z
  have aux (h : ℕ → ℝ) (rise : ∀ i j, i < j → E i j → Rise h η i j) :
      packRank E m ≤ packRank (cellMove G m N s h η z) m := by
    apply packRank_shrink
    intro i j lt e
    obtain ⟨l,r,il,lr,rj,move⟩ := rise i j lt e
    obtain ⟨⟨_,_,bi⟩,⟨_,_,bj⟩,ci,_,endpt,_⟩ := e
    have mem : (s i:ℝ)/G ∈ Ioc (left N z) (right N z) := by
      rw [← ci]
      exact cellOf_mem (hA.trans_le bi.left)
    refine ⟨l,r,il,lr,rj,rj.trans_lt bj.idx,?_,?_,move⟩
    · exact mem.1.trans_le (grid_le G (seq.le_of_le il ((lr.le.trans rj).trans bj.idx.le)))
    · exact (grid_le G (seq.le_of_le (Nat.succ_le_succ rj) bj.idx)).trans endpt
  exact Nat.cast_le.mpr (le_min
    (aux _ fun _ _ lt e => (FittedExcursion.turns e lt geom seq fit hf calm hn hg hA).1)
    (aux _ fun _ _ lt e => (FittedExcursion.turns e lt geom seq fit hf calm hn hg hA).2))

theorem turnCount_zero {h : ℕ → ℝ}
    (quiet : (∀ l r, l < r → ¬ cellMove G m N s h η z l r) ∨
      (∀ l r, l < r → ¬ cellMove G m N s (fun t => -h t) η z l r)) :
    turnCount G m N s h η z = 0 := by
  have zero (E : ℕ → ℕ → Prop) (no : ∀ l r, l < r → ¬ E l r) : packRank E m = 0 :=
    Nat.eq_zero_of_le_zero (packRank_le (fun _ => 0)
      (fun i j lt e => (no i j lt e).elim) (fun i j _ _ lt e => (no i j lt e).elim))
  unfold turnCount
  rcases quiet with a|a <;> simp [zero _ a]

end OracleCount.GridH1
