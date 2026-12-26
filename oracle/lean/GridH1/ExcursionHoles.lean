module

public import GridH1.ReverseJump

/-! Deterministic holes needed to support a fitted excursion. -/
open Set MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G m N z i j : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a : ℝ} {O : Set ℝ} {S : Finset ℕ}

def holeScale (n N : ℕ) (a R v w : ℝ) :=
  n*(2*R)*(2*(|a| *(width N+(width N+w)/8))+v/2)

/-- The pair and a nearby witness. All conditions are independent of the sample. -/
def HoleCell (N z : ℕ) (A B w L : ℝ) (O : Set ℝ) : Prop :=
  (∃ x ∈ Icc (left N z) (right N z), ∃ y ∈ Icc A B, y ∉ O ∧ |y-x| ≤ w) ∧
  ∃ l r : ℝ, left N z ≤ l ∧ r ≤ right N z ∧ A ≤ l ∧ l < r ∧ r ≤ B ∧
    1 < L*(r-l) ∧ ∀ y ∈ Icc A B, l-y ≤ r-l → y-r ≤ r-l → y ∈ O

theorem FittedExcursion.hole (exc : FittedExcursion X P G m N s A B C R v w H η O S z i j)
    (lt : i < j) (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) :
    HoleCell N z A B w (holeScale n N a R v w) O := by
  obtain ⟨k,ik,kj,rev⟩ := exc.reverse lt geom seq fit hf calm hn hg hA
  obtain ⟨⟨x,_,bi⟩,⟨_,_,bj⟩,ci,_,endpt,_⟩ := exc
  have mem : (s i:ℝ)/G ∈ Ioc (left N z) (right N z) := by
    rw [← ci]
    exact cellOf_mem (hA.trans_le bi.left)
  have len := (sub_le_sub endpt mem.1.le).trans_eq (right_sub_left _ _)
  have loc : (x:ℝ)/G ∈ Icc ((s i:ℝ)/G) ((s (j+1):ℝ)/G) :=
    ⟨bi.loc.1,bi.loc.2.trans (grid_le G (seq.le_of_le (Nat.succ_le_succ lt.le) bj.idx))⟩
  have kl := grid_le G (seq.le_of_le ik (kj.trans bj.idx).le)
  have kr := grid_le G (seq.le_of_le (Nat.succ_le_succ (show k+1 ≤ j from kj)) bj.idx)
  have el := seq.mem k (kj.trans bj.idx)
  have er := seq.mem (k+1) (lt_of_le_of_lt kj bj.idx)
  have tl := (fit.1.proper _ el).2.1
  have tr := (fit.1.proper _ er).2.1
  refine ⟨⟨_,⟨mem.1.le.trans loc.1,loc.2.trans endpt⟩,bi.good⟩,_,_,mem.1.le.trans kl,
    kr.trans endpt,bi.left.trans kl,tl.trans tr,kr.trans bj.right,?_,
    reverse_isolated fit hf calm (bi.left.trans kl) (kr.trans bj.right) el er rev⟩
  obtain ⟨q,p,hq,_,qr,near⟩ := bi.resonant
  rw [bin_density hn hg seq X i bi.idx] at near
  let c := (p:ℝ)/(((n:ℝ)/G)*q)
  obtain ⟨b,kb,bk,ne⟩ : ∃ b, k ≤ b ∧ b ≤ k+1 ∧ seqHeight X G s b ≠ c := by
    by_cases h : seqHeight X G s k = c
    · refine ⟨k+1,by omega,le_rfl,fun h' => ?_⟩
      rw [h,h',sub_self,mul_zero] at rev
      exact lt_irrefl _ rev
    exact ⟨k,le_rfl,by omega,h⟩
  have ib := ik.trans kb
  have bj' := bk.trans (show k+1 ≤ j from kj)
  have bm := bj'.trans_lt bj.idx
  have bw : (s (b+1):ℝ)/G-(s b:ℝ)/G ≤ (s (k+2):ℝ)/G-(s k:ℝ)/G :=
    sub_le_sub (grid_le G (seq.le_of_le (Nat.succ_le_succ bk)
      (Nat.succ_le_succ (show k+1 ≤ j from kj) |>.trans bj.idx)))
      (grid_le G (seq.le_of_le kb bm.le))
  obtain ⟨u,pts⟩ := run_points fit hf.cont seq
  have ub := pts.ordered seq ib bm
  have li := (pts i bi.idx).1.1.le
  have br := (pts b bm).1.2.le.trans (grid_le G (seq.le_of_le (Nat.succ_le_succ bj') bj.idx))
  obtain ⟨y,hy,ho,close⟩ := bi.good
  have bound := calm_variation hf calm bi.left (li.trans (ub.trans br)) bj.right loc hy ho close
  have variation := intervalIntegral.integral_mono_interval li ub br
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.int _ _).abs
  have dist : |seqHeight X G s b - c| ≤ 2*(|a| *(width N+(width N+w)/8))+v/2 := by
    refine (abs_sub_le _ (seqHeight X G s i) _).trans (add_le_add ?_ near)
    linarith only [pts.span seq fit hf ib bm,variation,bound,
      mul_le_mul_of_nonneg_left len (abs_nonneg a)]
  have wpos : 0 < (s (b+1):ℝ)/G-(s b:ℝ)/G := sub_pos.mpr (fit.1.proper _ (seq.mem b bm)).2.1
  have dpos := abs_pos.mpr (sub_ne_zero.mpr ne)
  have det := off_center_width seq hn hg bm hq ne
  unfold holeScale
  rw [mul_right_comm]
  refine det.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ?_ dist (by positivity) (dpos.trans_le dist))
  · exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left qr (by positivity : (0:ℝ) < n))
      wpos).trans_le (mul_le_mul_of_nonneg_left bw (mul_nonneg (by positivity)
        ((Nat.cast_nonneg q).trans qr.le)))

/-- The rank uses only variation on the part of the cell inside the patch. -/
theorem cell_excursion_bound (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O) (hA : 0 < A) :
    packRank (FittedExcursion X P G m N s A B C R v w H η O S z) m ≤
      ⌊2*(|a| *(width N+(width N+w)/8))/η⌋₊ := by
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  let L := max A (left N z)
  let V (r : ℝ) := ∫ t in L..r, |g t|
  let b (i : ℕ) := ⌊2*V (u i)/η⌋₊
  let E := FittedExcursion X P G m N s A B C R v w H η O S z
  have he := geom.budget
  have mono (i j) (ij : i ≤ j) (jm : j < m) : b i ≤ b j := by
    have h := intervalIntegral.integral_nonneg_of_forall (p.ordered seq ij jm)
      (μ := volume) (fun t => abs_nonneg (g t))
    have e := intervalIntegral.integral_add_adjacent_intervals (hf.int L (u i)).abs
      (hf.int (u i) (u j)).abs
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by unfold V; linarith) he.le)
  have step (i j) (lt : i < j) (e : E i j) :
      b i < b j ∧ b j ≤ ⌊2*(|a| *(width N+(width N+w)/8))/η⌋₊ := by
    obtain ⟨⟨k,_,bi⟩,⟨_,_,bj⟩,ci,_,endpt,x,hx,y,hy,bad⟩ := e
    have mem : (s i:ℝ)/G ∈ Ioc (left N z) (right N z) := by
      rw [← ci]
      exact cellOf_mem (hA.trans_le bi.left)
    have lo : L ≤ (s i:ℝ)/G := max_le bi.left mem.1.le
    have li := lo.trans (p i bi.idx).1.1.le
    have ij := p.ordered seq lt.le bj.idx
    have jr := (p j bj.idx).1.2.le
    constructor
    · have span (l r) (il : i ≤ l) (lr : l ≤ r) (rj : r ≤ j) :
          |seqHeight X G s r - seqHeight X G s l| ≤ 2*(∫ t in u i..u j, |g t|) := by
        have rm := rj.trans_lt bj.idx
        exact (p.span seq fit hf lr rm).trans (mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval (p.ordered seq il (lr.trans_lt rm))
            (p.ordered seq lr rm) (p.ordered seq rj bj.idx)
            (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.int _ _).abs) (by norm_num))
      obtain ⟨l,il,lj,ex⟩ := inner_bin (X := X) seq fit.1 lt.le bj.idx hx
      obtain ⟨r,ir,rj,ey⟩ := inner_bin (X := X) seq fit.1 lt.le bj.idx hy
      rw [ex,ey] at bad
      have cost : η < 2*(∫ t in u i..u j, |g t|) := by
        have h := (le_add_of_nonneg_left geom.thick).trans_lt bad
        rcases le_total r l with rl|lr
        · exact h.trans_le (span r l ir rl lj)
        rw [abs_sub_comm] at h
        exact h.trans_le (span l r il lr rj)
      have nn : 0 ≤ V (u i) := intervalIntegral.integral_nonneg_of_forall li (fun _ => abs_nonneg _)
      have hb : (b i:ℝ)*η ≤ 2*V (u i) :=
        (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
      apply Nat.le_floor
      rw [le_div_iff₀ he,Nat.cast_succ]
      have add : V (u i) + (∫ t in u i..u j, |g t|) = V (u j) :=
        intervalIntegral.integral_add_adjacent_intervals (hf.int _ _).abs (hf.int _ _).abs
      linarith only [hb,add,cost]
    · obtain ⟨y',hy',ho,close⟩ := bi.good
      have loc : (k:ℝ)/G ∈ Icc L ((s (j+1):ℝ)/G) :=
        ⟨lo.trans bi.loc.1,bi.loc.2.trans (grid_le G (seq.le_of_le (Nat.succ_le_succ lt.le) bj.idx))⟩
      have bound := calm_variation hf calm (le_max_left _ _) (li.trans (ij.trans jr))
        bj.right loc hy' ho close
      have len := (sub_le_sub endpt (le_max_right A (left N z))).trans_eq (right_sub_left _ _)
      have h : V (u j) ≤ ∫ t in L..((s (j+1):ℝ)/G), |g t| :=
        intervalIntegral.integral_mono_interval le_rfl (li.trans ij) jr
          (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.int _ _).abs
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_right _ he.le
      unfold L at *
      linarith only [h,bound,mul_le_mul_of_nonneg_left len (abs_nonneg a)]
  refine packRank_le b (fun i j lt e => (step i j lt e).1.trans_le (step i j lt e).2) ?_
  intro i j l r lt e jl _ er
  exact (step i j lt e).1.trans_le (mono _ _ jl er.1.choose_spec.2.idx)

def holeCells (P : Bins) (N : ℕ) (A B w L : ℝ) (O : Set ℝ) :=
  (patchCells P N A B).filter fun z => HoleCell N z A B w L O

theorem fittedCharge_le_holes (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) :
    fittedCharge X P G m N s A B C R v w H η O S ≤
      ((holeCells P N A B w (holeScale n N a R v w) O).card:ℝ) *
        (⌊2*(|a| *(width N+(width N+w)/8))/η⌋₊:ℝ) := by
  unfold holeCells fittedCharge
  rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · exact Nat.cast_le.mpr (cell_excursion_bound geom seq fit hf calm hA)
  · next no =>
    let E := FittedExcursion X P G m N s A B C R v w H η O S z
    have empty (i j) (lt : i < j) (e : E i j) : False :=
      no (FittedExcursion.hole e lt geom seq fit hf calm hn hg hA)
    have h : packRank E m ≤ 0 := packRank_le (fun _ => 0)
      (fun _ _ lt e => (empty _ _ lt e).elim) (fun _ _ _ _ lt e => (empty _ _ lt e).elim)
    exact_mod_cast h

end OracleCount.GridH1
