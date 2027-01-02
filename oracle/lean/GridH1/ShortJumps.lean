module

public import GridH1.HoleProbability

/-! Pay for short reverse jumps by the fine cells containing their knots. -/
open Set MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G m N M z i j : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a c D : ℝ} {O : Set ℝ} {S : Finset ℕ}

def fineKnots (P : Bins) (N M z : ℕ) :=
  ((posKnots P).image (cellOf M)).filter fun q => q/2^(M-N) = z

def ramp (M q : ℕ) (x : ℝ) :=
  min (3*width M) (max 0 (x-(left M q-width M)))

def coverLength (P : Bins) (N M z : ℕ) (x : ℝ) :=
  ∑ q ∈ fineKnots P N M z, ramp M q x

theorem ramp_mono (M q : ℕ) : Monotone (ramp M q) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (sub_le_sub h le_rfl))

theorem coverLength_mono (P : Bins) (N M z : ℕ) : Monotone (coverLength P N M z) :=
  fun _ _ h => Finset.sum_le_sum fun q _ => ramp_mono M q h

theorem coverLength_step {x t y : ℝ} (ht : cellOf M t ∈ fineKnots P N M z)
    (pos : 0 < t) (xt : x ≤ t) (ty : t ≤ y) (short : y-x ≤ width M) :
    y-x ≤ coverLength P N M z y - coverLength P N M z x := by
  let q := cellOf M t
  have h : t ∈ Ioc (left M q) (right M q) := cellOf_mem pos
  have eq (b : ℝ) (xb : x ≤ b) (by' : b ≤ y) : ramp M q b = b-(left M q-width M) := by
    unfold ramp
    rw [max_eq_right (by linarith [h.1]),min_eq_right (by linarith [h.2,right_sub_left M q])]
  unfold coverLength
  rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun k => ramp M k y - ramp M k x)
    (fun k _ => sub_nonneg.mpr (ramp_mono M k (xt.trans ty))) ht)
  change _ ≤ ramp M q y - ramp M q x
  rw [eq y (xt.trans ty) le_rfl,eq x le_rfl (xt.trans ty)]
  linarith

def cellEnergy (g : ℝ → ℝ) (N z : ℕ) := ∫ t in left N z..right N z, g t ^ 2

private theorem jump_cost {u : ℕ → ℝ} (p : RunPoints f G m s u)
    (seq : GridSeq P G m s) (fit : GridFit f X G P) (hf : Dens f g)
    (hm : i+1 < m) (hc : 0 < c) :
    c*|seqHeight X G s (i+1)-seqHeight X G s i| ≤
      c^2*(u (i+1)-u i) + ∫ t in u i..u (i+1), g t ^ 2 := by
  have hi : i < m := by omega
  have h := merge_contraction fit hf.cont (seq.mem i hi) (seq.mem (i+1) hm)
  dsimp only at h
  rw [← (p _ hm).2,← (p i hi).2] at h
  have le := p.ordered seq (Nat.le_succ i) hm
  have len := sub_nonneg.mpr le
  have cs := osc_sq hf le_rfl le le_rfl
  have est : |seqHeight X G s (i+1)-seqHeight X G s i| ≤ 2*|f (u (i+1))-f (u i)| := by
    unfold seqHeight
    generalize sampleHeight X ((s (i+1):ℝ)/G) ((s (i+1+1):ℝ)/G) -
      sampleHeight X ((s i:ℝ)/G) ((s (i+1):ℝ)/G) = b at *
    generalize f (u (i+1))-f (u i) = d at *
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h,le_abs_self d,neg_le_abs d])
  refine (mul_le_mul_of_nonneg_left est hc.le).trans ?_
  rcases len.eq_or_lt with e|e
  · have eq := sub_eq_zero.mp e.symm
    simp [eq]
  apply le_of_mul_le_mul_left _ e
  nlinarith only [cs,sq_abs (f (u (i+1))-f (u i)),
    sq_nonneg (c*(u (i+1)-u i)-|f (u (i+1))-f (u i)|)]

/-- Outside large holes a reverse excursion needs many distinct fine cells
or high local energy. The price c is arbitrary. -/
theorem FittedExcursion.short_cost
    (exc : FittedExcursion X P G m N s A B C R v w H η O S z i j)
    (lt : i < j) (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) (nm : N ≤ M)
    (no : ¬ HoleCell N z A B w (1/width M) O) (hc : 0 < c) :
    c*(η/2) < c^2*((fineKnots P N M z).card*(3*width M)) + cellEnergy g N z := by
  obtain ⟨up,down⟩ := exc.turns lt geom seq fit hf calm hn hg hA
  obtain ⟨⟨x,_,bi⟩,⟨_,_,bj⟩,ci,cj,endpt,_⟩ := exc
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  have mem : (s i:ℝ)/G ∈ Ioc (left N z) (right N z) := by
    rw [← ci]; exact cellOf_mem (hA.trans_le bi.left)
  have loc := bi.loc.2.trans (grid_le G (seq.le_of_le (Nat.succ_le_succ lt.le) bj.idx))
  let F := coverLength P N M z
  let E (t : ℝ) := ∫ b in left N z..t, g b ^ 2
  let U (k : ℕ) := c^2*F (u k) + E (u k)
  have step (k) (ik : i ≤ k) (kj : k < j) :
      0 ≤ U (k+1)-U k ∧ (a*(seqHeight X G s (k+1)-seqHeight X G s k) < 0 →
      c*|seqHeight X G s (k+1)-seqHeight X G s k| ≤ U (k+1)-U k) := by
    have km := kj.trans bj.idx
    have km' : k+1 < m := lt_of_le_of_lt kj bj.idx
    have ord := p.ordered seq (Nat.le_succ k) km'
    have add : E (u k) + (∫ b in u k..u (k+1), g b ^ 2) = E (u (k+1)) :=
      intervalIntegral.integral_add_adjacent_intervals (hf.sq _ _) (hf.sq _ _)
    unfold U
    constructor
    · have nn := intervalIntegral.integral_nonneg_of_forall (μ := volume) ord (fun b => sq_nonneg (g b))
      have h : F (u k) ≤ F (u (k+1)) := coverLength_mono P N M z ord
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg c),add,nn]
    intro rev
    have kl := grid_le G (seq.le_of_le ik km.le)
    have kr := grid_le G (seq.le_of_le (Nat.succ_le_succ (show k+1 ≤ j from kj)) bj.idx)
    have el := seq.mem k km
    have er := seq.mem (k+1) km'
    have tl := (fit.1.proper _ el).2.1
    have tr := (fit.1.proper _ er).2.1
    have short : (s (k+2):ℝ)/G - (s k:ℝ)/G ≤ width M := by
      by_contra! long
      refine no ⟨⟨_,⟨mem.1.le.trans bi.loc.1,loc.trans endpt⟩,bi.good⟩,_,_,mem.1.le.trans kl,
        kr.trans endpt,bi.left.trans kl,tl.trans tr,kr.trans bj.right,?_,
        reverse_isolated fit hf calm (bi.left.trans kl) (kr.trans bj.right) el er rev⟩
      rw [one_div,inv_mul_eq_div,one_lt_div (width_pos M)]
      exact long
    have pos := (hA.trans_le (bi.left.trans kl)).trans tl
    have hz : cellOf N ((s (k+1):ℝ)/G) = z := by
      unfold knotCell at ci cj
      exact le_antisymm ((cellOf_mono N (grid_le G (seq.le_of_le kj bj.idx.le))).trans_eq cj)
        (ci ▸ cellOf_mono N (grid_le G (seq.le_of_le (by omega : i ≤ k+1) km'.le)))
    have fine : cellOf M ((s (k+1):ℝ)/G) ∈ fineKnots P N M z := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_filter.mpr ⟨er,pos⟩,rfl⟩),?_⟩
      rw [cellOf_div (Nat.sub_le _ _) pos,show M-(M-N) = N by omega,hz]
    have h : u (k+1)-u k ≤ F (u (k+1))-F (u k) :=
      coverLength_step fine pos (p k km).1.2.le (p _ km').1.1.le
        ((sub_le_sub (p _ km').1.2.le (p k km).1.1.le).trans short)
    linarith only [jump_cost p seq fit hf km' hc,mul_le_mul_of_nonneg_left h (sq_nonneg c),add]
  have move : ∃ l r, i ≤ l ∧ l < r ∧ r ≤ j ∧ c*(η/2) < U r - U l := by
    have aux (h : ℕ → ℝ) (rise : Rise h η i j)
        (dir : ∀ k, h k < h (k+1) → a*(seqHeight X G s (k+1)-seqHeight X G s k) < 0)
        (abs : ∀ k, h (k+1)-h k ≤ |seqHeight X G s (k+1)-seqHeight X G s k|) :
        ∃ l r, i ≤ l ∧ l < r ∧ r ≤ j ∧ c*(η/2) < U r - U l := by
      obtain ⟨l,r,il,lr,rj,mv⟩ := rise
      refine ⟨l,r,il,lr,rj,(mul_lt_mul_of_pos_left mv hc).trans_le ?_⟩
      suffices ∀ t, l ≤ t → t ≤ j → c*(h t-h l) ≤ U t-U l from this r lr.le rj
      intro t tl
      induction t, tl using Nat.le_induction with
      | base => simp
      | succ t tl ih =>
        intro tj
        obtain ⟨nn,rev⟩ := step t (il.trans tl) tj
        have prev := ih (by omega)
        rcases le_or_gt (h (t+1)) (h t) with le|gt
        · linarith only [nn,prev,mul_le_mul_of_nonneg_left le hc.le]
        linarith only [prev,rev (dir t gt),mul_le_mul_of_nonneg_left (abs t) hc.le]
    rcases lt_or_gt_of_ne geom.slope with ha|ha
    · exact aux _ up (fun _ h => mul_neg_of_neg_of_pos ha (sub_pos.mpr h)) (fun _ => le_abs_self _)
    · exact aux _ down (fun _ h => mul_neg_of_pos_of_neg ha (by linarith))
        (fun k => by linarith only [neg_le_abs (seqHeight X G s (k+1)-seqHeight X G s k)])
  obtain ⟨l,r,il,lr,rj,mv⟩ := move
  have rm := rj.trans_lt bj.idx
  have ll := mem.1.le.trans ((p i bi.idx).1.1.le.trans (p.ordered seq il (lr.trans rm)))
  have rr := (p.ordered seq rj bj.idx).trans ((p j bj.idx).1.2.le.trans endpt)
  have cost : E (u r)-E (u l) ≤ cellEnergy g N z := by
    have add : E (u l) + (∫ b in u l..u r, g b ^ 2) = E (u r) :=
      intervalIntegral.integral_add_adjacent_intervals (hf.sq _ _) (hf.sq _ _)
    rw [← add,add_sub_cancel_left]
    exact intervalIntegral.integral_mono_interval ll (p.ordered seq lr.le rm) rr
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hf.sq _ _)
  have upper : F (u r) ≤ (fineKnots P N M z).card*(3*width M) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun _ _ => min_le_left _ _
  have lower : 0 ≤ F (u l) := Finset.sum_nonneg fun _ _ =>
    le_min (mul_nonneg (by norm_num) (width_pos M).le) (le_max_left _ _)
  unfold U at mv
  linarith only [cost,mv,mul_le_mul_of_nonneg_left upper (sq_nonneg c),mul_nonneg (sq_nonneg c) lower]

end OracleCount.GridH1
