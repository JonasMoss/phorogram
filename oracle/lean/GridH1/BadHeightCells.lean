module
public import GridH1.RunHeights
public import GridH1.StopCell
public import GridH1.FitError
public import GridH1.Push

/-! Bad probability cells of a grid fit. We charge local changes in
the height error to target variation and persistent error to squared loss. -/
open Set Real MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {f g : ℝ → ℝ} {n G N : ℕ} {X : Fin n → ℝ} {P : Bins}
  {lam M T B₀ : ℝ}

/-- Accumulated target variation at the site and twice that at its
bin's mean-value point dominate every change in the height residual.
The terminal budget covers the last bin without evaluating the histogram
at 1, which is outside all the half-open bins. -/
theorem height_error_variation (fit : GridFit f X G P) (hf : Dens f g) (hg : 0 < G) :
    ∃ V : ℝ → ℝ, MonotoneOn V (Icc 0 1) ∧
      V 1 - V 0 ≤ 3*(∫ t in (0:ℝ)..1, |g t|) ∧
      ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, x ≤ y →
        |(histogram X P y - f y) - (histogram X P x - f x)| ≤ V y - V x := by
  obtain ⟨m,s,seq⟩ := fit.1.gridSeq hg
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  have ex (x) (hx : x ∈ Ico (0:ℝ) 1) :
      ∃ i < m, x ∈ Ico ((s i:ℝ)/G) ((s (i+1):ℝ)/G) := by
    obtain ⟨e,he,hxe⟩ := fit.1.covers x hx
    obtain ⟨i,hi,rfl⟩ := seq.all e he
    exact ⟨i,hi,hxe⟩
  choose! b hb using ex
  have ord (x) (hx : x ∈ Ico (0:ℝ) 1) (y) (hy : y ∈ Ico (0:ℝ) 1) (h : x ≤ y) :
      b x ≤ b y := by
    by_contra! hlt
    have hle := seq.le_of_le (show b y+1 ≤ b x from hlt) (hb x hx).1.le
    exact (hb y hy).2.2.not_ge
      ((div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg G)).trans
        ((hb x hx).2.1.trans h))
  have pos (x) (hx : x ∈ Ico (0:ℝ) 1) : u (b x) ∈ Icc (0:ℝ) 1 := by
    have h := fit.1.proper _ (seq.mem _ (hb x hx).1)
    have t := (p _ (hb x hx).1).1
    exact ⟨h.1.trans t.1.le,t.2.le.trans h.2.2⟩
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, |g t|
  have diff (x y : ℝ) : F y - F x = ∫ t in x..y, |g t| := by
    unfold F
    rw [sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
      (hf.int 0 x).abs (hf.int x y).abs]
  have mono : Monotone F := by
    intro x y h
    rw [← sub_nonneg,diff]
    exact intervalIntegral.integral_nonneg h (fun _ _ => abs_nonneg _)
  let V (x : ℝ) := if x < 1 then F x + 2*F (u (b x)) else 3*F 1
  have top (x) (hx : x ∈ Icc (0:ℝ) 1) : V x ≤ 3*F 1 := by
    unfold V
    split
    · next h => linarith only [mono hx.2,mono (pos x ⟨hx.1,h⟩).2]
    exact le_rfl
  refine ⟨V,?_,?_,?_⟩
  · intro x hx y hy h
    by_cases h1 : y < 1
    · have ax : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,h.trans_lt h1⟩
      have ay : y ∈ Ico (0:ℝ) 1 := ⟨hy.1,h1⟩
      simp only [V,ite_eq_left ax.2,ite_eq_left h1]
      exact add_le_add (mono h) (mul_le_mul_of_nonneg_left
        (mono (p.ordered seq (ord x ax y ay h) (hb y ay).1)) (by norm_num))
    simpa only [V,ite_eq_right h1] using top x hx
  · have h := mono (pos 0 ⟨le_rfl,zero_lt_one⟩).1
    have z : F 0 = 0 := by simp [F]
    change V 1 - V 0 ≤ 3*F 1
    simp only [V,ite_eq_right (lt_irrefl (1:ℝ)),ite_eq_left zero_lt_one]
    linarith
  · intro x hx y hy h
    have a := p.span seq fit hf (ord x hx y hy h) (hb y hy).1
    rw [← diff] at a
    have d : |f y - f x| ≤ F y - F x := by
      rw [diff,hf.ftc]
      exact intervalIntegral.abs_integral_le_integral_abs h
    have eq (z) (hz : z ∈ Ico (0:ℝ) 1) :
        histogram X P z = seqHeight X G s (b z) :=
      fit.1.histogram_eq X (seq.mem _ (hb z hz).1) (hb z hz).2
    simp only [eq x hx,eq y hy,V,ite_eq_left hx.2,ite_eq_left hy.2]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp d).1,(abs_le.mp d).2]

private theorem bad_height_charge {E V : ℝ → ℝ} {l r x δ : ℝ}
    (hv : MonotoneOn V (Icc 0 1))
    (inc : ∀ z ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, z ≤ y → |E y-E z| ≤ V y-V z)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hm : 0 ≤ M) (ht : 0 ≤ T)
    (size : 1 ≤ M*T*(r-l)) (hi : IntervalIntegrable (fun y => E y ^ 2) volume l r)
    (hd : 0 ≤ δ) (hx : x ∈ Icc l r) (hx1 : x < 1) (bad : 2*δ ≤ |E x|) :
    δ^2 ≤ δ*(V r-V l) + M*T*(∫ y in l..r, E y ^ 2) := by
  have lr := hx.1.trans hx.2
  have hvl : l ∈ Icc (0:ℝ) 1 := ⟨hl,lr.trans hr⟩
  have hvr : r ∈ Icc (0:ℝ) 1 := ⟨hl.trans lr,hr⟩
  have hne := sub_nonneg.mpr (hv hvl hvr lr)
  have hvx : x ∈ Ico (0:ℝ) 1 := ⟨hl.trans hx.1,hx1⟩
  have hvx' : x ∈ Icc (0:ℝ) 1 := ⟨hvx.1,hx1.le⟩
  rcases le_or_gt δ (V r-V l) with h|h
  · have hpos : 0 ≤ ∫ y in l..r, E y ^ 2 :=
      intervalIntegral.integral_nonneg lr (fun _ _ => sq_nonneg _)
    rw [sq]
    exact (mul_le_mul_of_nonneg_left h hd).trans (le_add_of_nonneg_right (by positivity))
  have high (y) (hy : y ∈ Ioo l r) : δ^2 ≤ E y ^ 2 := by
    have hyy : y ∈ Ico (0:ℝ) 1 := ⟨hl.trans hy.1.le,hy.2.trans_le hr⟩
    have hyy' : y ∈ Icc (0:ℝ) 1 := ⟨hyy.1,hyy.2.le⟩
    have osc : |E x-E y| ≤ V r-V l := by
      rcases le_total y x with h1|h1
      · exact (inc y hyy x hvx h1).trans
          (sub_le_sub (hv hvx' hvr hx.2) (hv hvl hyy' hy.1.le))
      rw [abs_sub_comm]
      exact (inc x hvx y hyy h1).trans
        (sub_le_sub (hv hyy' hvr hy.2.le) (hv hvl hvx' hx.1))
    rw [sq_le_sq,abs_of_nonneg hd]
    linarith only [osc,abs_sub_abs_le_abs_sub (E x) (E y),h,bad]
  have low := intervalIntegral.integral_mono_on_of_le_Ioo lr
    (intervalIntegrable_const (c := δ^2)) hi high
  rw [intervalIntegral.integral_const,smul_eq_mul] at low
  calc
    _ ≤ M*T*(r-l)*δ^2 := le_mul_of_one_le_left (sq_nonneg _) size
    _ = M*T*((r-l)*δ^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ M*T)).trans
      (le_add_of_nonneg_left (by positivity))

private theorem probability_cut (hf : PosDens f g lam)
    (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (depth : (2:ℝ)^N ≤ T) :
    ∃ q : ℕ → ℝ, q 0 = 0 ∧ q (2^N) = 1 ∧
      (∀ k < 2^N, 0 ≤ q k ∧ q k ≤ q (k+1) ∧ q (k+1) ≤ 1 ∧
        1 ≤ M*T*(q (k+1)-q k)) ∧
      ∀ x ∈ Ico (0:ℝ) 1, let k := cellOf N (prim f x)
                         k < 2^N ∧ x ∈ Icc (q k) (q (k+1)) := by
  let q (k : ℕ) := hf.quant (left N k)
  have eq (k) : prim f (q k) = left N k := hf.prim_quant _
  have z : q 0 = 0 := hf.strict.injective (by rw [eq,prim_zero]; simp [left])
  have o : q (2^N) = 1 := hf.strict.injective (by rw [eq,hf.prim_one]; exact width_mul N)
  have mono : Monotone q := hf.quant.monotone.comp (left_mono N).monotone
  refine ⟨q,z,o,?_,?_⟩
  · intro k hk
    have hl := z.symm.trans_le (mono (Nat.zero_le k))
    have hr := (mono hk).trans_eq o
    have lr := mono (Nat.le_succ k)
    refine ⟨hl,lr,hr,?_⟩
    have mass : width N ≤ (q (k+1)-q k)*M := by
      rw [← right_sub_left N k,right,← eq,← eq,prim_sub hf.cont]
      have t := intervalIntegral.integral_mono_on (μ := volume) lr
        (hf.cont.intervalIntegrable _ _) (intervalIntegrable_const (c := M))
        (fun y hy => cap y ⟨hl.trans hy.1,hy.2.trans hr⟩)
      rwa [intervalIntegral.integral_const,smul_eq_mul] at t
    have t := width_mul N
    push_cast at t
    linarith only [t,mul_le_mul depth mass (width_pos N).le
      ((by positivity : (0:ℝ) ≤ 2^N).trans depth)]
  · intro x hx k
    rcases hx.1.eq_or_lt with h|h
    · subst x
      simp only [k,prim_zero,cellOf,zero_mul,Nat.ceil_zero,Nat.zero_sub]
      exact ⟨by positivity, z.le,z.symm.trans_le (mono (by omega))⟩
    have hp := prim_zero.symm.trans_lt (hf.strict h)
    have t := cellOf_mem (N := N) hp
    exact ⟨cellOf_lt hp ((hf.mono hx.2.le).trans_eq hf.prim_one),
      hf.strict.le_iff_le.mp ((eq k).trans_le t.1.le),
      hf.strict.le_iff_le.mp (t.2.trans_eq (eq (k+1)).symm)⟩

/-- Every cell in W contains a point of large absolute height error.
W can be chosen after the fit. The rightmost cell is tested below 1. -/
theorem bad_height_cells (fit : GridFit f X G P) (hf : PosDens f g lam)
    (hg : 0 < G) (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hb : 0 < B₀)
    (depth : (2:ℝ)^N ≤ T) (W : Finset ℕ)
    (bad : ∀ k ∈ W, ∃ x ∈ Ico (0:ℝ) 1, cellOf N (prim f x) = k ∧
      B₀/T ≤ |histogram X P x - f x|) :
    (W.card:ℝ) ≤ 6*(∫ t in (0:ℝ)..1, |g t|)*T/B₀ + 4*M*T^3*lossOf f X P/B₀^2 := by
  have hm := (hf.nonneg 0).trans (cap 0 ⟨le_rfl,zero_le_one⟩)
  have ht := lt_of_lt_of_le (by positivity) depth
  obtain ⟨V,hv,total,inc⟩ := height_error_variation fit hf.toDens hg
  obtain ⟨q,z,o,cuts,loc⟩ := probability_cut hf cap depth
  let E (x : ℝ) := histogram X P x - f x
  let δ := B₀/T/2
  have hd : 0 < δ := by unfold δ; positivity
  let cost (k : ℕ) := δ*(V (q (k+1))-V (q k)) +
    M*T*(∫ y in q k..q (k+1), E y ^ 2)
  have eligible (k) (hk : k ∈ W) : k < 2^N ∧ δ^2 ≤ cost k := by
    obtain ⟨x,hx,rfl,b⟩ := bad k hk
    obtain ⟨hk',inside⟩ := loc x hx
    obtain ⟨hl,lr,hr,size⟩ := cuts _ hk'
    exact ⟨hk',bad_height_charge (E := E) hv inc hl hr hm ht.le size
      (error_part fit.1 hf.cont X hl lr hr).2 hd.le inside hx.2
      (by unfold E δ; linarith only [b])⟩
  have nonneg (k) (hk : k ∈ Finset.range (2^N)) : 0 ≤ cost k := by
    obtain ⟨hl,lr,hr,_⟩ := cuts _ (Finset.mem_range.mp hk)
    have v := sub_nonneg.mpr (hv ⟨hl,lr.trans hr⟩ ⟨hl.trans lr,hr⟩ lr)
    have a : 0 ≤ ∫ y in q k..q (k+1), E y ^ 2 :=
      intervalIntegral.integral_nonneg lr (fun _ _ => sq_nonneg _)
    unfold cost
    positivity
  have adj : (∑ k ∈ Finset.range (2^N), ∫ y in q k..q (k+1), E y ^ 2) =
      lossOf f X P := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := q)
      (f := fun y => E y ^ 2) (μ := volume) (n := 2^N) ?_,z,o]
    · exact fit.1.histLoss_cont X hf.cont
    intro k hk
    obtain ⟨hl,lr,hr,_⟩ := cuts k hk
    exact (error_part fit.1 hf.cont X hl lr hr).2
  have h : (W.card:ℝ)*δ^2 ≤ δ*(3*(∫ t in (0:ℝ)..1, |g t|)) + M*T*lossOf f X P := by
    calc
      _ = ∑ _ ∈ W, δ^2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ k ∈ W, cost k := Finset.sum_le_sum fun k hk => (eligible k hk).2
      _ ≤ ∑ k ∈ Finset.range (2^N), cost k := Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.mpr (eligible k hk).1) (fun k hk _ => nonneg k hk)
      _ = δ*(V 1-V 0) + M*T*lossOf f X P := by
        unfold cost
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
          Finset.sum_range_sub (fun k => V (q k)),z,o,adj]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left total hd.le) le_rfl
  refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) (sq_pos_of_pos hd)
  unfold δ
  field_simp
  ring

/-- In particular this bounds the exceptional cells of a finite
collection of grid sites, in the same coordinates as small_denom_cells. -/
theorem bad_height_site_cells (fit : GridFit f X G P) (hf : PosDens f g lam)
    (hg : 0 < G) (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hb : 0 < B₀)
    (depth : (2:ℝ)^N ≤ T) (S : Finset ℕ)
    (bad : ∀ i ∈ S, (i:ℝ)/G ∈ Ico (0:ℝ) 1 ∧
      B₀/T ≤ |histogram X P ((i:ℝ)/G) - f ((i:ℝ)/G)|) :
    ((S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))).card:ℝ) ≤
      6*(∫ t in (0:ℝ)..1, |g t|)*T/B₀ + 4*M*T^3*lossOf f X P/B₀^2 := by
  refine bad_height_cells fit hf hg cap hb depth _ ?_
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  exact ⟨_,(bad i hi).1,rfl,(bad i hi).2⟩

end OracleCount.GridH1
