module

public import GridH1.LocalSwingMark
public import GridH1.SwingLoss
public import GridH1.FittedTube

/-! # One probe offset for an entire low-energy parent

A single interior site rules out successful probes at one offset in the
parent. The selected run and its witness are used only to exclude the swing.
The resulting scan covers small-drift sites from all runs in the parent. -/

open Set Real MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {n G Q k : ℕ} {f g v : ℝ → ℝ} {X : Fin n → ℝ} {P : Bins}
  {lam l r E H w A B : ℝ} {O : Set ℝ} {R S : Finset ℕ}

private theorem local_count (Y : Batch) {t : ℝ} (h : l < t) :
    (countIn (Ioo l t) Y:ℝ) = before Y t - countIn (Iic l) Y := by
  unfold countIn before
  rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_Ioo,mem_Iic]
  split_ifs <;> norm_num <;> grind

private theorem local_inc (Y : Batch) {s t : ℝ} (hl : l < s) (h : s ≤ t) :
    (countIn (Ioo l t) Y:ℝ) - countIn (Ioo l s) Y = countIn (Ico s t) Y := by
  rw [local_count Y (hl.trans_le h),local_count Y hl,sub_sub_sub_cancel_right]
  unfold countIn before
  rw [Nat.cast_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_Ico]
  split_ifs <;> norm_num <;> grind

/-- Round the fitted curve at the left endpoint. The oscillation on the
parent and the rounding error are each at most half a probe radius. -/
theorem parent_offset (Y : Batch) (hh : 0 < H) (hlr : l ≤ r)
    (en : HasEnergyOn v l r E) (low : n*(E*(r-l)) ≤ (H/2)^2) :
    ∃ j : ℤ, ∀ t ∈ Ioc l r,
      |((countIn (Ioo l t) Y:ℝ) - n*(t-l) - j*H) -
        (before Y t - n*t - √(n:ℝ)*v t)| ≤ H := by
  let z := √(n:ℝ)*v l - (countIn (Iic l) Y:ℝ) + n*l
  let j := round (z/H)
  have hj : |z-j*H| ≤ H/2 := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (z/H)) hh.le
    rw [← abs_of_pos hh, ← abs_mul,abs_of_pos hh,sub_mul,div_mul_cancel₀ _ hh.ne'] at h
    change |z-j*H| ≤ 1/2*H at h
    linarith
  refine ⟨j,fun t ht => ?_⟩
  have osc : |√(n:ℝ)*(v t-v l)| ≤ H/2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    have h := en.oscillation_sq (show l ∈ Icc l r from ⟨le_rfl,hlr⟩) (Ioc_subset_Icc_self ht)
    rw [sq_abs,abs_of_pos (sub_pos.mpr ht.1)] at h
    exact (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 l) en.nonneg))
      (Nat.cast_nonneg n)).trans low
  rw [local_count Y ht.1,abs_le]
  unfold z at hj
  constructor <;> linarith only [(abs_le.mp hj).1,(abs_le.mp hj).2,
    (abs_le.mp osc).1,(abs_le.mp osc).2]

private theorem parent_dist (hf : PosDens f g lam) (short : r-l ≤ lam*w)
    {x y : ℝ} (hx : prim f x ∈ Ioc l r) (hy : prim f y ∈ Ioc l r) :
    y ≤ x+w := by
  have hp := hf.pos
  rcases le_total x y with h|h
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hf.mass_ge h,hx.1,hy.2,short]
  have : 0 < w := pos_of_mul_pos_right (by linarith [hx.1,hx.2] : 0 < lam*w) hp.le
  linarith

/-- An interior witness excludes every successful probe at the common offset,
even for sites selected by another run. S is the set of eligible indices. -/
theorem RunSelection.local_offset (sel : RunSelection g A B O X P G w H (2*w) R)
    (hf : PosDens f g lam) (fit : GridFit f X G P) (hx : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (hq : 0 < Q) (hh : 0 < H) (hw : 0 < w)
    (hk : k ∈ R) (anchor : gridTime f G k ∈ Ioc l r)
    (short : r-l ≤ lam*w) (en : HasEnergyOn v l r E) (low : n*(E*(r-l)) ≤ (H/2)^2)
    (curve : ∀ x ∈ Icc (0:ℝ) 1,
      before (times f X) (prim f x) - n*prim f x - √(n:ℝ)*v (prim f x) = drift X P x)
    (eligible : ∀ i ∈ S, i+2*Q ≤ G ∧ gridTime f G i ∈ Ioc l r ∧ gridTime f G (i+2*Q) ≤ r) :
    ∃ j : ℤ,
      (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H →
        times f X ∈ localProbe (gridTime f G) n l H j i) ∧
      (∀ i ∈ S, times f X ∈ localProbe (gridTime f G) n l H j i →
        times f X ∉ clockSwing (gridTime f G) n Q H i) ∧
      ∃ U ⊆ S, U.card = scanCount (gridTime f G) n Q l H S j (times f X) ∧
        ∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H → ∃ u ∈ U, u ≤ i ∧ i < u+2*Q := by
  rcases sel with rfl|⟨L,hL,U,hU,a,C,δ,ha,calm,al,br,_,kl,kr,height,mesh,depth,_,flat,_,osc,sites⟩
  · simp at hk
  obtain ⟨far,_,good⟩ := sites k hk
  obtain ⟨j,approx⟩ := parent_offset (times f X) hh (anchor.1.le.trans anchor.2) en low
  let τ := gridTime f G
  let Y := times f X
  let F (i : ℕ) := (countIn (Ioo l (τ i)) Y:ℝ) - n*(τ i-l) - j*H
  have mono : Monotone τ := gridTime_mono hf.toDens G
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have err (i : ℕ) (hi : i ≤ G) (h : τ i ∈ Ioc l r) : |F i - drift X P ((i:ℝ)/G)| ≤ H := by
    rw [← curve _ ⟨by positivity,(div_le_one hg').mpr (by exact_mod_cast hi)⟩]
    exact approx _ h
  have probe (i) (hi : i ∈ S) (h : |drift X P ((i:ℝ)/G)| ≤ H) :
      Y ∈ localProbe τ n l H j i := by
    obtain ⟨hG,mem,_⟩ := eligible i hi
    change |F i| ≤ 2*H
    have e := err i (by omega) mem
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp e).1,(abs_le.mp e).2]
  have inc (i : ℕ) (hi : l < τ i) :
      F (i+Q) - F i = (countIn (Ico (τ i) (τ (i+Q))) Y:ℝ) - n*(τ (i+Q)-τ i) := by
    unfold F
    rw [← local_inc Y hi (mono (Nat.le_add_right i Q))]
    ring
  have fail (i) (hi : i ∈ S) (probe : Y ∈ localProbe τ n l H j i) :
      Y ∉ clockSwing τ n Q H i := by
    intro swing
    obtain ⟨endpt,mem,stop⟩ := eligible i hi
    have mid : τ (i+Q) ∈ Ioc l r :=
      ⟨mem.1.trans_le (mono (by omega)),(mono (show i+Q ≤ i+2*Q by omega)).trans stop⟩
    have last : τ (i+Q+Q) ∈ Ioc l r :=
      ⟨mid.1.trans_le (mono (by omega)),(mono (show i+Q+Q ≤ i+2*Q by omega)).trans stop⟩
    have h1 := abs_le.mp (err _ (by omega) mid)
    have h2 := abs_le.mp (err _ (by omega) last)
    have h0 := abs_le.mp (show |F i| ≤ 2*H from probe)
    obtain ⟨⟨p₁,p₂⟩,⟨_,p₃⟩⟩ := swing
    have sw : RunSwing X P G a w ((k:ℝ)/G) := by
      refine ⟨i+Q,i+Q+Q,by omega,by omega,?_,?_,?_,?_⟩
      · exact sub_le_iff_le_add.mpr (parent_dist hf short mid anchor)
      · exact parent_dist hf short anchor last
      · linarith only [h0.1,p₁,inc i mem.1,h1.2,depth,hh]
      · linarith only [h0.2,p₂,p₃,inc i mem.1,inc (i+Q) mid.1,h2.1,depth,hh]
    exact far.not_gt (sw.edge fit hf.toDens hx hn hg ha hw calm good (by positivity)
      ((div_le_one hg').mpr (by exact_mod_cast hU)) al br kl kr ⟨U,hU,rfl⟩
      (fun y hy z hz => (osc y hy z hz).trans flat) height mesh)
  obtain ⟨U,hU,hcard,cover⟩ := scanCount_cover hq fail
  exact ⟨j,probe,fail,U,hU,hcard,fun i hi h => cover i hi (probe i hi h)⟩

end OracleCount.GridH1
