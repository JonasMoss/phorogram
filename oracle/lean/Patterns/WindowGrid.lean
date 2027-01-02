module
public import Patterns.WindowMove
import Mathlib.Tactic

/-! # One endpoint grid for every interval

See oracle/notes/split-patterns.md, section 7.1. Round both ends
outwards so that the new cell widths dominate the original widths.
We need only the lower tail at deterministic grid intervals.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open scoped NNReal Topology

variable {ι : Type} {S : ι → Pattern} {P w : ℝ → ℝ}
    {η γ ε C L δ : ℝ} {N : ℕ}

theorem profile_control {p : ℝ} (hp : 0 < p) (per : Function.Periodic P p)
    (hc : Continuous P) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x y : ℝ, x ≤ y → y ≤ x+δ → P x ≤ P y + ε := by
  have h := (isCompact_Icc (a := (0:ℝ)) (b := p+1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp h ε he
  obtain ⟨δ,hδ,hs⟩ := exists_between (lt_min hd zero_lt_one)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico hp x 0
  obtain ⟨ha,hb⟩ := hn
  have k := hu (x+n • p) ⟨ha,by linarith⟩
    (y+n • p) ⟨by linarith,by linarith⟩ (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [per.zsmul n x,per.zsmul n y,Real.dist_eq] at k
  linarith [(abs_lt.mp k).2]

def GridGood (S : ι → Pattern) (P : ℝ → ℝ) (η γ ε L : ℝ) (N : ℕ)
    (w : ℝ → ℝ) : Prop :=
  ∀ i ∈ Finset.range (N+1), ∀ j ∈ Finset.range (N+1),
    let a := (i:ℝ)/N
    let b := (j:ℝ)/N
    η*γ ≤ b-a → (P (log (L*(b-a))) - ε)*(b-a) ≤ localOpt S L a b w

theorem round_out {x y : ℝ} (hN : 0 < (N:ℝ)) (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : x < y) (hw : 2/N ≤ ε*(y-x)) :
    ∃ i ∈ Finset.range (N+1), ∃ j ∈ Finset.range (N+1), Move N ε x y (i/N) (j/N) := by
  obtain ⟨i,hi,hl,hr⟩ := cell_index hN (show x ∈ Icc (0:ℝ) 1 from ⟨hx,h.le.trans hy⟩)
  let j := ⌈y*N⌉₊
  have y₀ := hx.trans h.le
  have hj : j ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hN.le hy)
  have hs : y ≤ (j:ℝ)/N := (le_div_iff₀ hN).mpr (Nat.le_ceil _)
  have hb : (j:ℝ)/N ≤ 1 := (div_le_iff₀ hN).mpr (by rw [one_mul]; exact_mod_cast hj)
  have hu : (j:ℝ)/N ≤ y+1/N := by
    rw [div_le_iff₀ hN,add_mul,div_mul_cancel₀ _ hN.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg y₀ hN.le)).le
  refine ⟨i,hi,j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),⟨hx,h.le.trans hy⟩,
    ⟨y₀,hy⟩,⟨by positivity,hl.trans (h.le.trans hy)⟩,⟨y₀.trans hs,hb⟩,h,?_,?_,
    sub_le_sub hs hl,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    linarith
  · linarith [show 2/(N:ℝ) = 1/N + 1/N by ring]

theorem from_grid (c : Accuracy η ε L N w) (hN : 0 < (N:ℝ))
    (hf : ∀ i j, η ≤ (S i).p j) (hg : GridGood S P η γ ε L N w)
    (hγ : 0 < γ) (h₁ : 4*ε ≤ γ) (h₂ : ((1+ε)^3-1)*C + 4*ε ≤ γ)
    (bd : ∀ x, P x ≤ C) (hδ : 0 < δ)
    (control : ∀ x y : ℝ, x ≤ y → y ≤ x+δ → P x ≤ P y + ε)
    (mesh : 2/N ≤ min ε δ * (η*γ)) (large : η*ε ≤ L*(η*γ)) :
    Blocks S (bill L w) (fun x => P (log L+x)-γ) η γ := by
  intro x y hx hy hxy _ t
  have h := (mul_pos c.floor hγ).trans_le hxy
  have hL := c.pos
  have he := c.eps
  dsimp only
  rw [← log_mul hL.ne' h.ne']
  let p := P (log (L*(y-x)))
  rcases le_or_gt p γ with hp|hp
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) h.le).trans
      (Grouping.cost_nonneg hL t x y)
  have hw := mesh.trans (mul_le_mul_of_nonneg_left hxy (le_min he.le hδ.le))
  obtain ⟨i,hi,j,hj,hm⟩ := round_out (ε := min ε δ) hN hx hy (sub_pos.mp h) hw
  let a := (i:ℝ)/N
  let b := (j:ℝ)/N
  have hbig := h.trans_le hm.lo
  have high (z) (hz : min ε δ ≤ z) : b-a ≤ (1+z)*(y-x) :=
    hm.hi.trans (mul_le_mul_of_nonneg_right (by linarith) h.le)
  have hlog : log (L*(b-a)) ≤ log (L*(y-x))+δ := by
    have hh : L*(b-a) ≤ L*(y-x)*(1+δ) := by
      rw [mul_assoc,mul_comm (y-x)]
      exact mul_le_mul_of_nonneg_left (high δ (min_le_right _ _)) hL.le
    refine (log_le_log (mul_pos hL hbig) hh).trans ?_
    rw [log_mul (mul_pos hL h).ne' (by positivity)]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+δ)]
  have pp : p ≤ P (log (L*(b-a))) + ε := control _ _
    (log_le_log (mul_pos hL h) (mul_le_mul_of_nonneg_left hm.lo hL.le)) hlog
  have hm' : Move N ε x y a b := ⟨hm.src,hm.dst,hm.start,hm.finish,hm.order,
    hm.left,hm.right,hm.lo,high ε (min_le_left _ _)⟩
  obtain ⟨u,hu⟩ := move_tree hm' c hf (large.trans (mul_le_mul_of_nonneg_left hxy hL.le)) t
  have hb : (p-2*ε)*(y-x) ≤ (1+ε)^3 * t.fold (bill L w) x y + 2*ε*(y-x) :=
    (mul_le_mul (by linarith : p-2*ε ≤ P (log (L*(b-a)))-ε) hm.lo h.le (by linarith)).trans
      ((hg i hi j hj (hxy.trans hm.lo)).trans ((local_le hL u).trans hu))
  have hC : p-γ ≤ C := (sub_le_self _ hγ.le).trans (bd _)
  have factor : 0 < (1+ε)^3 := by positivity
  have hcost : (1+ε)^3 * (p-γ) ≤ p-4*ε := by
    have h₃ : 1 ≤ (1+ε)^3 := one_le_pow₀ (by linarith)
    linarith only [h₂,mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr h₃)]
  change (p-γ)*(y-x) ≤ _
  apply le_of_mul_le_mul_left _ factor
  linarith only [hb,mul_le_mul_of_nonneg_right hcost h.le]

#print axioms from_grid

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ]

theorem grid_prob {d M : ℝ} (hd : 0 < d) (hL : 0 < L) (hη : 0 < η)
    (hγ : 0 < γ) (hbig : M ≤ L*(η*γ))
    (tail : ∀ l r, 0 ≤ l → l < r → M ≤ L*(r-l) →
      μ.real (low S B P ε L l r) ≤ exp (-d*(L*(r-l)))) (N : ℕ) :
    μ.real {ω | ¬ GridGood S P η γ ε L N (path B ω)} ≤
      ((N:ℝ)+1)^2 * exp (-(d*(η*γ))*L) := by
  let F := fun i j : ℕ =>
    if η*γ ≤ (j:ℝ)/N - (i:ℝ)/N then low S B P ε L (i/N) (j/N) else ∅
  let I := Finset.range (N+1)
  let z := exp (-(d*(η*γ))*L)
  have one (i j) : μ.real (F i j) ≤ z := by
    unfold F
    split
    next h =>
      refine (tail _ _ (by positivity) (sub_pos.mp ((mul_pos hη hγ).trans_le h))
        (hbig.trans (mul_le_mul_of_nonneg_left h hL.le))).trans (exp_le_exp.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left h (mul_pos hd hL).le]
    next => rw [measureReal_empty]; exact (exp_pos _).le
  have row (i) : μ.real (⋃ j ∈ I, F i j) ≤ ((N:ℝ)+1)*z := by
    refine (measureReal_biUnion_finset_le I _).trans ?_
    simpa [I] using Finset.sum_le_sum (s := I) fun j _ => one i j
  have sub : {ω | ¬ GridGood S P η γ ε L N (path B ω)} ⊆ ⋃ i ∈ I, ⋃ j ∈ I, F i j := by
    intro ω hω
    change ¬ GridGood S P η γ ε L N (path B ω) at hω
    simp only [GridGood] at hω
    push Not at hω
    obtain ⟨i,hi,j,hj,hwidth,hfail⟩ := hω
    refine mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,?_⟩⟩
    simpa only [F,hwidth,ite_true,low,mem_ofPred_eq] using hfail
  refine (measureReal_mono sub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le I _).trans ?_)
  have hh := Finset.sum_le_sum (s := I) fun i _ => row i
  simpa [I,z,sq,mul_assoc] using hh

end OracleCount.Patterns.Window
