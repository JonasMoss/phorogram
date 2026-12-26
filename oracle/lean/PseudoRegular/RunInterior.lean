module

public import PseudoRegular.RunPool
import Mathlib.Tactic

/-! A single projected run can absorb a short gap on its left. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk GeneralPilot

theorem run_interior {f g : ℝ → ℝ} {n N J k K i j M Q : ℕ} (X : Fin n → ℝ) (θ : ℝ)
    {a b u t h ρ D ε ω W : ℝ} (hf : Dens f g) (he : 0 < ε) (he' : ε ≤ 1/3)
    (hd : 0 < D) (hrho : 0 ≤ ρ) (hh : h + ρ ≤ ε*D)
    (hij : i < j) (ha : a ≤ node N k J i) (hb : t ≤ b) (hut : u < t)
    (hl : u - node N k J i ∈ Icc (0:ℝ) h) (hr : t - node N k J j ∈ Icc (0:ℝ) h)
    (hq : 0 < Q) (hm : Q ≤ M) (hK : Q ≤ K)
    (hw : D + ρ ≤ rateWidth (u,t) Q)
    (hsmall : Q ≠ M → rateWidth (u,t) M ≤ ρ)
    (hwide : Q ≠ M → rateWidth (u,t) Q + rateWidth (u,t) M ≤ W)
    (ho : ∀ x y, a ≤ x → y ≤ b → y-x ∈ Icc (0:ℝ) (h+ρ) → massErr f X x y ^ 2 ≤ ω) :
    let V := opt (fun x y => runEdge (blockCost f X N (k*K.factorial) J) x y + θ)
    V (j*K.factorial) ≤ V (i*K.factorial) +
      n*(1+3*ε)*chainLoss f X (fun l => u + l*rateWidth (u,t) M) M +
      n*(1+3*ε)*W^2*en g u t +
      n*(2*(h+ρ)*en g a b + 8*ω/(ε*D^2))*(t-u) + θ := by
  intro V
  let p (x : ℝ) := if x = u then i else j
  let e := (u,t)
  have pi : p e.1 = i := ite_eq_left rfl
  have pj : p e.2 = j := ite_eq_right hut.ne'
  have hp : p e.1 < p e.2 := by rwa [pi,pj]
  let x := poolKnot e M Q
  let y l := node N (k*K.factorial) J (runNode K p e Q l)
  have hdev (l : ℕ) : x l - (u + l*rateWidth e Q) ∈ Icc (0:ℝ) ρ := by
    unfold x
    by_cases hz : Q = M
    · rw [hz,poolKnot_self e (hq.trans_le hm)]
      simp only [e,sub_self]; exact ⟨le_rfl,hrho⟩
    have h1 := poolKnot_error (e := e) hut (hq.trans_le hm) hq l
    exact ⟨h1.1,h1.2.le.trans (hsmall hz)⟩
  have hwidth (l : ℕ) : D ≤ x (l+1) - x l := by
    have hv := (hdev (l+1)).1
    push_cast at hv
    change D + ρ ≤ rateWidth e Q at hw
    linarith only [hv,(hdev l).2,hw]
  have hmove (l : ℕ) (hi : l ≤ Q) : x l - y l ∈ Icc (0:ℝ) (h+ρ) := by
    have h1 : e.1 - node N k J (p e.1) ∈ Icc (0:ℝ) h := by rw [pi]; exact hl
    have h2 : e.2 - node N k J (p e.2) ∈ Icc (0:ℝ) h := by rw [pj]; exact hr
    have h4 := runNode_error hp.le hq hK h1 h2 hi
    change u + l*rateWidth e Q - y l ∈ Icc (0:ℝ) h at h4
    have h5 := hdev l
    constructor <;> linarith only [h4.1,h4.2,h5.1,h5.2]
  have hy0 : y 0 = node N k J i := by
    simp only [y,runNode,zero_mul,add_zero,pi,node,Nat.cast_mul,← mul_assoc]
    rw [mul_div_mul_right _ _ (show (K.factorial:ℝ) ≠ 0 by positivity)]
  have hy (l : ℕ) : a ≤ y l := by
    apply (ha.trans_eq hy0.symm).trans
    exact node_mono _ _ _ ((runNode_mono hp hq hK).monotone (Nat.zero_le l))
  have hx0 : x 0 = u := (poolKnot_ends e (hq.trans_le hm) hq).1
  have hxQ : x Q = t := (poolKnot_ends e (hq.trans_le hm) hq).2
  have hx : StrictMono x := strictMono_nat_of_lt_succ fun l => sub_pos.mp (hd.trans_le (hwidth l))
  have hx' (l) (hl' : l ≤ Q) : x l ≤ b := (hx.monotone hl').trans (hxQ.trans_le hb)
  have hn (l) (hl' : l ≤ Q) := ho _ _ (hy l) (hx' l hl') (hmove l hl')
  let C := 2*(h+ρ)*en g a b + 8*ω/(ε*D^2)
  have hs : chainLoss f X y Q ≤ (1+3*ε)*chainLoss f X x Q + C*(t-u) := by
    have hsum : ∑ j ∈ Finset.range Q, (x (j+1) - x j) = t-u := by
      rw [Finset.sum_range_sub,hx0,hxQ]
    unfold chainLoss
    rw [← hsum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl' => ?_
    have hlt := Finset.mem_range.mp hl'
    exact move_bin_charge hf he he' hd hh (hy l) (hx' _ hlt) (hwidth l)
      (hmove l hlt.le) (hmove _ hlt) (hn l hlt.le) (hn _ hlt)
  have hcost : chainLoss f X x Q ≤
      chainLoss f X (fun l => u + l*rateWidth e M) M + W^2 * en g u t := by
    have hg := en_nonneg (g := g) hut.le
    by_cases hz : Q = M
    · unfold x
      rw [hz,poolKnot_self e (hq.trans_le hm)]
      exact le_add_of_nonneg_right (by positivity)
    have h5 : 0 ≤ rateWidth e Q + rateWidth e M := by
      have := sub_nonneg.mpr hut.le
      unfold rateWidth e
      dsimp
      positivity
    exact (pool_loss (e := e) hf X hut hq hm).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h5 (hwide hz) _) hg))
  let w := runStride K p e Q
  let c := blockCost f X N (k*K.factorial) J
  have hw' : 0 < w := by
    have h1 := runNode_mono hp hq hK Nat.zero_lt_one
    simpa [runNode] using h1
  have hend : i*K.factorial+Q*w = j*K.factorial := by
    have h1 := runNode_last hp.le hq hK
    rw [runNode,pi,pj] at h1
    exact h1
  have hstretch : stretch c (i*K.factorial) w Q = n * chainLoss f X y Q := by
    unfold stretch chainLoss
    rw [Finset.mul_sum]
    simp only [y,runNode,pi,c,w,blockCost]
  have hh' := runEdge_le c hw' hq hend
  rw [hstretch] at hh'
  have hdp : V (j*K.factorial) ≤ V (i*K.factorial) + (runEdge c (i*K.factorial)
      (j*K.factorial) + θ) := opt_le _ (Nat.mul_lt_mul_of_pos_right hij (Nat.factorial_pos K))
  unfold C at hs
  unfold e at hcost
  linarith only [hdp,hh',mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hcost (show 0 ≤ n*(1+3*ε) by positivity)]

variable {u t ρ W H : ℝ} {M : ℕ}

/-- Group a long run of fine bins into nearly W-wide bins. -/
theorem select_pool (hm : 0 < M) (hw : 0 < W) (hρ : ρ ≤ W) (hlen : W ≤ t-u)
    (hu : t-u ≤ H) (hs : rateWidth (u,t) M ≤ ρ) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ M ∧ (Q:ℝ) ≤ H/W ∧ W ≤ rateWidth (u,t) Q ∧
      rateWidth (u,t) Q ≤ 2*W := by
  let Q := ⌊(t-u)/W⌋₊
  have hq : 1 ≤ Q := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hw).mpr hlen)
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < Q := zero_lt_one.trans_le hq'
  have h1 : (Q:ℝ) ≤ (t-u)/W := Nat.floor_le (div_nonneg (hw.le.trans hlen) hw.le)
  have h2 : (Q:ℝ)*W ≤ t-u := (le_div_iff₀ hw).mp h1
  have h3 := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((t-u)/W))
  change (t-u)/M ≤ ρ at hs
  refine ⟨Q,hq,?_,h1.trans (div_le_div_of_nonneg_right hu hw.le),?_,?_⟩
  · have h4 := (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mp (hs.trans hρ)
    exact Nat.cast_le (α := ℝ) |>.mp (le_of_mul_le_mul_right (by linarith) hw)
  · exact (le_div_iff₀ hq0).mpr ((mul_comm _ _).trans_le h2)
  · apply (div_le_iff₀ hq0).mpr
    change t-u < ((Q:ℝ)+1)*W at h3
    nlinarith

theorem retain_count (hm : 0 < M) (hρ : 0 < ρ) (hu : t-u ≤ H)
    (hs : ρ ≤ rateWidth (u,t) M) : (M:ℝ) ≤ H/ρ := by
  change ρ ≤ (t-u)/M at hs
  rw [le_div_iff₀ hρ,mul_comm]
  exact ((le_div_iff₀ (by positivity : 0 < (M:ℝ))).mp hs).trans hu

end OracleCount.PseudoRegular
