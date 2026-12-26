module

public import PseudoRegular.RunBlock
import Mathlib.Tactic

/-! Pooling on an entire regular run, including when the original count
is prime. Rounding the group index toward the right leaves each knot
on or to the right of the interpolated grid knot. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk GeneralPilot

def poolIndex (m q i : ℕ) := ⌈(i:ℝ)*m/q⌉₊

def poolKnot (e : ℝ × ℝ) (m q i : ℕ) := e.1 + poolIndex m q i * rateWidth e m

variable {m q n : ℕ} {e : ℝ × ℝ}

@[simp] theorem poolIndex_zero (m q : ℕ) : poolIndex m q 0 = 0 := by simp [poolIndex]

theorem poolIndex_last (m : ℕ) (hq : 0 < q) : poolIndex m q q = m := by
  unfold poolIndex
  rw [mul_div_cancel_left₀ _ (show (q:ℝ) ≠ 0 by positivity),Nat.ceil_natCast]

theorem poolKnot_ends (e : ℝ × ℝ) (hm : 0 < m) (hq : 0 < q) :
    poolKnot e m q 0 = e.1 ∧ poolKnot e m q q = e.2 := by
  simp [poolKnot,poolIndex_last m hq,rateWidth,mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)]

theorem poolIndex_strict (hq : 0 < q) (hm : q ≤ m) : StrictMono (poolIndex m q) := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply Nat.cast_lt (α := ℝ) |>.mp
  have h := Nat.ceil_lt_add_one (show 0 ≤ (i:ℝ)*m/q by positivity)
  refine h.trans_le (le_trans ?_ (Nat.le_ceil (((i+1:ℕ):ℝ)*m/q)))
  push_cast
  field_simp
  linarith [show (q:ℝ) ≤ m by exact_mod_cast hm]

theorem poolKnot_error (he : e.1 < e.2) (hm : 0 < m) (hq : 0 < q) (i : ℕ) :
    poolKnot e m q i - (e.1 + i*rateWidth e q) ∈ Ico (0:ℝ) (rateWidth e m) := by
  have hd : 0 < rateWidth e m := div_pos (sub_pos.mpr he) (by positivity)
  have h1 : (i:ℝ)*rateWidth e q = (i*m/q)*rateWidth e m := by
    unfold rateWidth
    field_simp
  unfold poolKnot poolIndex
  rw [h1]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil ((i:ℝ)*m/q)) hd.le]
  · linarith [mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ (i:ℝ)*m/q by positivity)) hd]

theorem poolKnot_width (he : e.1 < e.2) (hm : 0 < m) (hq : 0 < q) (i : ℕ) :
    poolKnot e m q (i+1) - poolKnot e m q i ∈
      Ioo (rateWidth e q - rateWidth e m) (rateWidth e q + rateWidth e m) := by
  have h1 := poolKnot_error he hm hq i
  have h2 := poolKnot_error he hm hq (i+1)
  push_cast at h2
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

def chainLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range m, binLossOf f X (z i) (z (i+1))

variable {f g : ℝ → ℝ}

private theorem pool_step (hf : Dens f g) (X : Fin n → ℝ) {a d : ℝ} (hd : 0 < d)
    (i j : ℕ) (hij : i < j) :
    let z (k : ℕ) := a + k*d
    massErr f X (z i) (z j)^2 / (z j-z i) ≤
      chainLoss f X z j - chainLoss f X z i := by
  intro z
  have hz : StrictMono z := by
    intro u v huv
    unfold z
    gcongr
  let r (k : ℕ) := massErr f X (z (i+k)) (z (i+k+1))
  have hs (l : ℕ) : ∑ k ∈ Finset.range l, r k = massErr f X (z i) (z (i+l)) := by
    induction l with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,Nat.add_zero]
      have h := massErr_join (f := f) (X := X) (le_refl (z i)) (le_refl (z i))
      linarith
    | succ l ih =>
      rw [Finset.sum_range_succ,ih,← Nat.add_assoc]
      exact massErr_join (hz.monotone (Nat.le_add_right i l)) (hz.monotone (Nat.le_succ _))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hl : 0 < l := by omega
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.range l) (f := r)
  rw [hs,Finset.card_range] at hc
  have wd (u v : ℕ) : z (u+v) - z u = v*d := by unfold z; push_cast; ring
  unfold chainLoss
  rw [wd,Finset.sum_range_add,add_sub_cancel_left]
  refine le_trans (b := ∑ k ∈ Finset.range l, r k ^ 2 / d) ?_ ?_
  · rw [← Finset.sum_div,div_le_div_iff₀ (by positivity) hd]
    exact (mul_le_mul_of_nonneg_right hc hd.le).trans_eq (by ring)
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [binLossOf_bias hf.cont X (hz (Nat.lt_succ_self _)),Nat.succ_eq_add_one,wd,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (bias_nonneg (hz.monotone (Nat.le_succ _)))

theorem pool_loss (hf : Dens f g) (X : Fin n → ℝ) (he : e.1 < e.2)
    (hq : 0 < q) (hm : q ≤ m) :
    chainLoss f X (poolKnot e m q) q ≤
      chainLoss f X (fun i => e.1 + i*rateWidth e m) m +
      (rateWidth e q + rateWidth e m)^2 * en g e.1 e.2 := by
  let z (i : ℕ) := e.1 + i*rateWidth e m
  let y := poolKnot e m q
  let W := rateWidth e q + rateWidth e m
  have hm' := hq.trans_le hm
  have hd : 0 < rateWidth e m := div_pos (sub_pos.mpr he) (by positivity)
  have hy : StrictMono y := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (Nat.cast_lt.mpr (poolIndex_strict hq hm hij)) hd) _
  have hstep (i : ℕ) : binLossOf f X (y i) (y (i+1)) ≤
      (chainLoss f X z (poolIndex m q (i+1)) - chainLoss f X z (poolIndex m q i)) +
      W^2 * en g (y i) (y (i+1)) := by
    have h := hy (Nat.lt_succ_self i)
    rw [binLossOf_bias hf.cont X h,add_comm]
    refine add_le_add (pool_step hf X hd _ _ (poolIndex_strict hq hm (Nat.lt_succ_self i))) ?_
    refine (bias_le_energy hf h.le).trans (mul_le_mul_of_nonneg_right ?_ (en_nonneg h.le))
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.le) (poolKnot_width he hm' hq i).2.le 2
  have hs := Finset.sum_le_sum (s := Finset.range q) (fun i _ => hstep i)
  have ht : ∑ i ∈ Finset.range q, en g (y i) (y (i+1)) = en g e.1 e.2 := by
    unfold en
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := y) (fun i _ => hf.sq _ _)]
    unfold y
    rw [(poolKnot_ends e hm' hq).1,(poolKnot_ends e hm' hq).2]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,ht,
    Finset.sum_range_sub (fun i => chainLoss f X z (poolIndex m q i)),poolIndex_last m hq,
    poolIndex_zero,show chainLoss f X z 0 = 0 by simp [chainLoss],sub_zero] at hs
  exact hs

theorem poolKnot_self (e : ℝ × ℝ) (hm : 0 < m) :
    poolKnot e m m = fun i : ℕ => e.1 + i*rateWidth e m := by
  funext i
  simp [poolKnot,poolIndex,mul_div_cancel_right₀ _ (show (m:ℝ) ≠ 0 by positivity)]

/-- Only runs that have actually been pooled pay the extra bias bound. -/
theorem pool_charges (hf : Dens f g) (X : Fin n → ℝ) {a b W : ℝ} {P : Bins}
    (hP : AlmostSure.PartOn a b P) (hab : a ≤ b) {M Q : ℝ × ℝ → ℕ}
    (hq : ∀ e ∈ P, 0 < Q e ∧ Q e ≤ M e)
    (hw : ∀ e ∈ P, Q e ≠ M e → rateWidth e (Q e) + rateWidth e (M e) ≤ W) :
    ∑ e ∈ P, chainLoss f X (poolKnot e (M e) (Q e)) (Q e) ≤
      (∑ e ∈ P, chainLoss f X (fun i => e.1 + i*rateWidth e (M e)) (M e)) +
        W^2 * en g a b := by
  have hsum : ∑ e ∈ P, en g e.1 e.2 = en g a b := by
    have h := block_telescope (fun t => en g a t) hP hab
    simp only [show en g a a = 0 by simp [en],sub_zero] at h
    refine Eq.trans (Finset.sum_congr rfl (fun e _ => ?_)) h
    linarith [en_add hf a e.1 e.2]
  rw [← hsum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h1,h2⟩ := hq e he
  have h3 := (hP.proper _ he).2.1
  have h4 := en_nonneg (g := g) h3.le
  by_cases h : Q e = M e
  · rw [h,poolKnot_self e (h1.trans_le h2)]
    exact le_add_of_nonneg_right (by positivity)
  have h5 : 0 ≤ rateWidth e (Q e) + rateWidth e (M e) := by
    have := sub_nonneg.mpr h3.le
    unfold rateWidth
    positivity
  exact (pool_loss hf X h3 h1 h2).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h5 (hw e he h) _) h4))

/-- Shared-grid comparison allowing unbounded original subdivision counts.
Keep short lists unchanged. On changed runs, ρ bounds one original width,
and W bounds the largest pooled bin. -/
theorem blockU_pool {N J k K : ℕ} (X : Fin n → ℝ) (t : ℝ)
    {a b h ρ D ε ω W : ℝ} {P : Bins} (hP : AlmostSure.PartOn a b P) (hab : a ≤ b)
    (hf : Dens f g) (he : 0 < ε) (he' : ε ≤ 1/3) (hd : 0 < D)
    (hrho : 0 ≤ ρ) (hh : h + ρ ≤ ε*D)
    {p : ℝ → ℕ} (hl : p a = 0) (hr : p b = k) (hp : ∀ e ∈ P, p e.1 < p e.2)
    (hs : ∀ u ∈ Icc a b, u - node N k J (p u) ∈ Icc (0:ℝ) h)
    (ha : node N (k*K.factorial) J 0 = a)
    {M Q : ℝ × ℝ → ℕ}
    (hq : ∀ e ∈ P, 0 < Q e ∧ Q e ≤ M e) (hK : ∀ e ∈ P, Q e ≤ K)
    (hw : ∀ e ∈ P, D + ρ ≤ rateWidth e (Q e))
    (hsmall : ∀ e ∈ P, Q e ≠ M e → rateWidth e (M e) ≤ ρ)
    (hwide : ∀ e ∈ P, Q e ≠ M e → rateWidth e (Q e) + rateWidth e (M e) ≤ W)
    (ho : ∀ u v, a ≤ u → v ≤ b → v-u ∈ Icc (0:ℝ) (h+ρ) → massErr f X u v ^ 2 ≤ ω) :
    blockU t f X N (k*K.factorial) J ≤ (1+3*ε) *
      (n * ((∑ e ∈ P, chainLoss f X (fun i => e.1 + i*rateWidth e (M e)) (M e)) +
        W^2 * en g a b)) +
      n * (2*(h+ρ)*en g a b + 8*ω/(ε*D^2)) * (b-a) + t * P.card := by
  let x (e : ℝ × ℝ) := poolKnot e (M e) (Q e)
  have hdev (e) (hE : e ∈ P) (i : ℕ) :
      x e i - (e.1 + i*rateWidth e (Q e)) ∈ Icc (0:ℝ) ρ := by
    obtain ⟨h1,h2⟩ := hq e hE
    unfold x
    by_cases hz : Q e = M e
    · rw [hz,poolKnot_self e (h1.trans_le h2),sub_self]
      exact ⟨le_rfl,hrho⟩
    have hm := poolKnot_error (hP.proper e hE).2.1 (h1.trans_le h2) h1 i
    exact ⟨hm.1,hm.2.le.trans (hsmall e hE hz)⟩
  have hwidth (e) (hE : e ∈ P) (i : ℕ) (_ : i < Q e) : D ≤ x e (i+1) - x e i := by
    have hv := (hdev e hE (i+1)).1
    push_cast at hv
    linarith only [hv,(hdev e hE i).2,hw e hE]
  have hmove (e) (hE : e ∈ P) (i : ℕ) (hi : i ≤ Q e) :
      x e i - node N (k*K.factorial) J (runNode K p e (Q e) i) ∈ Icc (0:ℝ) (h+ρ) := by
    obtain ⟨h1,h2,h3⟩ := hP.proper e hE
    have h4 := runNode_error (hp e hE).le (hq e hE).1 (hK e hE)
      (hs _ ⟨h1,h2.le.trans h3⟩) (hs _ ⟨h1.trans h2.le,h3⟩) hi
    have h5 := hdev e hE i
    constructor <;> linarith only [h4.1,h4.2,h5.1,h5.2]
  have h1 := blockU_move X t hP hab hf he he' hd hh hl hr hp
    (fun e hE => ⟨(hq e hE).1,hK e hE⟩) x
    (fun e hE => poolKnot_ends e ((hq e hE).1.trans_le (hq e hE).2) (hq e hE).1)
    hwidth hmove ha ho
  exact h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pool_charges hf X hP hab hq hwide)
      (Nat.cast_nonneg _)) (by positivity)) le_rfl) le_rfl)

end OracleCount.PseudoRegular
