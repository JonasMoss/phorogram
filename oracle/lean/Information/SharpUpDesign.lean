module

public import Information.SharpUpShift
import Mathlib.Tactic

@[expose] public section

/-! # Partitions with coded shifts, and their risk in the Gaussian model -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk
variable {ν p q c M B : ℕ}

/-- Cost of a grid with bins of length 2p on 2p(B+1) cells from b on, shifted by 2s+1. -/
def shiftCost (p B b s : ℕ) : CostFun := fun f =>
  f b (b+(2*s+1)) + ∑ r ∈ range B, f (b+(2*s+1)+2*p*r) (b+(2*s+1)+2*p*(r+1)) +
    f (b+(2*s+1)+2*p*B) (b+2*p*(B+1))

theorem shift_route (b : ℕ) {s : ℕ} (hs : s < p) : Route b (b+2*p*(B+1)) (shiftCost p B b s) := by
  have hr (R : ℕ) : Route b (b+(2*s+1)+2*p*R) (fun f => f b (b+(2*s+1)) +
      ∑ r ∈ range R, f (b+(2*s+1)+2*p*r) (b+(2*s+1)+2*p*(r+1))) := by
    induction R with
    | zero => simpa using Route.single (u := b) (v := b+(2*s+1)) (by omega)
    | succ R ih =>
      have := ih.snoc (w := b+(2*s+1)+2*p*(R+1)) (by rw [Nat.mul_succ]; omega)
      simpa only [sum_range_succ, add_assoc] using this
  exact (hr B).snoc (by rw [Nat.mul_succ]; omega)

/-- Concatenation over q sub-blocks with shifts d. -/
def digCost (p B q : ℕ) (d : ℕ → ℕ) : CostFun := fun f =>
  ∑ u ∈ range q, shiftCost p B (u*(2*p*(B+1))) (d u) f

theorem dig_route {d : ℕ → ℕ} (hd : ∀ u, d u < p) (q : ℕ) :
    Route 0 (q*(2*p*(B+1))) (digCost p B q d) := by
  induction q with
  | zero =>
    unfold digCost
    simp only [range_zero, sum_empty, Nat.zero_mul]
    exact Route.nil
  | succ q ih =>
    have := ih.append (shift_route (B := B) (q*(2*p*(B+1))) (hd q))
    rw [Nat.succ_mul, show digCost p B (q+1) d = fun f => digCost p B q d f +
      shiftCost p B (q*(2*p*(B+1))) (d q) f from funext fun f => sum_range_succ _ _]
    exact this

theorem modelCost_win (a b δ : ℝ) (g : ℕ → ℝ) (i m : ℕ) :
    modelCost a b δ g i (i+m) = a^2*((m:ℝ)*δ)^3/12 + b*win i m g := by
  unfold modelCost win
  push_cast
  rw [add_sub_cancel_left, mul_div_assoc b]

/-- Centered noise of the end bins minus that of one extra full bin. -/
def ends (p B b s : ℕ) (g : ℕ → ℝ) : ℝ :=
  (win b (2*s+1) g - 1) + (win (b+(2*s+1)+2*p*B) (2*p-(2*s+1)) g - 1) -
    (win (b+(2*s+1)+2*p*B) (2*p) g - 1)

theorem nice_ends (p B b s : ℕ) : Nice (ends p B b s) :=
  (((nice_win _ _).sub (Nice.const 1)).add ((nice_win _ _).sub (Nice.const 1))).sub
    ((nice_win _ _).sub (Nice.const 1))

theorem ends_dev (b : ℕ) {s : ℕ} (hs : s < p) : ∫ g, |ends p B b s g| ∂gaussLaw ≤ 6 := by
  have n (a m) : Integrable (fun g => |win a m g - 1|) gaussLaw :=
    ((nice_win a m).sub (Nice.const 1)).int.abs
  have h := integral_mono (nice_ends p B b s).int.abs
    (((n b (2*s+1)).fun_add (n (b+(2*s+1)+2*p*B) (2*p-(2*s+1)))).fun_add (n (b+(2*s+1)+2*p*B) (2*p)))
    (fun g => by
      unfold ends
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  rw [integral_add ((n _ _).fun_add (n _ _)) (n _ _), integral_add (n _ _) (n _ _)] at h
  have h1 := win_dev b (m := 2*s+1) (by omega)
  have h2 := win_dev (b+(2*s+1)+2*p*B) (m := 2*p-(2*s+1)) (by omega)
  have h3 := win_dev (b+(2*s+1)+2*p*B) (m := 2*p) (by omega)
  linarith

theorem shiftCost_model (a : ℝ) {b δ : ℝ} (hδ : 0 ≤ δ) (g : ℕ → ℝ) (i : ℕ) {s : ℕ}
    (hs : s < p) :
    shiftCost p B i s (modelCost a b δ g) ≤ (B+1)*(a^2*(2*p*δ)^3/12) +
      b*((B+2) + ∑ r ∈ range (B+1), (win (i+2*(s+p*r)+1) (2*p) g - 1) + ends p B i s g) := by
  have e1 (r : ℕ) : i+(2*s+1)+2*p*(r+1) = (i+(2*s+1)+2*p*r) + 2*p := by ring
  have e2 : i+2*p*(B+1) = (i+(2*s+1)+2*p*B) + (2*p-(2*s+1)) := by
    rw [Nat.mul_succ]; omega
  have e3 (r : ℕ) : i+2*(s+p*r)+1 = i+(2*s+1)+2*p*r := by ring
  unfold shiftCost
  simp only [e1, e2, e3, modelCost_win, sum_add_distrib, ← mul_sum, ends, sum_sub_distrib,
    sum_range_succ _ B]
  have h1 : (((2*s+1:ℕ):ℝ)*δ)^3 + (((2*p-(2*s+1):ℕ):ℝ)*δ)^3 ≤ (2*p*δ)^3 := by
    rw [Nat.cast_sub (by omega)]
    have hx : (0:ℝ) ≤ ((2*s+1:ℕ):ℝ)*δ := by positivity
    have hy : (0:ℝ) ≤ (((2*p:ℕ):ℝ)-((2*s+1:ℕ):ℝ))*δ :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 2*s+1 ≤ 2*p))) hδ
    have e : (2*p*δ:ℝ) = ((2*s+1:ℕ):ℝ)*δ + (((2*p:ℕ):ℝ)-((2*s+1:ℕ):ℝ))*δ := by push_cast; ring
    rw [e]
    nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a^2/12)
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast at h2 ⊢
  linarith

/-- Shifts of candidate i, on all sub-blocks. -/
def digs (ν p : ℕ) (i : Fin (ν+1)) (u : ℕ) : ℕ := if h : u < p^(ν+1) then dig ν p ⟨u,h⟩ i else 0

theorem digs_lt (hp : 0 < p) (i : Fin (ν+1)) (u : ℕ) : digs ν p i u < p := by
  unfold digs; split_ifs
  · exact Fin.isLt _
  · exact hp

/-- The candidates. -/
def cands (ν p B : ℕ) (i : Fin (ν+1)) : CostFun := digCost p B (p^(ν+1)) (digs ν p i)

/-- Centered noise of the bins that straddle two chunks. -/
def strad (ν p c M : ℕ) (i : Fin (ν+1)) (g : ℕ → ℝ) : ℝ :=
  ∑ x ∈ (univ : Finset (Fin (p^(ν+1)))) ×ˢ range M,
    (win ((x.1*M+x.2)*(2*p*(c+1)) + 2*(dig ν p x.1 i+p*c)+1) (2*p) g - 1)

theorem strad_dev (hp : 0 < p) (hc : 0 < c) (i : Fin (ν+1)) :
    ∫ g, |strad ν p c M i g| ∂gaussLaw ≤ √(2*((p:ℝ)^(ν+1)*M)) := by
  have h := win_sum_dev ((univ : Finset (Fin (p^(ν+1)))) ×ˢ range M)
    (fun x => (x.1*M+x.2)*(2*p*(c+1)) + 2*(dig ν p x.1 i+p*c)+1) (m := 2*p) (by omega) (by
      rintro ⟨u,m⟩ hx ⟨u',m'⟩ hx' hne
      have hm := mem_range.mp (mem_product.mp hx).2
      have hm' := mem_range.mp (mem_product.mp hx').2
      dsimp only at hm hm' ⊢
      have hy : (u:ℕ)*M+m ≠ u'*M+m' := fun e => hne (by
        have hM : 0 < M := by omega
        have u1 := congrArg (· % M) e
        have u2 := congrArg (· / M) e
        simp only [Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm',
          Nat.mul_add_div hM, Nat.div_eq_of_lt hm, Nat.div_eq_of_lt hm', add_zero] at u1 u2
        exact Prod.ext (Fin.ext u2) u1)
      have h1 := far_chunks (C := 2*p*(c+1)) hy
      have h2 : 2*p*2 ≤ 2*p*(c+1) := Nat.mul_le_mul_left _ (by omega)
      have a1 := (dig ν p u i).2
      have a2 := (dig ν p u' i).2
      omega)
  simpa [strad] using h

/-- Mean over shifts of the noise inside chunks. -/
def common (ν p c M : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ u : Fin (p^(ν+1)), ∑ m ∈ range M, (p:ℝ)⁻¹ * ∑ s : Fin p, chunk p c ((u*M+m)*(2*p*(c+1))) s g

theorem sum_chunks (F : ℕ → ℝ) (n M : ℕ) :
    ∑ r ∈ range (n*M), F r = ∑ m ∈ range M, ∑ ρ ∈ range n, F (n*m+ρ) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- Cost of a candidate in the model. -/
theorem cands_model (a : ℝ) {b δ : ℝ} (hδ : 0 ≤ δ) (g : ℕ → ℝ)
    (hB : B+1 = (c+1)*M) (i : Fin (ν+1)) :
    cands ν p B i (modelCost a b δ g) ≤ (p:ℝ)^(ν+1)*((B+1)*(a^2*(2*p*δ)^3/12)) +
      b*((p:ℝ)^(ν+1)*(B+2) + (common ν p c M g - core ν p c M g i + strad ν p c M i g) +
        ∑ u : Fin (p^(ν+1)), ends p B (u*(2*p*(B+1))) (dig ν p u i) g) := by
  have h1 : cands ν p B i (modelCost a b δ g) =
      ∑ u : Fin (p^(ν+1)), shiftCost p B (u*(2*p*(B+1))) (dig ν p u i) (modelCost a b δ g) := by
    rw [cands, digCost, sum_range]
    refine sum_congr rfl fun u _ => ?_
    simp [digs]
  rw [h1]
  refine (sum_le_sum fun u _ => shiftCost_model a hδ g _ (dig ν p u i).2).trans_eq ?_
  have h2 (u : Fin (p^(ν+1))) : ∑ r ∈ range (B+1),
      (win (u*(2*p*(B+1))+2*(dig ν p u i+p*r)+1) (2*p) g - 1) =
      ∑ m ∈ range M, (chunk p c ((u*M+m)*(2*p*(c+1))) (dig ν p u i) g +
        (win ((u*M+m)*(2*p*(c+1)) + 2*(dig ν p u i+p*c)+1) (2*p) g - 1)) := by
    rw [hB, sum_chunks]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_range_succ, chunk]
    have e (ρ : ℕ) : (u:ℕ)*(2*p*((c+1)*M))+2*(dig ν p u i+p*((c+1)*m+ρ))+1 =
        (u*M+m)*(2*p*(c+1)) + 2*(dig ν p u i+p*ρ)+1 := by ring
    simp only [e]
  have c1 : ∑ u : Fin (p^(ν+1)), ∑ m ∈ range M, chunk p c ((u*M+m)*(2*p*(c+1))) (dig ν p u i) g =
      common ν p c M g - core ν p c M g i := by
    simp only [common, core, cen, sum_sub_distrib]; ring
  have c2 : ∑ u : Fin (p^(ν+1)), ∑ m ∈ range M,
      (win ((u*M+m)*(2*p*(c+1)) + 2*(dig ν p u i+p*c)+1) (2*p) g - 1) = strad ν p c M i g := by
    rw [strad, sum_product]
  simp only [h2]
  rw [sum_add_distrib, ← mul_sum _ _ b, sum_add_distrib, sum_add_distrib]
  simp only [sum_add_distrib]
  rw [c1, c2]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Mean cost of the best candidate in the model. -/
theorem cands_risk (hp : 0 < p) (hc : 0 < c) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {T : ℕ}
    (hM : 0 < M) (hB : B+1 = (c+1)*M) :
    routeRisk a b T (p^(ν+1)*(2*p*(B+1))) (cands ν p B) ≤
      a^2*(T:ℝ)^3/(12*((p:ℝ)^(ν+1)*(c+1)*M)^2) + b*((p:ℝ)^(ν+1)*(c+1)*M + (p:ℝ)^(ν+1) -
        ∫ g, top (core ν p c M g) ∂gaussLaw +
        (ν+1)*(√(2*((p:ℝ)^(ν+1)*M)) + 6*(p:ℝ)^(ν+1))) := by
  let k := p^(ν+1)*(2*p*(B+1))
  let δ : ℝ := (T:ℝ)/k
  have hδ : 0 ≤ δ := by positivity
  let E (i : Fin (ν+1)) (g : ℕ → ℝ) : ℝ :=
    ∑ u : Fin (p^(ν+1)), ends p B (u*(2*p*(B+1))) (dig ν p u i) g
  let A : ℝ := (p:ℝ)^(ν+1)*((B+1)*(a^2*(2*p*δ)^3/12))
  have nS (i) : Nice (strad ν p c M i) :=
    Nice.sum _ fun _ => (nice_win _ _).sub (Nice.const 1)
  have nE (i) : Nice (E i) := Nice.sum _ fun _ => nice_ends _ _ _ _
  have nC : Nice (common ν p c M) :=
    Nice.sum _ fun _ => Nice.sum _ fun _ => (Nice.sum _ fun _ => nice_chunk _ _ _ _).cmul _
  have nK (i) : Nice (fun g => core ν p c M g i) := by
    have : Nice (fun g => -1 * ∑ u : Fin (p^(ν+1)), ∑ m ∈ range M,
        cen (fun s : Fin p => chunk p c ((u*M+m)*(2*p*(c+1))) s g) (dig ν p u i)) :=
      (Nice.sum _ fun _ => Nice.sum _ fun _ => (nice_chunk _ _ _ _).sub
        ((Nice.sum _ fun _ => nice_chunk _ _ _ _).cmul _)).cmul _
    unfold core
    simpa only [neg_one_mul] using this
  have hC0 : ∫ g, common ν p c M g ∂gaussLaw = 0 := by
    unfold common
    rw [integral_finsetSum _ fun (u : Fin (p^(ν+1))) _ => (Nice.sum (range M) fun m =>
      (Nice.sum univ fun s : Fin p => nice_chunk p c ((u*M+m)*(2*p*(c+1))) s).cmul _).int]
    refine sum_eq_zero fun u _ => ?_
    rw [integral_finsetSum _ fun m _ =>
      ((Nice.sum univ fun s : Fin p => nice_chunk p c ((u*M+m)*(2*p*(c+1))) s).cmul _).int]
    refine sum_eq_zero fun m _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun s _ => (nice_chunk _ _ _ _).int]
    simp [chunk_mean hp]
  let N (g : ℕ → ℝ) : ℝ := (p:ℝ)^(ν+1)*(B+2) + common ν p c M g - top (core ν p c M g) +
    ∑ i, (|strad ν p c M i g| + |E i g|)
  have hle (g : ℕ → ℝ) : bestCost (cands ν p B) (modelCost a b δ g) ≤ A + b*N g := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (ν+1))) (core ν p c M g)
    refine ((bestCost_le _ _ i).trans (cands_model a hδ g hB i)).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
    have h1 : top (core ν p c M g) = core ν p c M g i := hi
    have h2 := single_le_sum (f := fun i => |strad ν p c M i g| + |E i g|)
      (fun _ _ => by positivity) (mem_univ i)
    have h3 := le_abs_self (strad ν p c M i g)
    have h4 := le_abs_self (E i g)
    simp only [N, h1]
    change _ + _ + E i g ≤ _
    linarith
  have iT : Integrable (fun g => top (core ν p c M g)) gaussLaw := top_integrable fun i => (nK i).int
  have iR (i) : Integrable (fun g => |strad ν p c M i g| + |E i g|) gaussLaw :=
    (nS i).int.abs.add (nE i).int.abs
  have iN1 : Integrable (fun g => (p:ℝ)^(ν+1)*(B+2) + common ν p c M g) gaussLaw :=
    (integrable_const _).add nC.int
  have iN2 : Integrable (fun g => (p:ℝ)^(ν+1)*(B+2) + common ν p c M g - top (core ν p c M g))
    gaussLaw := iN1.sub iT
  have iN : Integrable N gaussLaw := iN2.add (integrable_finsetSum _ fun i _ => iR i)
  have h0 := integral_mono (μ := gaussLaw) (f := fun g => bestCost (cands ν p B) (modelCost a b δ g))
    (bestCost_integrable (k := k) (fun i => dig_route (digs_lt hp i) _)
      fun i j _ _ => modelCost_integrable _ _ _ _ _)
    ((integrable_const A).add (iN.const_mul b)) hle
  rw [integral_add' (integrable_const _) (iN.const_mul b), integral_const_mul b] at h0
  have h1 : ∫ g, N g ∂gaussLaw = (p:ℝ)^(ν+1)*(B+2) - ∫ g, top (core ν p c M g) ∂gaussLaw +
      ∑ i, (∫ g, |strad ν p c M i g| ∂gaussLaw + ∫ g, |E i g| ∂gaussLaw) := by
    simp only [N]
    rw [integral_add iN2 (integrable_finsetSum _ fun i _ => iR i), integral_sub iN1 iT,
      integral_add (integrable_const _) nC.int, hC0, integral_finsetSum _ fun i _ => iR i,
      sum_congr rfl fun i _ => integral_add (nS i).int.abs (nE i).int.abs]
    simp
  have h2 (i) : ∫ g, |E i g| ∂gaussLaw ≤ 6*(p:ℝ)^(ν+1) := by
    have h := integral_mono (nE i).int.abs (integrable_finsetSum univ fun (u : Fin (p^(ν+1))) _ =>
      (nice_ends p B (u*(2*p*(B+1))) (dig ν p u i)).int.abs) (fun g => abs_sum_le_sum_abs _ _)
    rw [integral_finsetSum _ fun u _ => (nice_ends _ _ _ _).int.abs] at h
    refine h.trans ((sum_le_sum fun u _ => ends_dev _ (dig ν p u i).2).trans_eq ?_)
    simp [mul_comm]
  have h3 : ∑ i, (∫ g, |strad ν p c M i g| ∂gaussLaw + ∫ g, |E i g| ∂gaussLaw) ≤
      (ν+1)*(√(2*((p:ℝ)^(ν+1)*M)) + 6*(p:ℝ)^(ν+1)) := by
    refine (sum_le_sum fun i _ => add_le_add (strad_dev hp hc i) (h2 i)).trans_eq ?_
    simp; ring
  have hB' : (B:ℝ)+1 = (c+1)*M := by exact_mod_cast hB
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hA : A = a^2*(T:ℝ)^3/(12*((p:ℝ)^(ν+1)*(c+1)*M)^2) := by
    simp only [A, δ, k]
    push_cast
    rw [hB']
    field_simp
  change ∫ g, bestCost (cands ν p B) (modelCost a b δ g) ∂gaussLaw ≤ _
  refine h0.trans ?_
  rw [h1, ← hA]
  simp only [integral_const, probReal_univ, one_smul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
  have e : (p:ℝ)^(ν+1)*(B+2) = (p:ℝ)^(ν+1)*(c+1)*M + (p:ℝ)^(ν+1) := by
    rw [mul_assoc _ ((c:ℝ)+1), ← hB']; ring
  rw [e]
  linarith

/-- Designs with ν+1 candidates whose noise gain is λ times the root of the number of bins. -/
theorem shift_design (ν : ℕ) {l : ℝ} (hl0 : 0 ≤ l) (hl : l < √(2/3) * emax ν) :
    ∃ D Q M₀ : ℕ, 0 < D ∧ ∀ M ≥ M₀, ∃ k, 0 < k ∧ ∃ F : Fin (ν+1) → CostFun,
      (∀ i, Route 0 k (F i)) ∧ ∀ (a b : ℝ) (T : ℕ), 0 ≤ b →
        routeRisk a b T k F ≤ a^2*(T:ℝ)^3/(12*((D:ℝ)*M)^2) + b*((D:ℝ)*M + Q - l*√((D:ℝ)*M)) := by
  let e := emax ν
  have he0 : 0 ≤ e := emax_nonneg ν
  -- the modulus p
  obtain ⟨p,hp,hpl⟩ : ∃ p : ℕ, 0 < p ∧ l < √(2/3*(1-((p:ℝ)^2)⁻¹)) * e := by
    have h1 : Tendsto (fun p : ℕ => √(2/3*(1-((p:ℝ)^2)⁻¹)) * e) atTop (𝓝 (√(2/3*(1-0))*e)) := by
      refine (Real.continuous_sqrt.tendsto _ |>.comp (((tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)).const_sub 1).const_mul
          (2/3))).mul_const e
    rw [sub_zero, mul_one] at h1
    obtain ⟨p,h2,h3⟩ := ((h1.eventually_const_lt hl).and (eventually_gt_atTop 0)).exists
    exact ⟨p,h3,h2⟩
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  set κ := 2/3*(1-((p:ℝ)^2)⁻¹) with hκ
  have hκ0 : 0 ≤ κ := by
    have := inv_le_one_of_one_le₀ (one_le_pow₀ hp' : (1:ℝ) ≤ (p:ℝ)^2)
    have : 0 ≤ 1-((p:ℝ)^2)⁻¹ := by linarith
    positivity
  let q : ℝ := (p:ℝ)^(ν+1)
  have hq : 1 ≤ q := one_le_pow₀ hp'
  -- the chunk length c
  obtain ⟨c,hc,hcl⟩ : ∃ c : ℕ, 0 < c ∧ l + (ν+1)*√2 + 2 < (√κ*e-l)*√(c:ℝ) := by
    have h1 := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (sub_pos.mpr hpl)
    obtain ⟨c,h2,h3⟩ := ((h1.eventually_gt_atTop (l + (ν+1)*√2 + 2)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨c,h3,h2⟩
  have hgap : √q*(l*√((c:ℝ)+1)) + (ν+1)*√(2*q) + 2 ≤ √(coreVar ν p c) * e := by
    have h1 : √q*(√κ*√c) ≤ √(coreVar ν p c) := by
      rw [← Real.sqrt_mul hκ0, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (chunk_var hp ν)
    have h2 : √((c:ℝ)+1) ≤ √c + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg c : (0:ℝ) ≤ c), Real.sqrt_nonneg (c:ℝ)]
    have h3 : √(2*q) = √q*√2 := by rw [Real.sqrt_mul two_pos.le, mul_comm]
    have h4 : 1 ≤ √q := Real.one_le_sqrt.mpr hq
    have h5 := mul_le_mul_of_nonneg_right h1 he0
    have h6 := mul_le_mul_of_nonneg_left h2 hl0
    rw [h3]
    nlinarith
  have hlim := (core_limit ν hp c).eventually_const_lt
    (by linarith : √(coreVar ν p c) * e - 1 < √(coreVar ν p c) * emax ν)
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.mp (hlim.and ((((Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (6*q*(ν+1))).and
      (eventually_gt_atTop 0))))
  refine ⟨p^(ν+1)*(c+1), p^(ν+1), M₁, by positivity, fun M hM => ?_⟩
  obtain ⟨h1,h2,hM0⟩ := hM₁ M hM
  have hM' : (0:ℝ) < M := by exact_mod_cast hM0
  obtain ⟨B,hB⟩ : ∃ B, B+1 = (c+1)*M := ⟨(c+1)*M-1, Nat.sub_add_cancel
    (Nat.succ_le_of_lt (Nat.mul_pos c.succ_pos hM0))⟩
  refine ⟨p^(ν+1)*(2*p*(B+1)), by positivity, cands ν p B, fun i => dig_route (digs_lt hp i) _,
    fun a b T hb => (cands_risk hp hc a hb hM0 hB).trans ?_⟩
  push_cast
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
  rw [integral_const_mul] at h1
  have hr : 0 < √(M:ℝ) := Real.sqrt_pos.mpr hM'
  have h3 : √(M:ℝ)*(√(coreVar ν p c) * e - 1) ≤ ∫ g, top (core ν p c M g) ∂gaussLaw := by
    have := mul_le_mul_of_nonneg_left h1.le hr.le
    rwa [mul_inv_cancel_left₀ hr.ne'] at this
  have h4 : √(2*(q*M)) = √(2*q)*√M := by rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have h5 : √(q*(c+1)*M) = √q*√((c:ℝ)+1)*√M := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  change q*(c+1)*M + q - _ + (ν+1)*(√(2*(q*M)) + 6*q) ≤ q*(c+1)*M + q - l*√(q*(c+1)*M)
  rw [h4, h5]
  simp only [Function.comp] at h2
  have h6 := mul_le_mul_of_nonneg_left hgap hr.le
  nlinarith

end OracleCount.Information
