module

public import TameBins.FlatRayleigh
public import TameBins.FlatUniform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# The greatest count for a uniform sample is a Rayleigh variable in the limit

The first lemmas are those of `StepCounts.Moments` and `StepCounts.Asymptotics` on the birthday law.
`meet_tendsto`: if `k/n → p`, then the mean of `g (m/√n)` for a uniform sample of size `k` converges
to the mean of `g (√p R)`, for all `g` with `|g' x| ≤ C (1 + x)`. This contains the characteristic
function and the first two moments.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount
variable {n k : ℕ}

/-- The probability that r birthdays among n days are distinct. -/
def birthdayTail (n r : ℕ) : ℝ := ∏ i ∈ Finset.range r, (1 - (i : ℝ) / n)

theorem birthdayTail_succ (n r : ℕ) :
    birthdayTail n (r + 1) = birthdayTail n r * (1 - (r : ℝ) / n) := Finset.prod_range_succ _ _

theorem birthdayTail_eq (hn : 0 < n) {r : ℕ} (hr : r ≤ n) :
    birthdayTail n r = n.descFactorial r / (n : ℝ) ^ r := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  induction r with
  | zero => simp [birthdayTail]
  | succ r ih =>
    rw [birthdayTail_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega), pow_succ]
    field_simp

theorem birthdayTail_eq_zero (hn : 0 < n) {r : ℕ} (hr : n < r) : birthdayTail n r = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hr) ?_
  rw [div_self (by positivity), sub_self]

theorem sum_div_range (n r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (i : ℝ) / n = ((r : ℝ) + 1) * r / (2 * n) := by
  rw [← Finset.sum_div]
  have h : ∑ i ∈ Finset.range (r + 1), (i : ℝ) = ((r : ℝ) + 1) * r / 2 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h, div_div]

theorem birthdayTail_nonneg (hn : 0 < n) (r : ℕ) : 0 ≤ birthdayTail n r := by
  rcases le_or_gt r n with h | h
  · refine Finset.prod_nonneg fun i hi => sub_nonneg.mpr ?_
    refine (div_le_one (by positivity)).mpr ?_
    exact_mod_cast ((Finset.mem_range.mp hi).trans_le h).le
  · rw [birthdayTail_eq_zero hn h]

theorem birthdayTail_le (hn : 0 < n) (r : ℕ) :
    birthdayTail n (r + 1) ≤ Real.exp (-(((r : ℝ) + 1) * r / (2 * n))) := by
  rcases le_or_gt (r + 1) n with h | h
  · rw [← sum_div_range, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr ?_) fun i _ => ?_
    · refine (div_le_one (by positivity)).mpr ?_
      exact_mod_cast ((Finset.mem_range.mp hi).trans_le h).le
    · linarith [Real.add_one_le_exp (-((i : ℝ) / n))]
  · rw [birthdayTail_eq_zero hn h]; exact (Real.exp_pos _).le

theorem le_birthdayTail {r : ℕ} (hr : r < n) :
    Real.exp (-(((r : ℝ) + 1) * r / (2 * n) / (1 - (r : ℝ) / n))) ≤ birthdayTail n (r + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  have hq : 0 < 1 - (r : ℝ) / n := sub_pos.mpr ((div_lt_one hn').mpr (by exact_mod_cast hr))
  rw [← sum_div_range, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
  have hir : (i : ℝ) / n ≤ (r : ℝ) / n := by
    gcongr; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi0 : 0 ≤ (i : ℝ) / n := by positivity
  have hp : 0 < 1 - (i : ℝ) / n := by linarith
  rw [← Real.le_log_iff_exp_le hp]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  have h₁ : 1 - (1 - (i : ℝ) / n)⁻¹ = -((i : ℝ) / n / (1 - (i : ℝ) / n)) := by
    have hp' := hp.ne'
    generalize (i : ℝ) / n = u at hp'
    field_simp; ring
  rw [h₁, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hi0 hq (by linarith)

/-! ### The number of meetings -/

/-- The number of meetings of the empirical distribution function with the diagonal. -/
def meetNo (Y : Fin k → ℝ) : ℕ := (meetTimes (slot Y) k).card

theorem measurable_slot : Measurable (slot : (Fin n → ℝ) → Fin n → ℕ) :=
  Measurable.of_eval fun i =>
    Nat.measurable_floor.comp (by fun_prop : Measurable fun X : Fin n → ℝ => (n : ℝ) * X i)

theorem measurable_meetNo : Measurable (meetNo : (Fin k → ℝ) → ℕ) :=
  (measurable_of_countable fun c : Fin k → ℕ => (meetTimes c k).card).comp measurable_slot

theorem meetNo_le (Y : Fin k → ℝ) : meetNo Y ≤ k := meetTimes_card_le k

theorem meetNo_tail (hk : 0 < k) (r : ℕ) :
    (iidLaw uniformLaw k).real {Y | r < meetNo Y} = birthdayTail k (r + 1) := by
  classical
  rcases le_or_gt (r+1) k with hr | hr
  · rw [birthdayTail_eq hk hr]
    have h1 := slot_law hk fun c => r + 1 ≤ (meetTimes c k).card
    have h2 := (meet_counts (by omega : 1 ≤ r + 1) k hk).1
    unfold atLeast at h2
    rw [show {Y : Fin k → ℝ | r < meetNo Y} = {Y | r + 1 ≤ (meetTimes (slot Y) k).card} from rfl,
      h1, h2, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hr]
  · rw [birthdayTail_eq_zero hk hr]
    have : {Y : Fin k → ℝ | r < meetNo Y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun Y (hY : r < meetNo Y) =>
        by have := meetNo_le Y; omega
    rw [this]; simp

theorem lt_scaled {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (m : ℕ) : x < m/s ↔ ⌊x*s⌋₊ < m := by
  rw [lt_div_iff₀ hs, Nat.floor_lt (by positivity)]

theorem tail_scaled {s x : ℝ} (hk : 0 < k) (hs : 0 < s) (hx : 0 ≤ x) :
    (iidLaw uniformLaw k).real {Y | x < (meetNo Y : ℝ)/s} = birthdayTail k (⌊x*s⌋₊+1) := by
  simp only [lt_scaled hs hx]; exact meetNo_tail hk _

/-! ### The limit -/

variable {ι : Type*} {l : Filter ι}

theorem tail_tendsto {N ν : ι → ℕ} (hN : Tendsto N l atTop) {p x : ℝ} (hp : 0 < p)
    (h : Tendsto (fun i => (ν i : ℝ)/N i) l (𝓝 p)) (hx : 0 ≤ x) :
    Tendsto (fun i => birthdayTail (ν i) (⌊x*√(N i)⌋₊+1)) l
      (𝓝 (Real.exp (-(x^2/(2*p))))) := by
  have hs : Tendsto (fun i => √(N i:ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  let q (i : ι) : ℝ := (⌊x*√(N i)⌋₊ : ℝ)/√(N i)
  have hq : Tendsto q l (𝓝 x) := (tendsto_nat_floor_mul_div_atTop hx).comp hs
  have hq' : Tendsto (fun i => 1/√(N i:ℝ)) l (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (a := (1:ℝ)) hs
  have l1 : Tendsto (fun i => ((⌊x*√(N i)⌋₊:ℝ)+1)*⌊x*√(N i)⌋₊/(2*ν i)) l (𝓝 (x^2/(2*p))) := by
    have h1 := ((hq.add hq').mul hq).div (h.const_mul 2) (by positivity)
    rw [add_zero, ← sq] at h1
    refine h1.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hn
    have hn' : (0:ℝ) < N i := by exact_mod_cast hn
    have e : √(N i:ℝ)*√(N i) = N i := Real.mul_self_sqrt hn'.le
    simp only [q, Pi.div_apply]
    rcases eq_or_ne (ν i:ℝ) 0 with h0 | h0
    · simp [h0]
    · have := Real.sqrt_pos.mpr hn'
      field_simp
      rw [Real.sq_sqrt hn'.le]; ring
  have l2 : Tendsto (fun i => (⌊x*√(N i)⌋₊:ℝ)/ν i) l (𝓝 0) := by
    have h1 := (hq.mul hq').div h hp.ne'
    rw [mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hn
    have hn' : (0:ℝ) < N i := by exact_mod_cast hn
    simp only [q, Pi.div_apply]
    rcases eq_or_ne (ν i:ℝ) 0 with h0 | h0
    · simp [h0]
    · have := Real.sqrt_pos.mpr hn'
      field_simp
      rw [Real.sq_sqrt hn'.le]; ring
  have lo := ((l1.div (tendsto_const_nhds.sub l2) (by norm_num : (1:ℝ) - 0 ≠ 0)).neg).rexp
  have up := l1.neg.rexp
  rw [sub_zero, div_one] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [l2.eventually (gt_mem_nhds one_pos), h.eventually (lt_mem_nhds hp)] with i h1 h2
    have h3 : (0:ℝ) < ν i := by
      by_contra h0
      have : (ν i:ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [this, zero_div] at h2; exact h2.false
    rw [div_lt_one h3] at h1
    exact le_birthdayTail (by exact_mod_cast h1)
  · filter_upwards [h.eventually (lt_mem_nhds hp)] with i h2
    have h3 : 0 < ν i := by
      rcases Nat.eq_zero_or_pos (ν i) with h0 | h0
      · rw [h0] at h2; simp at h2
      · exact h0
    exact birthdayTail_le h3 _

theorem tail_dominated {x p : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hk : 0 < k) (hn : 0 < n)
    (h : (k:ℝ) ≤ 2*p*n) : birthdayTail k (⌊x*√n⌋₊+1) ≤
      Real.exp (1/(8*p)) * Real.exp (-(1/(8*p))*x^2) := by
  refine (birthdayTail_le hk _).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr hn'
  have e : √(n:ℝ)^2 = n := Real.sq_sqrt (by positivity)
  set r : ℝ := (⌊x*√n⌋₊ : ℝ)
  have h1 : x*√n < r+1 := Nat.lt_floor_add_one _
  have h0 : 0 ≤ r := Nat.cast_nonneg _
  have h2 : x^2*n - x*n ≤ (r+1)*r := by
    rcases le_total (x*√n) 1 with h3 | h3
    · have h4 : x ≤ 1 := by nlinarith
      nlinarith [mul_nonneg h0 h0, mul_nonneg hx (sub_nonneg.mpr h4)]
    · have h4 : (x*√n)*(x*√n-1) ≤ (r+1)*r := by
        apply mul_le_mul <;> nlinarith
      have h5 : x*√n ≤ x*n := by nlinarith
      nlinarith
  have h6 : (x^2-x)/(4*p) ≤ (r+1)*r/(2*k) ∨ x^2 - x < 0 := by
    rcases lt_or_ge (x^2-x) 0 with h7 | h7
    · exact .inr h7
    · left
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (x^2-x)*(2*k) ≤ (x^2-x)*(2*(2*p*n)) := by gcongr
        _ = (x^2*n-x*n)*(4*p) := by ring
        _ ≤ _ := by gcongr
  have h8 : 0 ≤ (r+1)*r/(2*k) := by positivity
  have h9 : 1/(8*p) + -(1/(8*p))*x^2 = -((x^2-x)/(4*p)) + (x-1)^2/(8*p) := by field_simp; ring
  have h10 : 0 ≤ (x-1)^2/(8*p) := by positivity
  rcases h6 with h6 | h6
  · linarith
  · have : 0 ≤ -((x^2-x)/(4*p)) := by
      rw [← neg_div]; exact div_nonneg (by linarith) (by positivity)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem meet_layer (hk : 0 < k) (hn : 0 < n) {g g' : ℝ → E} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') {C : ℝ} (hC : ∀ x, 0 ≤ x → ‖g' x‖ ≤ C * (1 + x)) :
    ∫ Y, g ((meetNo Y : ℝ)/√n) ∂iidLaw uniformLaw k =
      g 0 + ∫ x in Ioi (0:ℝ), birthdayTail k (⌊x*√n⌋₊+1) • g' x := by
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hm : Measurable fun Y : Fin k → ℝ => (meetNo Y : ℝ)/√n :=
    ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp measurable_meetNo).div_const _
  have hi : Integrable (fun Y : Fin k → ℝ => ((meetNo Y : ℝ)/√n)^2) (iidLaw uniformLaw k) := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (((k:ℝ)/√n)^2)
      (ae_of_all _ fun Y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : (meetNo Y:ℝ) ≤ k := by exact_mod_cast meetNo_le Y
    gcongr
  rw [layer hm (ae_of_all _ fun Y => by positivity) hi hg hc hC]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [tail_scaled hk hs (le_of_lt hx)]

/-- **The Rayleigh limit for a uniform sample**, for the means of smooth functions. -/
theorem meet_tendsto [l.IsCountablyGenerated] {N ν : ι → ℕ} (hN : Tendsto N l atTop) {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun i => (ν i : ℝ)/N i) l (𝓝 p)) {g g' : ℝ → E}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') {C : ℝ}
    (hC : ∀ x, 0 ≤ x → ‖g' x‖ ≤ C * (1 + x)) :
    Tendsto (fun i => ∫ Y, g ((meetNo Y : ℝ)/√(N i)) ∂iidLaw uniformLaw (ν i)) l
      (𝓝 (∫ z, g (√p * z) ∂rayleigh)) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  rw [rayleigh_layer hp hg hc hC]
  have hev : ∀ᶠ i in l, 0 < N i ∧ 0 < ν i ∧ (ν i:ℝ) ≤ 2*p*N i := by
    filter_upwards [hN.eventually_gt_atTop 0, h.eventually (lt_mem_nhds hp),
      h.eventually (gt_mem_nhds (by linarith : p < 2*p))] with i h1 h2 h3
    refine ⟨h1, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (ν i) with h0 | h0
      · rw [h0] at h2; simp at h2
      · exact h0
    · rw [div_lt_iff₀ (by exact_mod_cast h1)] at h3; exact h3.le
  have key : Tendsto (fun i => ∫ x in Ioi (0:ℝ), birthdayTail (ν i) (⌊x*√(N i)⌋₊+1) • g' x) l
      (𝓝 (∫ x in Ioi (0:ℝ), Real.exp (-(x^2/(2*p))) • g' x)) := by
    let b (x : ℝ) : ℝ := Real.exp (1/(8*p)) * Real.exp (-(1/(8*p))*x^2) * (C*(1+x))
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun i => ?_
      have : Measurable fun x : ℝ => birthdayTail (ν i) (⌊x*√(N i)⌋₊+1) :=
        (measurable_of_countable fun r : ℕ => birthdayTail (ν i) (r+1)).comp
          (Nat.measurable_floor.comp (measurable_id.mul_const _))
      exact this.aestronglyMeasurable.smul hc.aestronglyMeasurable
    · filter_upwards [hev] with i ⟨h1, h2, h3⟩
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hx : 0 ≤ x := le_of_lt hx
      rw [norm_smul, Real.norm_of_nonneg (birthdayTail_nonneg h2 _)]
      exact mul_le_mul (tail_dominated hp hx h2 h1 h3) (hC x hx) (norm_nonneg _) (by positivity)
    · have hb : 0 < 1/(8*p) := by positivity
      have i1 := (integrable_exp_neg_mul_sq hb).add (integrable_mul_exp_neg_mul_sq hb)
      refine ((i1.const_mul (Real.exp (1/(8*p)) * C)).integrableOn).congr
        (ae_of_all _ fun x => ?_)
      simp only [b, Pi.add_apply]; ring
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      exact (tail_tendsto hN hp h (le_of_lt hx)).smul_const _
  refine (key.const_add (g 0)).congr' ?_
  filter_upwards [hev] with i ⟨h1, h2, _⟩
  exact (meet_layer h2 h1 hg hc hC).symm

/-- The means are bounded in all sizes `k ≤ n`. -/
theorem meet_bound {g g' : ℝ → E} (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') {C : ℝ}
    (hC : ∀ x, 0 ≤ x → ‖g' x‖ ≤ C * (1 + x)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n k : ℕ, 0 < n → k ≤ n →
      ‖∫ Y, g ((meetNo Y : ℝ)/√n) ∂iidLaw uniformLaw k‖ ≤ B := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  let b (x : ℝ) : ℝ := Real.exp (1/(8*(1/2))) * Real.exp (-(1/(8*(1/2)))*x^2) * (C*(1+x))
  have hbi : IntegrableOn b (Ioi 0) := by
    have hb : (0:ℝ) < 1/(8*(1/2)) := by norm_num
    have i1 := (integrable_exp_neg_mul_sq hb).add (integrable_mul_exp_neg_mul_sq hb)
    refine ((i1.const_mul (Real.exp (1/(8*(1/2))) * C)).integrableOn).congr
      (ae_of_all _ fun x => ?_)
    simp only [b, Pi.add_apply]; ring
  have hb0 : 0 ≤ ∫ x in Ioi (0:ℝ), b x := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have : 0 < x := hx
    positivity
  refine ⟨‖g 0‖ + ∫ x in Ioi (0:ℝ), b x, by positivity, fun n k hn hkn => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h (Y : Fin 0 → ℝ) : meetNo Y = 0 := Nat.le_zero.mp (meetNo_le Y)
    simp only [h, Nat.cast_zero, zero_div, integral_const, probReal_univ, one_smul]
    linarith
  rw [meet_layer hk hn hg hc hC]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine norm_integral_le_of_norm_le hbi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun x hx => ?_))
  have hx : 0 ≤ x := le_of_lt hx
  rw [norm_smul, Real.norm_of_nonneg (birthdayTail_nonneg hk _)]
  refine mul_le_mul (tail_dominated (by norm_num) hx hk hn ?_) (hC x hx) (norm_nonneg _)
    (by positivity)
  have : (k:ℝ) ≤ n := by exact_mod_cast hkn
  linarith

end TameBins.FlatPiece
