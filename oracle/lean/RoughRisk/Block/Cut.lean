module

public import RoughRisk.Block.Limit
public import JumpRisk.Oracle.Cut

/-! # Cutting at equal bias

An interval is cut from left to right as soon as the bias is M/n (`cut_equal`). Every bin costs at
most 2M/n. All bins but the last one have the bias M/n, so condition (A) bounds their number. Each
of them has a length of at least 1/(Mn), so there are finitely many. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk

variable {f : ℝ → ℝ} {M a e l r : ℝ} {n : ℕ} (h : BDens f M)
include h

/-- The bound of a density is positive. -/
theorem bound_pos : 0 < M := by
  have h1 := h.mass_le zero_le_one
  rw [h.prim_one, prim_zero] at h1
  linarith

/-- The bias of a short interval is small. -/
theorem bias_short (hlr : l < r) : bias f l r ≤ M^2 * (r-l) := by
  refine (h.bias_le hlr 0).trans ?_
  have h1 := intervalIntegral.integral_mono_on hlr.le (h.sq_int 0 l r)
    (intervalIntegrable_const (c := M^2)) fun x _ => by
      rw [sub_zero]; exact pow_le_pow_left₀ (h.nonneg x) (h.le x) 2
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (r-l)] at h1

/-- The bias is continuous in the right end. -/
theorem bias_cont (hl : a < l) : ContinuousOn (fun t => bias f a t) (Icc l r) := by
  have h1 : Continuous fun t => ∫ x in a..t, (f x - 0)^2 :=
    intervalIntegral.continuous_primitive (fun u v => h.sq_int 0 u v) a
  have h2 : ContinuousOn (fun t => (∫ x in a..t, (f x - 0)^2) -
      ((prim f t - prim f a) - 0*(t-a))^2/(t-a)) (Icc l r) := by
    have := h.cont
    refine h1.continuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
    exact (sub_pos.mpr (hl.trans_le ht.1)).ne'
  refine h2.congr fun t ht => ?_
  simp only [h.sq_dist (hl.trans_le ht.1) 0]
  ring

/-- One bin with bias at most M/n. -/
theorem bias_fit (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hb : bias f l r ≤ M/n) :
    Fits (iidLaw (densLaw f) n) f l r (2*M) := by
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hlr
  obtain ⟨h1, h2⟩ := h.mass_var hn hl hlr.le hr
  have h3 := (integrable_const (bias f l r) (μ := iidLaw (densLaw f) n)).add (h1.div_const (r-l))
  refine ⟨fun _ => {(l,r)}, ae_of_all _ fun _ => Patch.singleton hlr trivial trivial, ?_, ?_⟩
  · simp only [lossOf, Finset.sum_singleton, h.binLoss _ hlr]; exact h3
  simp only [lossOf, Finset.sum_singleton, h.binLoss _ hlr]
  rw [integral_add (integrable_const _) (h1.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  have h4 := h2.trans (div_le_div_of_nonneg_right (h.mass_le hlr.le) hn'.le)
  calc _ ≤ (n:ℝ)*(M/n + M*(r-l)/n/(r-l)) := by gcongr
    _ = _ := by field_simp; ring

/-- **Cutting at equal bias.** S is the family of the bins with the full bias M/n. -/
theorem cut_equal (hn : 0 < n) (he : e ≤ 1) (ha : 0 ≤ a) (hae : a ≤ e) :
    ∃ S : Finset (ℝ × ℝ), (∀ I ∈ S, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ e ∧ M/n ≤ bias f I.1 I.2) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧ len S ≤ e-a ∧
      Fits (iidLaw (densLaw f) n) f a e (2*M*(S.card+1)) := by
  have hM := bound_pos h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set c := 1/(M*n)
  have hc : 0 < c := by positivity
  have hcb : M^2*c = M/n := by simp only [c]; field_simp
  obtain ⟨m, hm⟩ := exists_nat_ge ((e-a)/c)
  rw [div_le_iff₀ hc] at hm
  have stop {a : ℝ} (ha : 0 ≤ a) (hae : a ≤ e) (hb : a < e → bias f a e ≤ M/n) :
      ∃ S : Finset (ℝ × ℝ), (∀ I ∈ S, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ e ∧ M/n ≤ bias f I.1 I.2) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧ len S ≤ e-a ∧
      Fits (iidLaw (densLaw f) n) f a e (2*M*(S.card+1)) := by
    refine ⟨∅, by simp, by simp, by simpa [len] using hae, ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero, zero_add, mul_one]
    rcases hae.eq_or_lt with rfl | hlt
    · exact (fits_empty _ f a).mono (by positivity)
    · exact bias_fit h hn ha hlt he (hb hlt)
  induction m generalizing a with
  | zero =>
    have : a = e := le_antisymm hae (by simpa using hm)
    exact stop ha hae fun hlt => absurd this hlt.ne
  | succ m ih =>
    rcases le_or_gt e (a+c) with h1 | h1
    · refine stop ha hae fun hlt => (bias_short h hlt).trans ?_
      rw [← hcb]; gcongr; linarith
    rcases le_or_gt (bias f a e) (M/n) with h2 | h2
    · exact stop ha hae fun _ => h2
    have h3 : bias f a (a+c) ≤ M/n := by
      refine (bias_short h (by linarith)).trans_eq ?_
      rw [add_sub_cancel_left, hcb]
    obtain ⟨t, ht, hb⟩ := intermediate_value_Icc h1.le (bias_cont h (r := e)
      (by linarith : a < a+c)) ⟨h3, h2.le⟩
    simp only at hb
    have hat : a < t := by linarith [ht.1]
    obtain ⟨S, s1, s2, s3, s4⟩ := ih (ha.trans hat.le) ht.2 (by push_cast at hm; linarith [ht.1])
    have hnot : (a,t) ∉ S := fun hS => (s1 _ hS).1.not_gt hat
    refine ⟨insert (a,t) S, ?_, ?_, ?_, ?_⟩
    · intro I hI
      rcases Finset.mem_insert.mp hI with rfl | hI
      · exact ⟨le_rfl, hat, ht.2, hb.ge⟩
      · obtain ⟨b1, b2⟩ := s1 I hI
        exact ⟨hat.le.trans b1, b2⟩
    · rw [Finset.coe_insert]
      refine s2.insert fun I hI _ => ?_
      exact disjoint_left.mpr fun x hx hy => (hx.2.trans (s1 I hI).1).not_gt hy.1
    · rw [len, Finset.sum_insert hnot]
      rw [len] at s3
      linarith
    · rw [Finset.card_insert_of_notMem hnot]
      refine ((bias_fit h hn ha hat (ht.2.trans he) hb.le).join s4 hat.le ht.2).mono
        (le_of_eq ?_)
      push_cast; ring

end OracleCount.RoughRisk
