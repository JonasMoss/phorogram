module

public import SquareRisk.Block.Full

/-! # Cutting a block (Lemma 2)

From the left end z, the first bin [z,q] is full. If the rest [q,e] is not full, then there is a full
bin [t,e] with z ≤ t < q, and [z,e] is cut at one point of [t,q], such that each part has at least
half the length of [z,q] or of [t,e]. Otherwise go on from q. So all costs are bounded by those of
disjoint full bins and of one more full bin (`chain`). `cut_fits` is Lemma 2. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {n : ℕ} {l r a z e q t τ ε : ℝ}

/-- A finite family of disjoint full bins in [a,e]. -/
structure FullBins (f : ℝ → ℝ) (n : ℕ) (τ a e : ℝ) (S : Finset (ℝ × ℝ)) : Prop where
  sub : ∀ I ∈ S, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ e
  disj : (S : Set (ℝ × ℝ)).PairwiseDisjoint fun I => Ioc I.1 I.2
  full : ∀ I ∈ S, gap f n τ I.1 I.2 = 0

theorem full_single (hlr : l < r) (hg : gap f n τ l r = 0) : FullBins f n τ l r {(l,r)} :=
  ⟨by simpa using hlr, by simp, by simpa using hg⟩

theorem FullBins.mono {S : Finset (ℝ × ℝ)} (hS : FullBins f n τ l r S) (hl : z ≤ l) (hr : r ≤ e) :
    FullBins f n τ z e S :=
  ⟨fun I hI => ⟨hl.trans (hS.sub I hI).1, (hS.sub I hI).2.1, (hS.sub I hI).2.2.trans hr⟩,
    hS.disj, hS.full⟩

theorem FullBins.cons {S : Finset (ℝ × ℝ)} (hS : FullBins f n τ q e S) (hzq : z < q) (hqe : q ≤ e)
    (hg : gap f n τ z q = 0) : (z,q) ∉ S ∧ FullBins f n τ z e (insert (z,q) S) := by
  refine ⟨fun h => (hS.sub _ h).1.not_gt hzq, fun I hI => ?_, ?_, fun I hI => ?_⟩
  · rcases Finset.mem_insert.mp hI with rfl | hI
    · exact ⟨le_rfl, hzq, hqe⟩
    · exact ⟨hzq.le.trans (hS.sub I hI).1, (hS.sub I hI).2⟩
  · rw [Finset.coe_insert]
    exact hS.disj.insert fun I hI _ =>
      disjoint_left.mpr fun x hx hy => (hx.2.trans (hS.sub I hI).1).not_gt hy.1
  · rcases Finset.mem_insert.mp hI with rfl | hI
    exacts [hg, hS.full I hI]

namespace LDens
variable (h : LDens f)
include h

theorem gap_right (hl : z < l) : ContinuousOn (fun x => gap f n τ z x) (Icc l r) := by
  have h1 := h.sq_cont
  have h2 := h.cont
  have h3 : ContinuousOn (fun x => height f z x) (Icc l r) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (sub_pos.mpr (hl.trans_le hx.1)).ne'
  have h4 : ContinuousOn (fun x => (prim (sq f) x - prim (sq f) z) - height f z x ^ 2 * (x - z) -
      (height f z x / n + τ)) (Icc l r) := by fun_prop
  exact h4.congr fun x hx => by simp only [gap, h.bias_eq (hl.trans_le hx.1)]

theorem gap_left (hr : r < e) : ContinuousOn (fun x => gap f n τ x e) (Icc l r) := by
  have h1 := h.sq_cont
  have h2 := h.cont
  have h3 : ContinuousOn (fun x => height f x e) (Icc l r) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (sub_pos.mpr (hx.2.trans_lt hr)).ne'
  have h4 : ContinuousOn (fun x => (prim (sq f) e - prim (sq f) x) - height f x e ^ 2 * (e - x) -
      (height f x e / n + τ)) (Icc l r) := by fun_prop
  exact h4.congr fun x hx => by simp only [gap, h.bias_eq (hx.2.trans_lt hr)]

/-- The first full bin from the left. -/
theorem first_full (hτ : 0 < τ) (hze : z < e) (hg : 0 ≤ gap f n τ z e) :
    ∃ q, z < q ∧ q ≤ e ∧ gap f n τ z q = 0 := by
  have h1 : ∀ᶠ x in 𝓝[>] z, prim (sq f) x < prim (sq f) z + τ :=
    mem_nhdsWithin_of_mem_nhds (h.sq_cont.continuousAt.eventually_lt continuousAt_const
      (lt_add_of_pos_right _ hτ))
  obtain ⟨x, h2, hzx, hxe⟩ := (h1.and (Ioo_mem_nhdsGT hze)).exists
  have h3 : gap f n τ z x ≤ 0 := by
    have := h.bias_le_sq hzx
    have : 0 ≤ height f z x / n := div_nonneg (h.height_nonneg hzx.le) (Nat.cast_nonneg n)
    unfold gap; linarith
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc hxe.le (h.gap_right (n := n) (τ := τ) hzx)
    ⟨h3, hg⟩
  exact ⟨q, hzx.trans_le hq.1, hq.2, hq0⟩

/-- A part with half the length of a full bin costs at most 3 times its bias. -/
theorem part_fit (hn : 0 < n) (hτ : 0 < τ) (h0 : 0 ≤ z) (h1 : q ≤ 1) (hg : gap f n τ l r = 0)
    (hz : l ≤ z) (hzq : z < q) (hq : q ≤ r) (hw : r - l ≤ 2*(q-z)) :
    Fits (iidLaw (densLaw f) n) f z q (3 * (n * bias f l r)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlr := hz.trans_lt (hzq.trans_le hq)
  have h2 : height f l r ≤ n * bias f l r := by
    have e1 : bias f l r = height f l r/n + τ := sub_eq_zero.mp hg
    rw [e1, mul_add, mul_div_cancel₀ _ hn'.ne']
    exact le_add_of_nonneg_right (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (h.bias_part hz hzq hq) hn'.le
  have h4 := h.height_part hz hlr hzq hq hw
  exact (h.bin_fit hn h0 hzq h1).mono (by linarith)

/-- **Cutting into full bins.** All costs are paid by S and by one more full bin L. -/
theorem chain (hn : 0 < n) (hτ : 0 < τ) (he : e ≤ 1) (hz : 0 ≤ z) (hze : z < e)
    (hg : 0 ≤ gap f n τ z e) : ∃ S L, FullBins f n τ z e S ∧ FullBins f n τ z e {L} ∧
      Fits (iidLaw (densLaw f) n) f z e
        (3 * ∑ I ∈ S, n * bias f I.1 I.2 + 3 * (n * bias f L.1 L.2)) := by
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨m, hm⟩ := exists_nat_ge ((prim (sq f) e - prim (sq f) z)/τ)
  rw [div_le_iff₀ hτ] at hm
  have big {l r : ℝ} (hlr : l < r) (hg : 0 ≤ gap f n τ l r) :
      τ ≤ prim (sq f) r - prim (sq f) l := by
    have h1 := h.bias_le_sq hlr
    have h2 : 0 ≤ height f l r / n := div_nonneg (h.height_nonneg hlr.le) hn'
    unfold gap at hg; linarith
  induction m generalizing z with
  | zero => have := big hze hg; norm_num at hm; linarith
  | succ m ih =>
    obtain ⟨q, hzq, hqe, hq⟩ := h.first_full hτ hze hg
    have f1 := h.part_fit hn hτ hz (hqe.trans he) hq le_rfl hzq le_rfl (by linarith)
    rcases hqe.eq_or_lt with rfl | hqe
    · refine ⟨{(z,q)}, (z,q), full_single hzq hq, full_single hzq hq, f1.mono ?_⟩
      have := mul_nonneg hn' (bias_nonneg (f := f) hzq.le)
      simp only [Finset.sum_singleton]; linarith
    rcases le_or_gt 0 (gap f n τ q e) with h1 | h1
    · obtain ⟨S, L, hS, hL, hf⟩ := ih (hz.trans hzq.le) hqe h1 (by
        have := big hzq hq.ge; push_cast at hm; linarith)
      obtain ⟨g1, g2⟩ := hS.cons hzq hqe.le hq
      refine ⟨_, L, g2, hL.mono hzq.le le_rfl, (f1.join hf hzq.le hqe.le).mono ?_⟩
      rw [Finset.sum_insert g1]; linarith
    -- the rest is not full: cut [z,e] at one point of [t,q]
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hzq.le (h.gap_left (n := n) (τ := τ) hqe)
      ⟨h1.le, hg⟩
    have hte : t < e := ht.2.trans_lt hqe
    refine ⟨{(z,q)}, (t,e), (full_single hzq hq).mono le_rfl hqe.le,
      (full_single hte ht0).mono ht.1 le_rfl, ?_⟩
    set c := max t ((z+q)/2)
    have c1 : t ≤ c := le_max_left _ _
    have c2 : (z+q)/2 ≤ c := le_max_right _ _
    have c3 : c ≤ q := max_le ht.2 (by linarith)
    have c4 : c ≤ (t+e)/2 := max_le (by linarith) (by linarith [ht.1])
    have f2 := h.part_fit hn hτ hz (c3.trans (hqe.le.trans he)) hq le_rfl
      (by linarith : z < c) c3 (by linarith)
    have f3 := h.part_fit hn hτ (by linarith [ht.1] : 0 ≤ c) he ht0 c1
      (by linarith : c < e) le_rfl (by linarith)
    simpa only [Finset.sum_singleton] using f2.join f3 (by linarith) (by linarith)

end LDens
end OracleCount.SquareRisk.Block
