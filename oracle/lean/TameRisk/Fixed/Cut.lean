module

public import TameRisk.Interface

/-! # Cutting a block, for bins fixed before the data

`Costs f n a e c`: some partition of [a,e] has a sum of n b_I² + (mean of f on I) of at most c. This sum is
at least n times the mean loss. `cut_block` is Lemma 2 of `oracle/explore/square.md`, with the proof of
`SquareRisk.Block.LDens.cut_block` for one partition that does not depend on the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Fixed
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block

variable {f : ℝ → ℝ} {n N J0 J1 : ℕ} {l r a z e q s t τ ε c d : ℝ}

/-- n times the squared bias of a bin, plus its mean height. -/
def cost (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) : ℝ := n * bias f l r + height f l r

/-- A partition of [a,e] with costs of at most c. -/
def Costs (f : ℝ → ℝ) (n : ℕ) (a e c : ℝ) : Prop :=
  ∃ C : Bins, Patch (fun _ => True) a e C ∧ ∑ I ∈ C, cost f n I.1 I.2 ≤ c

theorem Costs.mono (h : Costs f n a e c) (hcd : c ≤ d) : Costs f n a e d := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, h2.trans hcd⟩

theorem Costs.join (h : Costs f n a s c) (h' : Costs f n s e d) (h1 : a ≤ s) (h2 : s ≤ e) :
    Costs f n a e (c+d) := by
  obtain ⟨C, a1, a2⟩ := h
  obtain ⟨D, b1, b2⟩ := h'
  refine ⟨C ∪ D, a1.append b1 h1 h2, ?_⟩
  rw [Finset.sum_union (a1.disjoint b1)]
  exact add_le_add a2 b2

theorem costs_blocks {c : ℕ → ℝ} (h01 : J0 ≤ J1)
    (h : ∀ J, J0 ≤ J → J < J1 → Costs f n ((J:ℝ)/N) (((J:ℝ)+1)/N) (c J)) :
    Costs f n ((J0:ℝ)/N) ((J1:ℝ)/N) (∑ J ∈ Finset.Ico J0 J1, c J) := by
  induction J1, h01 using Nat.le_induction with
  | base => exact ⟨∅, patch_empty _, by simp⟩
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top hj]
    have h1 := (ih fun J a b => h J a (b.trans j.lt_succ_self)).join (h j hj j.lt_succ_self)
      (by gcongr) (by gcongr; linarith)
    exact_mod_cast h1

variable (h : LDens f)
include h

omit h in
theorem bin_cost (hlr : l < r) : Costs f n l r (n * bias f l r + height f l r) :=
  ⟨{(l,r)}, Patch.singleton hlr trivial trivial, by simp [cost]⟩

/-- A part with half the length of a full bin costs at most 3 times its bias. -/
theorem part_cost (hn : 0 < n) (hτ : 0 < τ) (hg : gap f n τ l r = 0)
    (hz : l ≤ z) (hzq : z < q) (hq : q ≤ r) (hw : r - l ≤ 2*(q-z)) :
    Costs f n z q (3 * (n * bias f l r)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlr := hz.trans_lt (hzq.trans_le hq)
  have h2 : height f l r ≤ n * bias f l r := by
    have e1 : bias f l r = height f l r/n + τ := sub_eq_zero.mp hg
    rw [e1, mul_add, mul_div_cancel₀ _ hn'.ne']
    exact le_add_of_nonneg_right (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (h.bias_part hz hzq hq) hn'.le
  have h4 := h.height_part hz hlr hzq hq hw
  exact (bin_cost hzq).mono (by linarith)

/-- **Cutting into full bins.** All costs are paid by S and by one more full bin L. -/
theorem chain (hn : 0 < n) (hτ : 0 < τ) (he : e ≤ 1) (hz : 0 ≤ z) (hze : z < e)
    (hg : 0 ≤ gap f n τ z e) : ∃ S L, FullBins f n τ z e S ∧ FullBins f n τ z e {L} ∧
      Costs f n z e
        (3 * ∑ I ∈ S, n * bias f I.1 I.2 + 3 * (n * bias f L.1 L.2)) := by
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨m, hm⟩ := exists_nat_ge ((prim (sq f) e - prim (sq f) z)/τ)
  rw [div_le_iff₀ hτ] at hm
  have big {l r : ℝ} (hlr : l < r) (hg : 0 ≤ gap f n τ l r) :
      τ ≤ prim (sq f) r - prim (sq f) l := by
    have h1 := h.bias_le_sq hlr
    have h2 : 0 ≤ height f l r / n := div_nonneg (h.height_nonneg hlr.le) hn'
    unfold Block.gap at hg; linarith
  induction m generalizing z with
  | zero => have := big hze hg; norm_num at hm; linarith
  | succ m ih =>
    obtain ⟨q, hzq, hqe, hq⟩ := h.first_full hτ hze hg
    have f1 := part_cost h hn hτ hq le_rfl hzq le_rfl (by linarith)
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
    have f2 := part_cost h hn hτ hq le_rfl
      (by linarith : z < c) c3 (by linarith)
    have f3 := part_cost h hn hτ ht0 c1
      (by linarith : c < e) le_rfl (by linarith)
    simpa only [Finset.sum_singleton] using f2.join f3 (by linarith) (by linarith)

/-- **Lemma 2.** Cutting a block. -/
theorem cut_block (hn : 0 < n) (ha : 0 ≤ a) (hae : a < e) (he : e ≤ 1) (hε : 0 < ε) :
    ∃ S : Finset (ℝ × ℝ), (∀ I ∈ S, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ e) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧
      Costs f n a e
        (12 * (n:ℝ)^(1/3:ℝ) * rough (sq f) S + 2 * height f a e + ε) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set A := prim (fun x => f x^4) 1
  have hA : 0 ≤ A := by simpa [prim_zero] using h.four_mono zero_le_one
  let R := √(12*n*A/ε) + 1
  have hR : 0 < R := by positivity
  have hRA : n * (A/R^2) ≤ ε/12 := by
    have h1 : 12*n*A/ε ≤ R^2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 12*n*A/ε)
      nlinarith [Real.sqrt_nonneg (12*n*A/ε)]
    rw [div_le_iff₀ hε] at h1
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let s := min ε (ε/(12*n*R))
  have hs : 0 < s := by positivity
  have hRs : n * (R*s) ≤ ε/12 := by
    calc _ ≤ (n:ℝ) * (R * (ε/(12*n*R))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hτ : 0 < s/n := by positivity
  rcases lt_or_ge (gap f n (s/n) a e) 0 with h1 | h1
  · refine ⟨∅, by simp, by simp, (bin_cost hae).mono ?_⟩
    have h2 : bias f a e ≤ height f a e/n + s/n := by unfold Block.gap at h1; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hn'.le
    rw [← add_div, mul_div_cancel₀ _ hn'.ne'] at h3
    have : s ≤ ε := min_le_left _ _
    simp only [rough, Finset.sum_empty, mul_zero]; linarith
  obtain ⟨S, L, hS, hL, hf⟩ := chain h hn hτ he ha hae h1
  have key {S : Finset (ℝ × ℝ)} (hS : FullBins f n (s/n) a e S) :=
    h.full_sum hS ha he hn hR hs.le le_rfl
  have h2 := key hS
  have h3 := key hL
  have h4 : 0 ≤ height f a e := h.height_nonneg hae.le
  rw [mul_add] at h2 h3
  rw [Finset.sum_singleton] at h3
  have ht : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  rcases le_total (rough (sq f) S) (rough (sq f) {L}) with h5 | h5
  · refine ⟨{L}, hL.sub, hL.disj, hf.mono ?_⟩
    have := mul_le_mul_of_nonneg_left h5 ht
    linarith
  · refine ⟨S, hS.sub, hS.disj, hf.mono ?_⟩
    have := mul_le_mul_of_nonneg_left h5 ht
    linarith

end OracleCount.TameRisk.Fixed
