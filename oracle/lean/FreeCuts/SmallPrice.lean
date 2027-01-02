module

public import FreeCuts.Exists

/-!
# A small price or reward per occupied bin

There is a strictly positive loss gap to every count *not attained* by
a minimizer. This deterministic assertion needs neither uniqueness nor
a separation assumption on the data. The size of the gap is unspecified.
-/

open Set
noncomputable section
@[expose] public section
namespace FreeCuts
variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {s : List Knot}

/-- Closed upper set of losses under any condition on the occupied count. -/
theorem closed_count_losses (hf : IsDensity f) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) (P : ℕ → Prop) :
    IsClosed {v : ℝ | ∃ t, IsPartition X t ∧ P (bins t) ∧ loss f n t ≤ v} := by
  have b1 : below X 1 ≤ n ∧ n ≤ upto X 1 := by
    refine ⟨(below_le_upto X 1).trans (upto_le X 1), le_of_eq ?_⟩
    rw [upto, Finset.filter_true_of_mem fun i _ => (hX i).2]; simp
  have eq : {v : ℝ | ∃ t, IsPartition X t ∧ P (bins t) ∧ loss f n t ≤ v} =
      (fun v : ℝ => (0,v)) ⁻¹' reachWith f X 0 P := by
    ext v
    constructor
    · rintro ⟨t,ht,hp,hl⟩
      obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp ht.first
      exact ⟨le_rfl, u, ⟨ht.chain,ht.last,ht.count⟩, hl, hp⟩
    · rintro ⟨_,u,hu,hl,hp⟩
      exact ⟨(0,0) :: u, ⟨hu.chain,rfl,hu.last,hu.count⟩, hp, hl⟩
  rw [eq]
  exact (closed_reachWith hf hn b1 0 (Nat.zero_le _) P).preimage (by fun_prop)

/-- Every sufficiently good fit has a count attained by some optimum. -/
theorem IsOptimal.count_gap (hs : IsOptimal f X s) (hf : IsDensity f) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, IsPartition X t → loss f n t ≤ loss f n s + δ →
      ∃ u, IsOptimal f X u ∧ bins u = bins t := by
  let P := fun k => ¬ ∃ u, IsOptimal f X u ∧ bins u = k
  have h := (closed_count_losses hf hn hX P).isOpen_compl
  have H : loss f n s ∈ {v : ℝ | ∃ t, IsPartition X t ∧ P (bins t) ∧ loss f n t ≤ v}ᶜ := by
    rintro ⟨t,ht,hp,hl⟩
    exact hp ⟨t,⟨ht,fun w hw => hl.trans (hs.2 w hw)⟩,rfl⟩
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp h _ H
  refine ⟨ε/2, by positivity, ?_⟩
  intro t ht hl
  by_contra hc
  have hb : loss f n s + ε/2 ∈ Metric.ball (loss f n s) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  exact ball hb ⟨t,ht,hc,hl⟩

/-- For every sufficiently small positive price the two supporting lines
are exact. They are attained by unpriced optima of the two extreme counts. -/
theorem IsOptimal.small_price (hs : IsOptimal f X s) (hf : IsDensity f) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 0 < p → p ≤ ε → ∀ t, IsPartition X t →
      loss f n s + p * mMin f X ≤ loss f n t + p * bins t ∧
      loss f n s - p * mMax f X ≤ loss f n t - p * bins t := by
  obtain ⟨δ,hδ,hgap⟩ := hs.count_gap hf hn hX
  have nr : (0 : ℝ) < n := by positivity
  refine ⟨δ/n, by positivity, ?_⟩
  intro p hp he t ht
  by_cases h : loss f n t ≤ loss f n s + δ
  · obtain ⟨u,hu,heq⟩ := hgap t ht h
    rw [← heq]
    have lo : (mMin f X : ℝ) ≤ bins u := by exact_mod_cast hu.mMin_le
    have hi : (bins u : ℝ) ≤ mMax f X := by exact_mod_cast hu.le_mMax
    have l := hs.2 t ht
    constructor <;> linarith [mul_le_mul_of_nonneg_left lo hp.le, mul_le_mul_of_nonneg_left hi hp.le]
  · have lo : (mMin f X : ℝ) ≤ n := by exact_mod_cast hs.mMin_le.trans hs.1.bins_le
    have hi : (bins t : ℝ) ≤ n := by exact_mod_cast ht.bins_le
    have b := (le_div_iff₀ nr).mp he
    have h1 : 0 ≤ p * (bins t : ℝ) := by positivity
    have h2 : 0 ≤ p * (mMax f X : ℝ) := by positivity
    constructor <;> linarith [mul_le_mul_of_nonneg_left lo hp.le, mul_le_mul_of_nonneg_left hi hp.le]

end FreeCuts
