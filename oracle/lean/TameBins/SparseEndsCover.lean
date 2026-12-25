module

public import TameBins.SparseEndsMoment
import Mathlib.Tactic

/-!
# The arms and the bounded part

`exists_cover`: finitely many disjoint arms of index one, finitely many arms with a greater index,
and a set `Q` where `f` is bounded and few bins occur, cover the line. The set `Q` is treated by
compactness: each point has a neighbourhood `U` such that `U ∩ Q` is `Mild`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Ends

variable {f : ℝ → ℝ} {e e' : End} {D Q : Set ℝ} {a : ℝ}

theorem finite_ends (hf : Shape f) : {e : End | e.ρ = 1 ∨ e.z ∈ poles f}.Finite := by
  have h1 : ((insert 0 (poles f)) ×ˢ (({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ))).Finite :=
    (finite_places hf).prod ((toFinite _).prod (toFinite _))
  refine (h1.preimage (f := fun e : End => (e.z, e.σ, e.ρ)) fun e _ e' _ h => ?_).subset ?_
  · simp only [Prod.mk.injEq] at h
    exact End.ext h.1 h.2.1 h.2.2
  · intro e he
    refine ⟨?_, e.dir, e.rho⟩
    rcases he with h | h
    · rcases e.kind with h1 | h1
      · exact .inl h1.2
      · rw [h] at h1; norm_num at h1
    · exact .inr h

/-- Different ends have disjoint neighbourhoods. -/
theorem arms_disjoint (h : e ≠ e') : ∀ᶠ a in atTop, Disjoint (e.arm a) (e'.arm a) := by
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
  have mixed : ∀ e e' : End, e.ρ = 1 → e'.ρ = -1 →
      ∀ᶠ a in atTop, Disjoint (e.arm a) (e'.arm a) := by
    intro e e' h1 h2
    have hz : e.z = 0 := by
      rcases e.kind with h3 | h3
      · exact h3.2
      · rw [h1] at h3; norm_num at h3
    filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (|e'.z| + 1),
      h0.eventually_lt_const one_pos] with a ha ha'
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, h3⟩ := hx'
    have h4 := e.dist_pt u
    have h5 := e'.dist_pt w
    rw [h3] at h5
    rw [hz, sub_zero, h1, one_mul] at h4
    rw [h2, neg_one_mul] at h5
    have h6 := abs_sub_abs_le_abs_sub (e.pt u) e'.z
    have h7 := Real.exp_lt_exp.2 hu
    have h8 := Real.exp_lt_exp.2 (neg_lt_neg hw)
    linarith
  by_cases hs : e.z = e'.z ∧ e.ρ = e'.ρ
  · refine .of_forall fun a => disjoint_left.2 fun x hx hx' => ?_
    have h1 := (e.mem_arm.1 hx).1
    have h2 := (e'.mem_arm.1 hx').1
    rw [← hs.1] at h2
    have h3 : e.σ ≠ e'.σ := fun h3 => h (End.ext hs.1 h3 hs.2)
    rcases e.dir with h4 | h4 <;> rcases e'.dir with h5 | h5 <;> rw [h4, h5] at h3 <;>
      rw [h4] at h1 <;> rw [h5] at h2 <;> first | exact h3 rfl | linarith
  rcases e.kind with h1 | h1 <;> rcases e'.kind with h2 | h2
  · exact (hs ⟨h1.2.trans h2.2.symm, h1.1.trans h2.1.symm⟩).elim
  · exact mixed e e' h1.1 h2
  · exact (mixed e' e h2.1 h1).mono fun a ha => ha.symm
  · have hz : e.z ≠ e'.z := fun h3 => hs ⟨h3, h1.trans h2.symm⟩
    filter_upwards [h0.eventually_lt_const (half_pos (abs_pos.2 (sub_ne_zero.2 hz)))] with a ha
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, h3⟩ := hx'
    have h4 := e.dist_pt u
    have h5 := e'.dist_pt w
    rw [h3] at h5
    rw [h1, neg_one_mul] at h4
    rw [h2, neg_one_mul] at h5
    have h6 := abs_sub_le e.z (e.pt u) e'.z
    rw [abs_sub_comm e.z (e.pt u)] at h6
    have h7 := Real.exp_lt_exp.2 (neg_lt_neg hu)
    have h8 := Real.exp_lt_exp.2 (neg_lt_neg hw)
    linarith

/-- The two sides of a point. -/
def sideOf (z σ : ℝ) (h : σ = 1 ∨ σ = -1) : End := ⟨z, σ, -1, h, .inr rfl⟩

/-- The two ends of the line. -/
def lineEnd (σ : ℝ) (h : σ = 1 ∨ σ = -1) : End := ⟨0, σ, 1, h, .inl ⟨rfl, rfl⟩⟩

/-- **The bounded part**, by compactness. -/
theorem mild_rest (hf : Density f)
    (h : ∀ e : End, ∃ b, Mild D f (e.arm b ∩ Q) ∧ (e.ρ = 1 → ∀ x ∈ e.arm b ∩ Q, f x = 0)) :
    Mild D f Q ∧ ∃ R, ∀ x ∈ Q, x ∉ Icc (-R) R → f x = 0 := by
  obtain ⟨b, -, hb⟩ := h (lineEnd 1 (.inl rfl))
  obtain ⟨b', -, hb'⟩ := h (lineEnd (-1) (.inr rfl))
  set R := max (Real.exp b) (Real.exp b')
  have hR : ∀ x ∈ Q, x ∉ Icc (-R) R → f x = 0 := by
    intro x hx hxR
    rw [mem_Icc, not_and_or, not_le, not_le] at hxR
    rcases hxR with h1 | h1
    · refine hb' rfl x ⟨((lineEnd (-1) (.inr rfl)).mem_arm_top rfl).2 ?_, hx⟩
      have := le_max_right (Real.exp b) (Real.exp b')
      simp only [lineEnd]; linarith
    · refine hb rfl x ⟨((lineEnd 1 (.inl rfl)).mem_arm_top rfl).2 ?_, hx⟩
      have := le_max_left (Real.exp b) (Real.exp b')
      simp only [lineEnd]; linarith
  refine ⟨?_, R, hR⟩
  have h1 : Mild D f (Icc (-R) R ∩ Q) := by
    refine isCompact_Icc.induction_on (p := fun S => Mild D f (S ∩ Q)) ?_ ?_ ?_ ?_
    · exact mild_null (M := 0) hf (by simp) (by simp)
    · exact fun s t hst ht => ht.mono (inter_subset_inter_left _ hst)
    · exact fun s t hs ht => (hs.union ht).mono (union_inter_distrib_right _ _ _).subset
    intro z _
    obtain ⟨c, hc, -⟩ := h (sideOf z 1 (.inl rfl))
    obtain ⟨c', hc', -⟩ := h (sideOf z (-1) (.inr rfl))
    have hz : Mild D f ({z} : Set ℝ) := by
      refine mild_null (M := f z) hf (by simp) ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton z)] with x hx hx' using (hx hx').elim
    refine ⟨{z} ∪ (sideOf z 1 (.inl rfl)).arm c ∪ (sideOf z (-1) (.inr rfl)).arm c',
      mem_nhdsWithin_of_mem_nhds ?_, ((hz.union hc).union hc').mono ?_⟩
    · refine Metric.mem_nhds_iff.2 ⟨min (Real.exp (-c)) (Real.exp (-c')),
        lt_min (Real.exp_pos _) (Real.exp_pos _), fun x hx => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hx
      rcases lt_trichotomy x z with h2 | h2 | h2
      · rw [abs_of_neg (sub_neg.2 h2)] at hx
        refine .inr ((End.mem_arm_zero _ rfl).2 ?_)
        simp only [sideOf]
        constructor <;> linarith [hx.2]
      · exact .inl (.inl h2)
      · rw [abs_of_pos (sub_pos.2 h2)] at hx
        refine .inl (.inr ((End.mem_arm_zero _ rfl).2 ?_))
        simp only [sideOf]
        constructor <;> linarith [hx.1]
    · rintro x ⟨(h2 | h2) | h2, h3⟩
      exacts [.inl (.inl h2), .inl (.inr ⟨h2, h3⟩), .inr ⟨h2, h3⟩]
  have h2 : Mild D f (Q \ Icc (-R) R) := mild_null (M := 0) hf
    (fun x hx => (hR x hx.1 hx.2).le) (.of_forall fun x hx => hR x hx.1 hx.2)
  refine (h1.union h2).mono fun x hx => ?_
  by_cases h3 : x ∈ Icc (-R) R
  exacts [.inl ⟨h3, hx⟩, .inr ⟨hx, h3⟩]

/-- **The cover.** `H` are the ends of index one, `E` the other ends that are not dead. -/
theorem exists_cover (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) :
    ∃ (H E : Finset End) (a : ℝ) (Q : Set ℝ) (R : ℝ),
      (∀ e ∈ H, Arm f e a ∧ Slow (e.psi f) a) ∧ (∀ e ∈ E, Arm f e a ∧ Light (e.psi f) a) ∧
      (∀ e ∈ H, ∀ e' ∈ H, e ≠ e' → Disjoint (e.arm a) (e'.arm a)) ∧
      MeasurableSet Q ∧ Mild D f Q ∧ (∀ x ∈ Q, x ∉ Icc (-R) R → f x = 0) ∧
      ∀ x, x ∈ Q ∨ (∃ e ∈ H, x ∈ e.arm a) ∨ ∃ e ∈ E, x ∈ e.arm a := by
  classical
  set A := (finite_ends hf).toFinset
  have hA : ∀ e, e ∈ A ↔ e.ρ = 1 ∨ e.z ∈ poles f := fun e => (finite_ends hf).mem_toFinset
  set H := A.filter fun e => (∀ᶠ b in atTop, Arm f e b) ∧ ∀ᶠ b in atTop, Slow (e.psi f) b
  set E := A.filter fun e => (∀ᶠ b in atTop, Arm f e b) ∧ ∀ᶠ b in atTop, Light (e.psi f) b
  have h1 : ∀ᶠ b in atTop, ∀ e ∈ H, Arm f e b ∧ Slow (e.psi f) b :=
    (Finset.eventually_all H).2 fun e he => (Finset.mem_filter.1 he).2.1.and
      (Finset.mem_filter.1 he).2.2
  have h2 : ∀ᶠ b in atTop, ∀ e ∈ E, Arm f e b ∧ Light (e.psi f) b :=
    (Finset.eventually_all E).2 fun e he => (Finset.mem_filter.1 he).2.1.and
      (Finset.mem_filter.1 he).2.2
  have h3 : ∀ᶠ b in atTop, ∀ e ∈ H, ∀ e' ∈ H, e ≠ e' → Disjoint (e.arm b) (e'.arm b) :=
    (Finset.eventually_all H).2 fun e _ => (Finset.eventually_all H).2 fun e' _ => by
      by_cases h : e = e'
      · exact .of_forall fun b h' => (h' h).elim
      · exact (arms_disjoint h).mono fun b hb _ => hb
  obtain ⟨a, ha1, ha2, ha3⟩ := (h1.and (h2.and h3)).exists
  set Q := (⋃ e ∈ H ∪ E, e.arm a)ᶜ
  have hQ : MeasurableSet Q := (Finset.measurableSet_biUnion _ fun e _ =>
    (e.isOpen_arm a).measurableSet).compl
  have key : ∀ e : End, ∃ b, Mild D f (e.arm b ∩ Q) ∧
      (e.ρ = 1 → ∀ x ∈ e.arm b ∩ Q, f x = 0) := by
    intro e
    have dead : Dead D f e → ∃ b, Mild D f (e.arm b ∩ Q) ∧
        (e.ρ = 1 → ∀ x ∈ e.arm b ∩ Q, f x = 0) := fun ⟨b, h4, h5⟩ =>
      ⟨b, h4.mono inter_subset_left, fun h x hx => h5 h x hx.1⟩
    by_cases he : e.ρ = 1 ∨ e.z ∈ poles f
    · rcases dead_or_arm hf hl hD he with h4 | ⟨h4, h5⟩
      · exact dead h4
      have h6 : e ∈ H ∪ E := by
        rcases h5 with h5 | h5
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(hA e).2 he, h4, h5⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(hA e).2 he, h4, h5⟩)
      have h7 : e.arm a ∩ Q = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact disjoint_compl_right_iff_subset.2 (subset_biUnion_of_mem (u := fun e => e.arm a) h6)
      refine ⟨a, ?_, fun _ x hx => ?_⟩
      · rw [h7]; exact mild_null (M := 0) hf.density (by simp) (by simp)
      · rw [h7] at hx; exact hx.elim
    · push Not at he
      exact dead (dead_point hf hD (e.rho.resolve_left he.1) he.2)
  obtain ⟨h4, R, h5⟩ := mild_rest hf.density key
  refine ⟨H, E, a, Q, R, ha1, ha2, ha3, hQ, h4, h5, fun x => ?_⟩
  by_cases hx : x ∈ Q
  · exact .inl hx
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (not_not.1 hx)
    exact .inr ((Finset.mem_union.1 he).imp (fun h => ⟨e, h, hxe⟩) fun h => ⟨e, h, hxe⟩)

end TameBins.Sparse.Ends
