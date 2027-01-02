module

public import HaarRisk.KnotFreeBase
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! # Measurability of the block tests

See oracle/notes/knot-stein.md, "Three peaks force a movable cut" and
"Small probability of missing the improvement". Only increments over
the block are used. Quantification over continuous time reduces to a
countable intersection, even for the two closed quiet intervals. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open MeasureTheory Set TopologicalSpace

variable {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ} {a δ : ℝ}

private theorem forall_le_meas (D : Set ℝ) (f : Ω → ℝ → ℝ) (b : ℝ)
    (hc : ∀ ω, Continuous (f ω)) (hm : ∀ t ∈ D, Measurable (fun ω => f ω t)) :
    MeasurableSet {ω | ∀ t ∈ D, f ω t ≤ b} := by
  by_cases h : D.Nonempty
  · let := h.to_subtype
    let x := denseSeq D
    have he : {ω | ∀ t ∈ D, f ω t ≤ b} = ⋂ n, {ω | f ω (x n) ≤ b} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · exact fun hω n => hω _ (x n).property
      · intro hω t ht
        exact (denseRange_denseSeq D).induction_on (p := fun y => f ω y ≤ b) ⟨t,ht⟩
          (isClosed_le ((hc ω).comp continuous_subtypeVal) continuous_const) hω
    rw [he]
    exact MeasurableSet.iInter fun n => measurableSet_le (hm _ (x n).property) measurable_const
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private theorem flat_meas
    (hm : ∀ t ∈ Icc a (a+26*δ), Measurable (fun ω => Y ω t - Y ω a))
    (t : ℝ) (ht : t ∈ Icc a (a+26*δ)) :
    Measurable (fun ω => flat (Y ω) a t) :=
  (hm t ht).sub measurable_const

theorem success_measurable (hd : 0 < δ)
    (hc : ∀ ω, Continuous (Y ω))
    (hm : ∀ t ∈ Icc a (a+26*δ), Measurable (fun ω => Y ω t - Y ω a)) (A : ℝ) :
    MeasurableSet {ω | Success (Y ω) a δ A} := by
  let f := fun ω t => |flat (Y ω) a t|
  have hfc (ω : Ω) : Continuous (f ω) := by
    unfold f flat
    have := hc ω
    fun_prop
  have hfm (t : ℝ) (ht : t ∈ Icc a (a+26*δ)) : Measurable (fun ω => f ω t) := by
    simpa [f, Real.norm_eq_abs] using (flat_meas hm t ht).norm
  let peak := fun (c : ℝ) => {ω | A-1 ≤ flat (Y ω) a c ∧
    ∀ t, δ/16 ≤ |t-c| → |t-c| ≤ 3*δ → f ω t ≤ 1}
  have hp (c : ℝ) (h : Center a δ c) : MeasurableSet (peak c) := by
    have hb : a + 3*δ ≤ c ∧ c + 3*δ ≤ a + 26*δ := by
      rcases h with rfl|rfl|rfl <;> constructor <;> linarith
    have h₁ := measurableSet_le (measurable_const (a := A-1))
      (flat_meas hm c ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    have h₂ := forall_le_meas {t | δ/16 ≤ |t-c| ∧ |t-c| ≤ 3*δ} f 1 hfc
      (fun t ht => hfm t ⟨by linarith [hb.1, (abs_le.mp ht.2).1],
        by linarith [hb.2, (abs_le.mp ht.2).2]⟩)
    simp only [mem_ofPred_eq, and_imp] at h₂
    exact h₁.inter h₂
  have he : {ω | Success (Y ω) a δ A} =
      {ω | ∀ t ∈ Icc a (a+26*δ), f ω t ≤ A+1} ∩
      (peak (a+5*δ) ∩ peak (a+25*δ/2) ∩ peak (a+20*δ)) := by
    ext ω
    constructor
    · intro h
      have h' : Success (Y ω) a δ A := h
      have hk (c : ℝ) (hcc : Center a δ c) : ω ∈ peak c := ⟨h'.peak c hcc, h'.quiet c hcc⟩
      exact ⟨fun t ht => h'.bound t ht.1 ht.2, ⟨hk _ (.inl rfl), hk _ (.inr (.inl rfl))⟩,
        hk _ (.inr (.inr rfl))⟩
    · rintro ⟨hb,⟨⟨hp₁,hq₁⟩,⟨hp₂,hq₂⟩⟩,⟨hp₃,hq₃⟩⟩
      refine ⟨fun t h₁ h₂ => hb t ⟨h₁,h₂⟩, ?_, ?_⟩
      · rintro c (rfl|rfl|rfl) <;> assumption
      · rintro c (rfl|rfl|rfl) <;> assumption
  rw [he]
  exact (forall_le_meas _ _ _ hfc hfm).inter
    (((hp _ (.inl rfl)).inter (hp _ (.inr (.inl rfl)))).inter (hp _ (.inr (.inr rfl))))

theorem missing_measurable (hd : 0 < δ)
    (hc : ∀ ω, Continuous (Y ω))
    (hm : ∀ t ∈ Icc a (a+26*δ), Measurable (fun ω => Y ω t - Y ω a))
    (s : Site a δ) (A ε : ℝ) :
    MeasurableSet {ω | Missing (Y ω) s A ε} := by
  have hl : s.l ∈ Icc a (a+26*δ) := ⟨s.ha, by linarith [s.hl,s.hr,s.hb]⟩
  have hx : s.x ∈ Icc a (a+26*δ) := ⟨by linarith [s.ha,s.hl], by linarith [s.hr,s.hb]⟩
  have hr : s.r ∈ Icc a (a+26*δ) := ⟨by linarith [s.ha,s.hl,s.hr], s.hb⟩
  have hj : Measurable (fun ω => jump (Y ω) s) :=
    (((flat_meas hm _ hx).sub (flat_meas hm _ hl)).div_const _).sub
      (((flat_meas hm _ hr).sub (flat_meas hm _ hx)).div_const _)
  have hj' : Measurable (fun ω => |jump (Y ω) s|) := by
    simpa [Real.norm_eq_abs] using hj.norm
  let g := fun (σ : ℝ) (ω : Ω) (u : ℝ) =>
    σ * (Y ω (s.x+u) - Y ω s.x - ((s.x+u)^2-s.x^2)/2) - (26*δ+2*(A+1)/δ)*u
  let R := fun σ => {ω | ∀ u, 0 ≤ u → u ≤ δ/20 → g σ ω u ≤ Real.sqrt ε/2}
  have hg (σ : ℝ) : MeasurableSet (R σ) := by
    have hgc (ω : Ω) : Continuous (g σ ω) := by
      unfold g
      have := hc ω
      fun_prop
    have hgm (u : ℝ) (hu : u ∈ Icc (0:ℝ) (δ/20)) : Measurable (fun ω => g σ ω u) := by
      have hxu : s.x+u ∈ Icc a (a+26*δ) :=
        ⟨by linarith [hx.1,hu.1], by linarith [s.hb,s.hr,hu.2]⟩
      have he : (fun ω => Y ω (s.x+u) - Y ω s.x) =
          fun ω => (Y ω (s.x+u) - Y ω a) - (Y ω s.x - Y ω a) := by
        funext ω; ring
      have hf : Measurable (fun ω => Y ω (s.x+u) - Y ω s.x) := he ▸ (hm _ hxu).sub (hm _ hx)
      exact (measurable_const.mul (hf.sub measurable_const)).sub measurable_const
    simpa only [R, mem_Icc, and_imp] using forall_le_meas _ _ (Real.sqrt ε/2) hgc hgm
  have he : {ω | Missing (Y ω) s A ε} =
      {ω | |jump (Y ω) s| < Real.sqrt ε} ∪ (R 1 ∪ R (-1)) := by
    ext ω
    simp only [Missing, mem_ofPred_eq, mem_union, R, g]
    apply or_congr_right
    constructor
    · rintro ⟨σ,rfl|rfl,h⟩
      · exact .inl h
      · exact .inr h
    · rintro (h|h)
      · exact ⟨1,.inl rfl,h⟩
      · exact ⟨-1,.inr rfl,h⟩
  rw [he]
  exact (measurableSet_lt hj' measurable_const).union ((hg _).union (hg _))

end OracleCount.Knot.Free
