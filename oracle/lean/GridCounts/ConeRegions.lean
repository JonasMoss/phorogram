module
public import GridCounts.ConeTrial
public import Count.Blocks

/-! # Independence of truncated Poisson trials

For Lemma 1 in oracle/notes/ratio-one-general.md. The only data needed in
each disjoint region are a finite list of counts determining the centred
path inside its trial window. The counts within one region may overlap.
-/

open Set MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Sites outside the window may be retained in S for the later guard test. -/
theorem coarseTrial.congr {S U : Set ℝ} {g : ℕ → ℝ} {L M : ℕ}
    {Y Z : ℝ → ℝ} (ha : coarseTrial S U g L M Y)
    (core : Icc (-256) 257 ⊆ U) (sites : ∀ i ≤ L, g i ∈ S ∩ U)
    (h : EqOn Y Z (S ∩ U)) : coarseTrial S U g L M Z := by
  obtain ⟨hg,i,hl,hr,hs,hm,hfar⟩ := ha
  have he := h (sites i (by omega))
  refine ⟨?_,i,hl,hr,⟨hs.site,hs.centre,he ▸ hs.low,he ▸ hs.high,?_,?_,?_⟩,?_,?_⟩
  · intro r hr hc z hz hu
    have hm : r ∈ Icc (-256) 257 := by
      rcases hc with h₁|h₁ <;> constructor <;> linarith [abs_le.mp h₁]
    rw [← h ⟨hr,core hm⟩, ← h ⟨hz,hu⟩]
    exact hg r hr hc z hz hu
  · intro z hz hb
    have hm : z ∈ Icc (-256) 257 := by
      rcases hb with h|h <;> constructor <;> linarith [h.1,h.2]
    rw [← h ⟨hz,core hm⟩]
    exact hs.buffer z hz hb
  · intro z hz hb
    rw [← h ⟨hz,core hb⟩]
    exact hs.floor z hz hb
  · intro z hz hl hr
    have hm : z ∈ Icc (-256) 257 := ⟨by linarith, by linarith⟩
    rw [← h ⟨hz,core hm⟩]
    exact hs.wall z hz hl hr
  · intro j hj
    rw [← he, ← h (sites j hj)]
    exact hm j hj
  · intro j hj hd
    rw [← he, ← h (sites j hj)]
    exact hfar j hj hd

end OracleCount.GridCone

namespace OracleCount.GridCone.Trial

variable {Ω : Type*} {T : Trial Ω} {a b : Ω}

/-- The local constraints and the entire cone test use sites in the window. -/
structure Inside (T : Trial Ω) : Prop where
  core : Icc (-256) 257 ⊆ T.window
  sites : ∀ i ≤ T.N, T.sites i ∈ T.grid ∩ T.window

namespace Inside
variable (hw : T.Inside) (h : EqOn (T.path a) (T.path b) (T.grid ∩ T.window))
include hw h

/-- Only the differences of the central walk are required. Its origin
does not have to be measurable from the local counts. -/
theorem same_failure (ha : a ∈ T.localFail) : b ∈ T.localFail := by
  rcases ha with hn|⟨i,j,hl,hr,hj,hne,hM,hm,hc⟩
  · exact Or.inl (fun hb => hn (coarseTrial.congr hb hw.core hw.sites h.symm))
  have hi : i ≤ T.N := by omega
  have he (k : ℕ) (hk : k ≤ T.N) : T.walk k a - T.walk i a = T.walk k b - T.walk i b := by
    apply mul_left_cancel₀ T.central.pos.ne'
    rw [← T.central.inc a i hi k hk, ← T.central.inc b i hi k hk,
      h (hw.sites i hi), h (hw.sites k hk)]
  exact Or.inr ⟨i,j,hl,hr,hj,hne,hM,fun k hk => by linarith only [he k hk, hm k hk],
    by linarith only [he j hj, hc]⟩

end Inside

/-- A finite count record in each of several disjoint regions suffices
for the independence hypothesis of the fixed-sample bound. -/
theorem poisson_independent (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ)
    {r k : ℕ} {T : Fin r → Trial Batch} {A : Fin r → Set ℝ} {V : Fin r → Fin k → Set ℝ}
    (hw : ∀ i, (T i).Inside) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hm : ∀ i j, MeasurableSet (V i j)) (hv : ∀ i j, V i j ⊆ A i)
    (h : ∀ i a b, (∀ j, countIn (V i j) a = countIn (V i j) b) →
      EqOn ((T i).path a) ((T i).path b) ((T i).grid ∩ (T i).window)) :
    iIndepSet (fun i => (T i).localFail) (poissonSample P n) := by
  let R := fun i w j => countIn (V i j) w
  let m := fun i => MeasurableSpace.comap (R i) inferInstance
  have hi : iIndep m (poissonSample P n) := independent_regions P n hd hm hv
  have hf (i : Fin r) : MeasurableSet[m i] (T i).localFail := by
    let E := R i '' (T i).localFail
    have hE : MeasurableSet E := (Set.to_countable E).measurableSet
    refine ⟨E,hE,?_⟩
    ext b
    constructor
    · rintro ⟨a,ha,he⟩
      exact (hw i).same_failure (h i a b (congrFun he)) ha
    · exact fun hb => ⟨b,hb,rfl⟩
  apply (iIndepSet_iff _ _).mpr
  intro s F hF
  refine hi.meas_biInter fun i his => ?_
  have hle : MeasurableSpace.generateFrom {(T i).localFail} ≤ m i :=
    MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hf i)
  exact hle _ (hF i his)

end OracleCount.GridCone.Trial
