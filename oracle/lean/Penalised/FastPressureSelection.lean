module
public import Penalised.FastScanWinMeas
public import Penalised.FastMarkedBase
import Mathlib.Tactic

/-! Selection from a Borel relation modulo a fixed s-finite measure. Continuous Baire-space coding and countably many measurable prefix choices avoid any regularity assumptions on the sections. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureSelection
open Real MeasureTheory Set Filter Topology MarkedBase
open scoped Classical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

private theorem digit (p : X → ℕ → Prop) (hp : ∀ k, NullMeasurableSet {x | p x k} μ)
    (hex : ∀ᵐ x ∂μ, ∃ k, p x k) : ∃ d : X → ℕ, Measurable d ∧ ∀ᵐ x ∂μ, p x (d x) := by
  let d := fun x => if h : ∃ k, p x k then Nat.find h else 0
  have hm : AEMeasurable d μ := by
    refine aemeasurable_to_countable' fun k => ?_
    have hs : NullMeasurableSet ({x | p x k} ∩ ⋂ j : ℕ, ⋂ (_ : j < k), {x | p x j}ᶜ) μ :=
      (hp k).inter (NullMeasurableSet.iInter fun j =>
        NullMeasurableSet.iInter fun _ => (hp j).compl)
    apply hs.congr
    filter_upwards [hex] with x hx
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,mem_compl_iff,mem_preimage,
      mem_singleton_iff,d,dite_eq_left hx]
    refine ⟨fun h => le_antisymm (Nat.find_min' hx h.1)
      (le_of_not_gt fun hlt => h.2 _ hlt (Nat.find_spec hx)),fun h => ?_⟩
    subst k
    exact ⟨Nat.find_spec hx,fun _ hj => Nat.find_min hx hj⟩
  refine ⟨hm.mk _,hm.measurable_mk,?_⟩
  filter_upwards [hex,hm.ae_eq_mk] with x hx he
  rw [← he,show d x = Nat.find hx from dite_eq_left hx]
  exact Nat.find_spec hx

private abbrev SeqN := ℕ → ℕ

private structure Stage (μ : Measure X) (f : SeqN → X) (n : ℕ) where
  g : X → SeqN
  meas : Measurable g
  possible : ∀ᵐ x ∂μ, ∃ t, f t = x ∧ ∀ i < n, t i = g x i

variable [StandardBorelSpace X] [SFinite μ]

private theorem extend {f : SeqN → X} (hf : Measurable f) {n : ℕ} (a : Stage μ f n) :
    ∃ b : Stage μ f (n+1), ∀ x i, i < n → b.g x i = a.g x i := by
  let p := fun x k => ∃ t, f t = x ∧ (∀ i < n, t i = a.g x i) ∧ t n = k
  have hm (k) : NullMeasurableSet {x | p x k} μ := by
    let S := {q : X × SeqN | f q.2 = q.1 ∧ (∀ i < n, q.2 i = a.g q.1 i) ∧ q.2 n = k}
    have hs : MeasurableSet S := by
      simp only [S,ofPred_and,ofPred_forall]
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
      case refine_3 =>
        exact measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_snd) measurable_const
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply i).comp (a.meas.comp measurable_fst))
    exact ScanWinMeas.projects S hs
  obtain ⟨d,hd,he⟩ := digit p hm (by
    filter_upwards [a.possible] with x hx
    obtain ⟨t,ht,ht'⟩ := hx
    exact ⟨t n,t,ht,ht',rfl⟩)
  let g (x : X) (i : ℕ) := if i = n then d x else a.g x i
  have hg : Measurable g := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = n
    · simpa only [g,ite_eq_left hi] using hd
    simpa only [g,ite_eq_right hi, Function.comp_def] using (measurable_pi_apply i).comp a.meas
  refine ⟨⟨g,hg,?_⟩,fun x i hi => ite_eq_right hi.ne⟩
  filter_upwards [he] with x hx
  obtain ⟨t,ht,hp,hn⟩ := hx
  refine ⟨t,ht,fun i hi => ?_⟩
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hlt
  · simpa only [g,ite_true] using hn
  simpa only [g,ite_eq_right hlt.ne] using hp i hlt


private theorem section_ae [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {f : SeqN → X} (hf : Continuous f) (he : ∀ᵐ x ∂μ, ∃ t, f t = x) :
    ∃ g : X → SeqN, Measurable g ∧ ∀ᵐ x ∂μ, f (g x) = x := by
  let zero : Stage μ f 0 := ⟨fun _ => fun _ => 0,measurable_const,by
    filter_upwards [he] with x hx
    obtain ⟨t,ht⟩ := hx
    exact ⟨t,ht,by simp⟩⟩
  let stages := Nat.rec (motive := Stage μ f) zero
    (fun _ a => (extend hf.measurable a).choose)
  have step (n : ℕ) (x : X) (i : ℕ) (hi : i < n) :
      (stages (n+1)).g x i = (stages n).g x i :=
    (extend hf.measurable (stages n)).choose_spec x i hi
  let g (x : X) (i : ℕ) := (stages (i+1)).g x i
  have fixed (x : X) (i n : ℕ) (hi : i < n) : (stages n).g x i = g x i := by
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (step n x i hn).trans ih
  refine ⟨g,Measurable.of_eval fun i =>
    (measurable_pi_apply i).comp (stages (i+1)).meas,?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => (stages n).possible)] with x hx
  choose t ht ht' using hx
  have hlim : Tendsto t atTop (𝓝 (g x)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    exact ((ht' n i hn).trans (fixed x i n hn)).symm
  have hlim' : Tendsto (f ∘ t) atTop (𝓝 x) := tendsto_const_nhds.congr fun n => (ht n).symm
  exact tendsto_nhds_unique ((hf.tendsto _).comp hlim) hlim'

/-- A measurable choice for almost every input, with no compactness or
closedness condition on the original sections. -/
theorem select [StandardBorelSpace Y] [Nonempty Y] {S : Set (X × Y)}
    (hs : MeasurableSet S) (he : ∀ᵐ x ∂μ, ∃ y, (x,y) ∈ S) :
    ∃ g : X → Y, Measurable g ∧ ∀ᵐ x ∂μ, (x,g x) ∈ S := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  obtain ⟨Z,_,_,a,ha,hsur⟩ := analyticSet_iff_exists_polishSpace_range.mp hs.analyticSet
  cases isEmpty_or_nonempty Z
  · refine ⟨fun _ => Classical.arbitrary Y,measurable_const,?_⟩
    rw [range_eq_empty] at hsur
    filter_upwards [he] with x hx
    simp only [← hsur,mem_empty_iff_false,exists_false] at hx
  obtain ⟨b,hb,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
  let f := a ∘ b
  have hf : Continuous f := ha.comp hb
  have heq : range f = S := (hs.range_comp a).trans hsur
  obtain ⟨g,hg,hg'⟩ := section_ae (μ := μ) hf.fst (by
    filter_upwards [he] with x hx
    obtain ⟨y,hy⟩ := hx
    rw [← heq] at hy
    obtain ⟨t,ht⟩ := hy
    exact ⟨t,congrArg Prod.fst ht⟩)
  refine ⟨fun x => (f (g x)).2,hf.snd.measurable.comp hg,?_⟩
  filter_upwards [hg'] with x hx
  change (f (g x)).1 = x at hx
  rw [← heq]
  exact ⟨g x,Prod.ext hx rfl⟩

end OracleCount.Penalised.Extreme.Fast.PressureSelection
