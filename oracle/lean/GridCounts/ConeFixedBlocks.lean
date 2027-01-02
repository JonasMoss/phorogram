module
public import GridCounts.ConeBlockGuard
public import GridCounts.ConeSampleCutoff
import Mathlib.Tactic

/-! # The joint miss probability on a fixed sample

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Apply the conditioning
bound once to the entire family of local trials with their remote guards.
Only the smaller, pairwise disjoint regions are used for independence.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {m M : ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]

theorem fixed_blocks_miss (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) :
    ∃ C p K : ℝ, 1 ≤ C ∧ 0 < p ∧ 1 ≤ K ∧
    ∀ {n r : ℕ} {A B R : ℝ} (V : Fin r → SampleBlock A B),
      0 < n → 0 ≤ A → A ≤ B → (densLaw f).real (Ioc A B) ≤ 1/2 → K ≤ R →
      (∀ i, (V i).Eligible n K R) →
      Pairwise (fun i j => Disjoint ((V i).region R) ((V j).region R)) →
      (iidLaw (densLaw f) n).real
        {w | ¬ ∃ i t, ReferenceSpike (V i).grid ((V i).path f n (draw n w)) t} ≤
        C * (exp (-(r:ℝ)*p) + r * (4*exp (-(m/(2*M))*(31+R/2)))) := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hM := (hl 0 h0).trans (hu 0 h0)
  obtain ⟨C,D,hC,hD,ht⟩ := Trial.fixed_miss (densLaw f) (M/m) ((one_le_div hm).mpr hM)
  obtain ⟨p,hp,hp'⟩ := histogram_coarse_probability
  obtain ⟨κ,hκ,hκ',k,hk,hk',hcone⟩ := sample_cutoff hp hD hm
  obtain ⟨J,hJ,hcoarse⟩ := hp' hf hm hl κ hκ hκ'
  let K := max J k
  have hK := hk.trans (le_max_right J k)
  refine ⟨C,p-p/2,K,hC,sub_pos.mpr (half_lt_self hp),hK,?_⟩
  intro n r A B R V hn ha hab hmass hr hv hd
  have hR := (zero_le_one.trans hK).trans hr
  let T := fun i => (V i).trial f n κ R
  have hcount (i) : k ≤ (n:ℝ)*(V i).h*(V i).u :=
    (le_max_right _ _).trans (hv i).many
  have hwalk (i) := hcone (V i).mesh (hcount i) (hl _ (V i).centre)
  have he (i) := (V i).coarse_bound hcoarse hJ (le_max_left _ _) hr (hv i)
  obtain ⟨L,g,hg,hg',hrec⟩ := Trial.common_record (T := T) (n := n)
    (x := fun i => (V i).loc) (c := fun i => (V i).height f n)
    (fun i => (V i).finite) (fun i => rfl) ha hab hmass
    (fun i => by simpa [SampleBlock.loc] using (V i).origin) (fun i => (V i).range_mem)
  refine ht (T := T) (L := L) (g := fun i => (V i).walkSites)
    (c := fun i => (V i).jump f n) hn hg hg' hrec
    (SampleBlock.independent f n V κ hR (fun i => (hv i).left) hd)
    (fun i => (he i).2.2) ?_ (fun _ => rfl) ?_ (fun i => (hwalk i).1)
    (fun i => (hwalk i).2.1) ?_ (fun i => (he i).1) (fun i => (he i).2.1)
    (fun i => (hwalk i).2.2)
  · intro i
    exact (V i).guard_bound hf hm hl hu
      (hk'.trans ((le_max_right _ _).trans (hv i).window_count)) κ hR
  · exact fun i => physical_grid_mono _ (V i).pos (latticeGrid_mono _ (V i).mesh)
  · exact fun i => (V i).spike.empirical_mass hf hm hl hu (V i).pos
      (zero_lt_one.trans_le (hk.trans (hcount i))) (V i).centre (V i).in_support

end OracleCount.GridCone
