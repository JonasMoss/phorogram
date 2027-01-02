module
public import Penalised.PeakGrid
import Mathlib.Tactic

/-! Aggregate the disjoint candidate events before truncating paths.
The truncation threshold is then independent of the mesh size. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def band (A : ℝ) : Set Path := {W | ∀ t ∈ Icc (0:ℝ) 12, |W t| ≤ A}

theorem band_meas (A : ℝ) : MeasurableSet (band A) := by
  apply IsClosed.measurableSet
  unfold band
  simp only [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem band_tail {d : ℝ} (hd : 0 < d) :
    ∃ A : ℝ, 0 ≤ A ∧ wiener.real (band A)ᶜ < d := by
  have hm : Monotone (fun n : ℕ => band n) :=
    fun _ _ hij _ hw t ht => (hw t ht).trans (Nat.cast_le.mpr hij)
  have hu : (⋃ n : ℕ, band n) = univ := by
    apply eq_univ_of_forall
    intro W
    obtain ⟨a,ha⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 12)).bddAbove_image
      W.continuous.abs.continuousOn
    obtain ⟨n,hn⟩ := exists_nat_gt a
    exact mem_iUnion.mpr ⟨n,fun t ht => (ha (mem_image_of_mem _ ht)).trans hn.le⟩
  have h := tendsto_measure_iUnion_atTop (μ := wiener) hm
  rw [hu,measure_univ] at h
  have ht := (ENNReal.tendsto_toReal (by simp : (1:ENNReal) ≠ ⊤)).comp h
  rw [ENNReal.toReal_one] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_const_lt (show 1-d < 1 by linarith)).exists
  change 1-d < wiener.real (band n) at hn
  refine ⟨n, Nat.cast_nonneg _, ?_⟩
  rw [measureReal_compl (band_meas _),probReal_univ]
  linarith

theorem bounded_sum {ι : Type} [Fintype ι] {E : ι → Set Path} {c A : ℝ}
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Function.onFun Disjoint E))
    (hc : c ≤ ∑ i, wiener.real (E i)) (ha : wiener.real (band A)ᶜ < c/2) :
    c/2 ≤ ∑ i, wiener.real (E i ∩ band A) := by
  rw [← measureReal_iUnion_fintype hd hm] at hc
  have h' : Pairwise (Function.onFun Disjoint (fun i => E i ∩ band A)) :=
    fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left
  rw [← measureReal_iUnion_fintype h' (fun i => (hm i).inter (band_meas A)),← iUnion_inter]
  have h₁ := measureReal_inter_add_sdiff (μ := wiener) (s := ⋃ i, E i) (band_meas A)
  have h₂ : wiener.real ((⋃ i, E i) \ band A) ≤ wiener.real (band A)ᶜ :=
    measureReal_mono (fun _ hx => hx.2)
  linarith

def mesh (η : ℝ) (n : ℕ) := η / ((n:ℝ)+1)

theorem grid_exists {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/4) :
    ∃ g : ∀ n : ℕ, Fin (n+1) → Clock,
      (∀ n i, |(g n i:ℝ)-6| ≤ 2*η) ∧
      ∀ n, Pairwise (fun i j => mesh η n < |(g n i:ℝ)-g n j|) := by
  let x := fun (n : ℕ) (i : Fin (n+1)) => 6+2*mesh η n*(i.val:ℝ)
  have hb (n) (i : Fin (n+1)) : 6 ≤ x n i ∧ x n i ≤ 6+2*η := by
    unfold x mesh
    have hi : (i.val:ℝ) ≤ n+1 := by exact_mod_cast i.isLt.le
    have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ η / ((n:ℝ)+1) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  refine ⟨fun n i => ⟨x n i,by constructor <;> linarith [(hb n i).1,(hb n i).2]⟩,?_,?_⟩
  · intro n i
    change |x n i-6| ≤ _
    exact abs_le.mpr (by constructor <;> linarith [(hb n i).1,(hb n i).2])
  intro n i j hij
  change mesh η n < |x n i - x n j|
  have hpos : 0 < mesh η n := by unfold mesh; positivity
  have hs (i j : Fin (n+1)) (h : i < j) : mesh η n < x n j - x n i := by
    have hv : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold x
    nlinarith
  rcases lt_or_gt_of_ne hij with h|h
  · rw [abs_sub_comm]; exact (hs i j h).trans_le (le_abs_self _)
  · exact (hs j i h).trans_le (le_abs_self _)

end OracleCount.Penalised.Local
