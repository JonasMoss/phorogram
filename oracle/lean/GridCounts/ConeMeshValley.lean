module
public import GridCounts.ConeValley
public import GridCounts.ConeBrownianGrid
import Mathlib.Tactic

/-! # Finding a sharp minimum from the near-tie estimate

Lemma 1 of oracle/notes/ratio-one-general.md, step 1. On a fixed tube
about a V, distant mesh sites are too high to break a shallow cone.
Failure of the continuous cone entails a near tie on all fine meshes.
-/

open Set Filter MeasureTheory Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)
variable {f : Path} {l : ℝ} {N M : ℕ}

private theorem mesh_dist {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    |(meshPoint N j).val - (meshPoint N i).val| = (Nat.dist i j : ℝ) / N := by
  rw [meshPoint_val hi, meshPoint_val hj, ← sub_div, abs_div, abs_of_nonneg (show (0:ℝ) ≤ N by positivity)]
  rcases le_total i j with h|h
  · rw [show Nat.dist i j = j-i by unfold Nat.dist; omega, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [show Nat.dist i j = i-j by unfold Nat.dist; omega, Nat.cast_sub h,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private theorem valley_mesh (hv : f ∈ valleyEvent) (hl : l ≤ 1)
    (hM : 0 < M) (hn : N = 128*M) (hb : f ∉ unitBad N M l) :
    ∃ t : unitInterval, ∀ x : unitInterval,
      (∃ j : ℕ, j ≤ N ∧ x.val = j / (N:ℝ)) → f t + l * |(x:ℝ)-t| ≤ f x := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range (N+1))
    (fun j => f (meshPoint N j)) ⟨0,by simp⟩
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hmid : (meshPoint N (64*M)).val = 1/2 := by
    rw [meshPoint_val (by omega), div_eq_iff hp.ne',hn]
    push_cast
    ring
  have h0 := hmin (64*M) (Finset.mem_range.mpr (by omega))
  have h1 := (abs_le.mp (hv (meshPoint N (64*M)))).2
  unfold valley at h1
  rw [hmid,sub_self,abs_zero] at h1
  have hu : f (meshPoint N i) ≤ -511 := by linarith only [h0,h1]
  have hmid' := (abs_le.mp (hv (meshPoint N i))).1
  unfold valley at hmid'
  have hd : |(meshPoint N i).val - 1/2| ≤ 1/512 := by linarith
  have hh := abs_le.mp hd
  rw [meshPoint_val hin] at hh
  have hi₁ : N ≤ 4*i := by
    have ht : 1/4 ≤ (i:ℝ)/N := by linarith only [hh]
    have : (N:ℝ) ≤ 4*i := by linarith only [(le_div_iff₀ hp).mp ht]
    exact_mod_cast this
  have hi₂ : 4*i ≤ 3*N := by
    have ht : (i:ℝ)/N ≤ 3/4 := by linarith only [hh]
    have : 4*(i:ℝ) ≤ 3*N := by linarith only [(div_le_iff₀ hp).mp ht]
    exact_mod_cast this
  refine ⟨meshPoint N i,?_⟩
  rintro x ⟨j,hj,hx⟩
  rw [show x = meshPoint N j from Subtype.ext (hx.trans (meshPoint_val hj).symm)]
  by_cases he : i = j
  · simp [he]
  by_cases hm : Nat.dist i j ≤ M
  · rw [mesh_dist hin hj, show l * ((Nat.dist i j:ℝ) / N) =
        l / N * (Nat.dist i j:ℝ) by ring]
    exact le_of_not_ge fun hbad => hb ⟨i,j,hi₁,hi₂,hj,he,hm,
      fun k hk => hmin k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),hbad⟩
  have hfar : 1/128 ≤ |(meshPoint N j).val - (meshPoint N i).val| := by
    rw [mesh_dist hin hj,le_div_iff₀ hp,hn]
    push_cast
    linarith only [show (M:ℝ) < Nat.dist i j by exact_mod_cast lt_of_not_ge hm]
  have hvj := (abs_le.mp (hv (meshPoint N j))).1
  unfold valley at hvj
  have hh' := abs_sub_le (meshPoint N j).val (1/2) (meshPoint N i).val
  rw [abs_sub_comm (1/2)] at hh'
  linarith only [hu,hfar,hvj,hd,hh',mul_le_mul_of_nonneg_right hl
    (abs_nonneg ((meshPoint N j).val - (meshPoint N i).val))]

theorem valley_eventually_bad (hv : f ∈ valleyEvent) (hl : l ≤ 1) (hn : f ∉ sharp l) :
    ∀ᶠ m : ℕ in atTop, f ∈ unitBad (128*m) m l := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose m hm hb using fun n => h (n+1)
  have hN : Tendsto (fun n => 128*m n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 128*m n by have := hm n; omega) tendsto_id
  exact hn (sharp_of_mesh hN (fun n => valley_mesh hv hl (by have := hm n; omega)
    rfl (hb n)))

/-- Bound the exceptional paths by the increasing union of the events
that every mesh from a given resolution onwards has a near tie. -/
theorem valley_failure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Path} {p : ℝ} (hl : l ≤ 1)
    (h : ∀ m : ℕ, 0 < m → P.real (X ⁻¹' unitBad (128*m) m l) ≤ p) :
    P.real (X ⁻¹' (valleyEvent \ sharp l)) ≤ p := by
  let B := fun n : ℕ => {ω | ∀ m ≥ n, X ω ∈ unitBad (128*m) m l}
  have hm : Monotone B := fun _ _ hn _ hw k hk => hw k (hn.trans hk)
  have hs : X ⁻¹' (valleyEvent \ sharp l) ⊆ ⋃ n, B n :=
    fun _ hw => mem_iUnion.mpr (eventually_atTop.mp (valley_eventually_bad hw.1 hl hw.2))
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) hm)
  refine (measureReal_mono hs).trans (le_of_tendsto hlim ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (measureReal_mono (show B n ⊆ X ⁻¹' unitBad (128*n) n l from
    fun _ hw => hw n le_rfl)).trans (h n hn)

end OracleCount.GridCone
