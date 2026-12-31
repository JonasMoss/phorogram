import StringBins.RateLimit
import Mathlib.Tactic

/-! # The mean number of vertices in the local model

`local_count`: the least concave majorant of w(t) - t², with w a two-sided Brownian motion, has on
average at least 2·4^(1/3) G vertices in an interval of length 1. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare TautString
open OracleCount.Penalised.Local (Path)

/-- The number of points in (0,1) where the path w(t) - t² touches its majorant. -/
def vertices (w : Path) : ℝ≥0∞ := ({x ∈ Ioo (0:ℝ) 1 | Touch w x}.encard : ℝ≥0∞)

/-- The cells [i/n,(i+1)/n) with a vertex are no more than the vertices. -/
theorem cells_le {n : ℕ} (hn : 0 < n) {w : Path} (hw : StringShare.Tame w)
    (hf : ∀ i : ℕ, ¬ Touch w (i/n)) :
    ∑ i ∈ Finset.range n, {w | rgt w 0 < 1/(n:ℝ)}.indicator (1 : Path → ℝ≥0∞) (see (i/n) w) ≤
      vertices w := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S := (Finset.range n).filter fun i : ℕ => rgt (see (i/n) w) 0 < 1/(n:ℝ)
  have e : ∑ i ∈ Finset.range n, {w | rgt w 0 < 1/(n:ℝ)}.indicator (1 : Path → ℝ≥0∞) (see (i/n) w) =
      (S.card : ℝ≥0∞) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [indicator_apply]
  have hm (i : ℕ) (hi : i ∈ S) : (i:ℝ)/n < rgt w (i/n) ∧ rgt w (i/n) < ((i:ℝ)+1)/n := by
    have h1 := (Finset.mem_filter.1 hi).2
    rw [(see_bin hw _).2] at h1
    refine ⟨(line_above hw (hf i)).2.1, ?_⟩
    rw [add_div]; linarith
  have hinj : InjOn (fun i : ℕ => rgt w ((i:ℝ)/n)) S := by
    intro i hi j hj hij
    have a := hm i hi
    have b := hm j hj
    beta_reduce at hij
    rw [hij] at a
    have c1 := (div_lt_div_iff_of_pos_right hn').1 (a.1.trans b.2)
    have c2 := (div_lt_div_iff_of_pos_right hn').1 (b.1.trans a.2)
    have d1 : i < j + 1 := by exact_mod_cast c1
    have d2 : j < i + 1 := by exact_mod_cast c2
    omega
  have hsub : (fun i : ℕ => rgt w ((i:ℝ)/n)) '' S ⊆ {x ∈ Ioo (0:ℝ) 1 | Touch w x} := by
    rintro _ ⟨i, hi, rfl⟩
    have a := hm i hi
    have hin : i < n := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have h1 : ((i:ℝ)+1)/n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hin)
    exact ⟨⟨(by positivity : (0:ℝ) ≤ i/n).trans_lt a.1, a.2.trans_le h1⟩,
      ⟨_, (line_above hw (hf i)).2.2.2.1⟩⟩
  have h2 := encard_le_encard hsub
  rw [hinj.encard_image, encard_coe_eq_coe_finsetCard] at h2
  rw [e, vertices]
  exact_mod_cast h2

/-- **The count in the local model.** The mean number of vertices per unit is at least 2·4^(1/3) G. -/
theorem local_count : ENNReal.ofReal (2*(4^(1/3:ℝ)*tautG)) ≤ ∫⁻ w, vertices w ∂motion := by
  have key (η : ℝ) (hη : 0 < η) :
      ENNReal.ofReal (2*(4^(1/3:ℝ)*tautG) - η) ≤ ∫⁻ w, vertices w ∂motion := by
    have h1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
    obtain ⟨m, hm⟩ := (h1.eventually (vertex_rate hη)).exists
    let n := m + 1
    have hn : (0:ℝ) < n := by positivity
    have hm' : (2*(4^(1/3:ℝ)*tautG) - η)*(1/(n:ℝ)) ≤ motion.real {w | rgt w 0 < 1/(n:ℝ)} := by
      simpa [n] using hm
    have hs : NullMeasurableSet {w | rgt w 0 < 1/(n:ℝ)} motion :=
      nullMeasurableSet_lt rgt_meas aemeasurable_const
    have hc (x : ℝ) : ∫⁻ w, {w | rgt w 0 < 1/(n:ℝ)}.indicator (1 : Path → ℝ≥0∞) (see x w) ∂motion =
        motion {w | rgt w 0 < 1/(n:ℝ)} := by
      have h2 : AEMeasurable ({w | rgt w 0 < 1/(n:ℝ)}.indicator (1 : Path → ℝ≥0∞))
          (motion.map (see x)) := (see_law x).map_eq.symm ▸ aemeasurable_one.indicator₀ hs
      rw [← lintegral_map' h2 (see_meas x).aemeasurable, (see_law x).map_eq, lintegral_indicator_one₀ hs]
    have hle : ∫⁻ w, ∑ i ∈ Finset.range n, {w | rgt w 0 < 1/(n:ℝ)}.indicator (1 : Path → ℝ≥0∞)
        (see ((i:ℝ)/n) w) ∂motion ≤ ∫⁻ w, vertices w ∂motion := by
      refine lintegral_mono_ae ?_
      filter_upwards [motion_tame, ae_all_iff.2 fun i : ℕ => free_at ((i:ℝ)/n)] with w a b
      exact cells_le m.succ_pos a b
    have hcm (i : ℕ) : AEMeasurable (fun w => {w | rgt w 0 < 1/(n:ℝ)}.indicator (1 : Path → ℝ≥0∞)
        (see ((i:ℝ)/n) w)) motion :=
      (aemeasurable_one.indicator₀ hs).comp_quasiMeasurePreserving (see_law _).quasiMeasurePreserving
    rw [lintegral_finsetSum' _ fun i _ => hcm i] at hle
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    refine le_trans ?_ hle
    rw [← ofReal_measureReal, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hm' hn.le
    calc _ = (n:ℝ)*((2*(4^(1/3:ℝ)*tautG) - η)*(1/(n:ℝ))) := by field_simp
      _ ≤ _ := this
  have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (2*(4^(1/3:ℝ)*tautG) - η)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (2*(4^(1/3:ℝ)*tautG)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_sub
      (2*(4^(1/3:ℝ)*tautG))
  exact le_of_tendsto h2 (eventually_mem_nhdsWithin.mono key)

end OracleCount.StringBins
