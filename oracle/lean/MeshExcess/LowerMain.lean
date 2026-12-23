module

public import MeshExcess.LowerMean
public import GridGeneral.BestPhi

/-! # The price of a mesh is at least c/√r

Section 6 of `oracle/notes/wip/mesh-lower.md`. Here the mesh is equally spaced. Partitions into
cells of width δ are partitions into cells of width δ/2 with no knot at an odd point. So
Corollary 10 (`mean_excess`) gives a lower bound for the cost of width δ in terms of width δ/2, and
the cost of width δ/2 is at least the limit constant. The result is `mesh_excess_lower`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk SharpCount.Mesh

/-- The mesh with equal gaps d. -/
def evenMesh (d : ℝ) (l : ℕ) : ℝ := l * d

variable {d : ℝ} {M m : ℕ} {π : Finset ℕ}

theorem evenMesh_gap (d : ℝ) (l : ℕ) : evenMesh d (l+1) - evenMesh d l = d := by
  unfold evenMesh; push_cast; ring

theorem evenMesh_isMesh (hd : 0 < d) : IsMesh (evenMesh d) d :=
  ⟨fun l => by linarith [evenMesh_gap d l], fun l => (evenMesh_gap d l).le⟩

/-- On an equally spaced mesh the costs are those of the model. -/
theorem binCost_even (hd : 0 < d) (g : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    binCost (evenMesh d) (path (evenMesh d) g) i j = modelCost 1 1 d g i j := by
  have e : path (evenMesh d) g j - path (evenMesh d) g i = √d * ∑ l ∈ Finset.Ico i j, g l := by
    simp only [path, evenMesh_gap]
    rw [← Finset.sum_Ico_eq_sub _ h.le, Finset.mul_sum]
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  rw [binCost, e, mul_pow, Real.sq_sqrt hd.le, modelCost, evenMesh, evenMesh]
  field_simp

theorem opt_le_total (hd : 0 < d) (g : ℕ → ℝ) {S : Set ℕ} (hπ : Avoids S M π) :
    opt (modelCost 1 1 d g) M ≤ total (evenMesh d) (path (evenMesh d) g) π 0 M := by
  refine le_trans ?_ (best_le_tot hπ.zero hπ.last (Nat.zero_le M))
  rw [best_zero]
  refine opt_mono fun i j h _ => ?_
  rw [step_onCell _ h, binCost_even hd g h]

/-- Partitions into double cells avoid the odd points. -/
theorem has_double (hd : 0 < d) (g : ℕ → ℝ) {S : Set ℕ} (hS : ∀ k, 2*k ∉ S) (m : ℕ) :
    0 < m → Has (evenMesh d) (path (evenMesh d) g) S 0 (2*m)
      (opt (modelCost 1 1 (2*d) (groupSum 2 g)) m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨i, hi, he⟩ := opt_eq (modelCost 1 1 (2*d) (groupSum 2 g)) hm
    have hb : Has (evenMesh d) (path (evenMesh d) g) S (2*i) (2*m)
        (modelCost 1 1 (2*d) (groupSum 2 g) i m) := by
      refine Has.bin (by omega) (hS i) (hS m) (le_of_eq ?_)
      rw [binCost_even hd g (by omega), modelCost_group 1 1 d two_pos g i m hi]
      norm_cast
    rw [he]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa [opt_zero] using hb
    · exact (ih i hi h0).join (by omega) (by omega) hb

/-- Width 2d against width d. -/
theorem double_excess : ∃ μ > 0, ∃ c > 0, ∀ {d : ℝ} {m K : ℕ}, 0 < d → d ≤ μ → 0 < m →
    20 ≤ K * d → modelRisk 1 1 d (2*m) + c * ((m:ℝ) - 2*K) * (d * √d) ≤ modelRisk 1 1 (2*d) m := by
  obtain ⟨μ, hμ, c, hc, H⟩ := mean_excess
  refine ⟨μ, hμ, c, hc, fun {d m K} hd hdμ hm hK => ?_⟩
  have hmesh : IsMesh (evenMesh d) μ :=
    ⟨(evenMesh_isMesh hd).lt, fun l => ((evenMesh_isMesh hd).gap l).trans hdμ⟩
  let E : Finset ℕ := (Finset.Ico K (m-K)).image fun k => 2*k+1
  have hE : ∀ e ∈ E, IsCentre (evenMesh d) (2*m) e := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
    have k3 : (K:ℝ) ≤ k := Nat.cast_le.2 k1
    have k4 : (k:ℝ) + 1 + K ≤ m := by exact_mod_cast (show k + 1 + K ≤ m by omega)
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · rw [evenMesh_gap, Nat.add_sub_cancel, evenMesh_gap]
    · simp only [evenMesh]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right k3 hd.le]
    · simp only [evenMesh]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right k4 hd.le]
  have h := H hmesh (show 0 < 2*m by omega) hE
  have hS : ∀ k, 2*k ∉ (E : Set ℕ) := fun k hk => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk)
    omega
  have h0 : 0 ∉ (E : Set ℕ) := hS 0
  have card : (m:ℝ) - 2*K ≤ E.card := by
    rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Nat.card_Ico]
    have : m ≤ m - K - K + 2*K := by omega
    have : (m:ℝ) ≤ ((m - K - K : ℕ) : ℝ) + 2*K := by exact_mod_cast this
    linarith
  simp only [evenMesh_gap, Finset.sum_const, nsmul_eq_mul] at h
  have low : modelRisk 1 1 d (2*m) ≤
      ∫ g, leastCost (evenMesh d) (path (evenMesh d) g) ∅ (2*m) ∂gaussLaw := by
    refine integral_mono (modelOpt_integrable 1 1 d _)
      (leastCost_int hmesh (by omega) (notMem_empty _) (notMem_empty _)) fun g => ?_
    exact le_leastCost (avoids_one (notMem_empty _) (notMem_empty _)) fun σ hσ =>
      opt_le_total hd g hσ
  have up : ∫ g, leastCost (evenMesh d) (path (evenMesh d) g) E (2*m) ∂gaussLaw ≤
      modelRisk 1 1 (2*d) m := by
    have hq := groupSum_measurable 2
    have hi := modelOpt_integrable 1 1 (2*d) m
    rw [← gaussLaw_group two_pos] at hi
    have hs : modelRisk 1 1 (2*d) m =
        ∫ g, opt (modelCost 1 1 (2*d) (groupSum 2 g)) m ∂gaussLaw := by
      conv_lhs => rw [modelRisk, ← gaussLaw_group two_pos]
      exact integral_map hq.aemeasurable (modelOpt_measurable 1 1 (2*d) m).aestronglyMeasurable
    rw [hs]
    refine integral_mono (leastCost_int hmesh (by omega) h0 (hS m)) (hi.comp_measurable hq)
      fun g => ?_
    obtain ⟨σ, h1, h2, h3, h4⟩ := has_double hd g hS m hm
    exact (leastCost_le ⟨h1, h2, fun k hk => (h3 k hk).2.1, fun k hk => (h3 k hk).2.2⟩).trans h4
  have hdd : 0 ≤ c * (d * √d) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right card hdd]

/-- The bound for all small widths. -/
theorem small_excess : ∃ μ > 0, ∃ c > 0, ∀ d : ℝ, 0 < d → d ≤ μ →
    c * √d ≤ GridGeneral.gridC 1 1 (2*d) - sharpC := by
  obtain ⟨μ, hμ, c, hc, H⟩ := double_excess
  refine ⟨μ, hμ, c/2, by positivity, fun d hd hdμ => ?_⟩
  have hd2 : 0 < 2*d := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (20/d)
  rw [div_le_iff₀ hd] at hK
  have t1 := GridGeneral.gridC_tendsto 1 zero_le_one hd2
  have t2 : Tendsto (fun m : ℕ => sharpC + c/2 * (1 - 2*K/m) * √d) atTop
      (𝓝 (sharpC + c/2 * (1 - 0) * √d)) :=
    (((tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2*(K:ℝ)))).const_mul
      (c/2)).mul_const _).const_add _
  have h := le_of_tendsto_of_tendsto t2 t1 ?_
  · rw [sub_zero, mul_one] at h; linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h1 := H hd hdμ hm hK
    have h2 := sharpC_mul_le hd (show 0 < 2*m by omega)
    push_cast at h2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((add_le_add_left h2 _).trans h1)
    field_simp

/-- **The lower bound for the price of a mesh.** With cells of width 1/r the best cost per unit
length exceeds the limit constant by at least c/√r. -/
theorem mesh_excess_lower : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
    c/√r ≤ GridGeneral.phi r - SharpRisk.sharpC := by
  obtain ⟨μ, hμ, c, hc, H⟩ := small_excess
  obtain ⟨q, hq⟩ := exists_nat_ge (1/μ + 1)
  have hμ1 : 0 < 1/μ := by positivity
  have hq0 : (0:ℝ) < q := by linarith
  refine ⟨c/√(2*q), by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 := GridGeneral.phi_refine hr0 (k := q) (by exact_mod_cast hq0)
  have h2 := H (1/(2*(q*r))) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ μ * q := by
      have := mul_le_mul_of_nonneg_left hq hμ.le
      rw [mul_add, mul_one_div_cancel hμ.ne'] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hμ.le hq0.le)])
  rw [show 2*(1/(2*(q*r))) = 1/(q*r) by field_simp] at h2
  have h3 : c/√(2*q)/√r = c * √(1/(2*(q*r))) := by
    rw [div_div, ← Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      mul_one_div, mul_assoc]
  rw [h3]
  unfold GridGeneral.phi at h1 ⊢
  linarith

end OracleCount.MeshExcess
