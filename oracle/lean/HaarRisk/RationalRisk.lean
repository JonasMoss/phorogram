module
public import HaarRisk.RationalBase
public import HaarRisk.RationalTree
public import HaarRisk.RationalScale
public import HaarRisk.HighPrice
public import SharpRisk.GridRisk
import Mathlib.Tactic

/-! Compare the samplewise rational dictionary oracle to the free oracle
and to a grid split into dyadic blocks. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk GridGeneral
variable {f : ℝ → ℝ} {D E G K n : ℕ}

def rationalRisk (f : ℝ → ℝ) (n D : ℕ) :=
  ∫ X, dictLoss f X (rationalCuts D) 0 ∂sampleLaw f n

private theorem tree_bdd (f : ℝ → ℝ) (X : Fin n → ℝ) (D : ℕ) :
    BddBelow (range fun T : {T : Tree // T.Valid 0 0 1 ∧ T.Allowed (rationalCuts D) 0 1} =>
      widthScale n^2 * lossOf f X (T.val.bins 0 1)) := by
  refine ⟨0,forall_mem_range.mpr fun T => mul_nonneg (sq_nonneg _) ?_⟩
  exact Finset.sum_nonneg fun e he => SharpRisk.binLossOf_nonneg
    (T.property.1.bins_free.proper e he).2.1.le

theorem rationalRisk_anti (hf : H1Density f) (hn : 0 < n) (h : D ≤ E) :
    rationalRisk f n E ≤ rationalRisk f n D := by
  refine integral_mono (dictLoss_integrable hf _ _ hn) (dictLoss_integrable hf _ _ hn) ?_
  intro X
  have : Nonempty {T : Tree // T.Valid 0 0 1 ∧ T.Allowed (rationalCuts D) 0 1} :=
    ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
  have incl (T : Tree) (l r : ℝ) (ht : T.Allowed (rationalCuts D) l r) :
      T.Allowed (rationalCuts E) l r := by
    induction T generalizing l r with
    | leaf => trivial
    | split t L R ih jh =>
      rw [Tree.Allowed] at ht ⊢
      exact ⟨Finset.image_mono (fun x => l+x*(r-l)) (rational_mono h) ht.1,ih _ _ ht.2.1,jh _ _ ht.2.2⟩
  exact le_ciInf fun T => ciInf_le (tree_bdd f X E) ⟨T.val,T.property.1,incl _ _ _ T.property.2⟩

private theorem scale_square (n : ℕ) : widthScale n^2 = (n:ℝ)^(2/3:ℝ) := by
  unfold widthScale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem rational_lower (hf : H1Density f) (hn : 0 < n) (D : ℕ) :
    (n:ℝ)^(2/3:ℝ) * (∫ X, oracleLoss f X ∂sampleLaw f n) ≤ rationalRisk f n D := by
  obtain ⟨_,_,hi⟩ := oracle_risk hf
  rw [← scale_square,← integral_const_mul]
  refine integral_mono ((hi n hn).1.const_mul _) (dictLoss_integrable hf _ _ hn) ?_
  intro X
  have : Nonempty {T : Tree // T.Valid 0 0 1 ∧ T.Allowed (rationalCuts D) 0 1} :=
    ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
  refine le_ciInf fun T => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (oracleLoss_le _ _ T.property.1.bins_free).trans_eq
    (high_hist_eq hf T.property.1.bins_free X)

private theorem rational_blocks (hf : H1Density f) (hn : 0 < n)
    (hK : 2 ≤ K) (hk : K ≤ D) (hG : ∃ a : ℕ, G = 2^a * K) :
    widthScale n * rationalRisk f n D ≤ blockSum (ext f) G K n := by
  have hK0 : 0 < K := by omega
  have hg : 0 < G := by obtain ⟨a,rfl⟩ := hG; positivity
  have hi (J : ℕ) (hj : J ∈ Finset.range (G/K)) := by
    have hu : J*K+K ≤ G := by
      have := (Nat.mul_le_mul_right K (Finset.mem_range.mp hj)).trans (Nat.div_mul_le_self G K)
      rwa [Nat.succ_mul] at this
    exact cellOpt_integrable hf.dens hn (z := ((J*K:ℕ):ℝ)/G)
      (show 0 < (1:ℝ)/G by positivity) (by positivity) hK0 (pt_grid_mem hg hu).2
  unfold rationalRisk blockSum
  rw [← integral_const_mul,← integral_finsetSum _ hi,hf.law_ext]
  simp only [hf.law_ext] at hi
  refine integral_mono ((dictLoss_integrable hf _ _ hn).const_mul _) (integrable_finsetSum _ hi) ?_
  intro X
  obtain ⟨T,hv,ha,he⟩ := rational_tree (ext f) X hK hk hG
  have hm : 0 ≤ widthScale n := by unfold widthScale; positivity
  refine (mul_le_mul_of_nonneg_left (ciInf_le (tree_bdd f X D) ⟨T,hv,ha⟩) hm).trans ?_
  dsimp only
  rw [← he,← mul_assoc,← pow_succ',scale_cube,← high_hist_eq hf hv.bins_free,
    ← histLoss_ext f X _,hv.bins_free.histLoss_cont X hf.dens.cont]

/-- Finite-sample price of restricting the full grid to rational trees.
The error is uniform over grid and block size. -/
theorem rational_upper (hf : H1Density f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n D K G : ℕ, 2 ≤ K → K ≤ D → (∃ a : ℕ, G = 2^a * K) → G ≤ n →
      rationalRisk f n D ≤ (n:ℝ)^(2/3:ℝ) * (∫ X, gridLoss f X G ∂sampleLaw f n) +
        C * ((G:ℝ)/Real.sqrt K/widthScale n) := by
  obtain ⟨C,hC,h⟩ := grid_mean_ge hf.dens
  refine ⟨C,hC,fun n D K G hK hk hG hGn => ?_⟩
  have hK0 : 0 < K := by omega
  have hg : 0 < G := by obtain ⟨a,rfl⟩ := hG; positivity
  have hn := hg.trans_le hGn
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have hu := h n K G hK0 hg hGn
  rw [hf.law_ext] at hu
  simp only [gridLoss_ext] at hu
  change _ ≤ (n:ℝ) * (∫ X, gridLoss f X G ∂sampleLaw f n) at hu
  rw [← scale_cube n] at hu
  apply le_of_mul_le_mul_left _ hm
  rw [← scale_square,mul_add,← mul_assoc,← pow_succ',
    show widthScale n * (C * ((G:ℝ)/Real.sqrt K/widthScale n)) =
      C * G / Real.sqrt K by field_simp]
  linarith only [hu,rational_blocks hf hn hK hk hG]

/-- Arbitrarily slow divergence suffices. This direction includes the uniform density. -/
theorem rational_sharp (hf : H1Density f) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => rationalRisk f n (d n)) atTop (𝓝 (sharpC * J f)) := by
  obtain ⟨G,K,hsize,hgrid,herr⟩ := rational_scale hd
  obtain ⟨C,_,hC⟩ := rational_upper hf
  have hu := (grid_sharp_risk hf (G := G) hgrid).add (herr.const_mul C)
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (oracle_tendsto hf) hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using rational_lower hf hn (d n)
  · filter_upwards [hsize] with n h using hC n (d n) (K n) (G n) h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Exact expected-risk criterion, including oscillating denominator budgets. -/
theorem rational_sharp_iff (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (d : ℕ → ℕ) :
    Tendsto (fun n => rationalRisk f n (d n)) atTop (𝓝 (sharpC * J f)) ↔
    Tendsto d atTop atTop := by
  refine ⟨fun ht => tendsto_atTop.2 fun D => ?_,rational_sharp hf⟩
  obtain ⟨c,hc,h⟩ := finite_dictionary_gap hf hne
  have hl := (h (rationalFractions D) (rational_interior D)).2
  have he : 0 < c/(((rationalFractions D).card:ℝ)+1)^10/2 := by positivity
  filter_upwards [hl,ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),
    eventually_gt_atTop 0] with n hn hu hn0
  by_contra! hlt
  exact hu.not_ge (hn.trans (rationalRisk_anti hf hn0 hlt.le))

end OracleCount.HaarRisk
