module
public import HaarRisk.BandRecovery
public import HaarRisk.OracleMeas
public import HaarRisk.SignalChange
public import HaarRisk.NoiseChange
import Mathlib.Tactic

/-! Stability of the unrestricted recursive optimum for two signals on a common
probability space. The noise difference must have the small clock, which is why
one uses the same white noise in both objectives. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {D : ℝ → ℝ → Finset ℝ} {η d b m : ℝ} {f g u v : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℝ → Ω → ℝ}
    {A C H : ℝ → ℝ}

def rootValue (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (X : ℝ → Ω → ℝ)
    (m : ℝ) (ω : Ω) := √(oracleValue D f (fun x => X x ω) m)

private theorem compare_recovery (hf : SobolevSignal f g) (hu : SobolevSignal u v)
    {B F : ℝ → ℝ} {z w : ℝ} {T : Tree} (ht : T ∈ floorTrees D η (η*d) 0 1)
    (hw : ∀ e ∈ T.bins 0 1, e.2-e.1 ≤ b)
    (hc : objective u F m T ≤ oracleValue D u F m + (treeEnergy v m d 0 1 + z))
    (hn : noiseSum (fun x => B x-F x) (T.bins 0 1) ≤ w) :
    √(oracleValue D f B m) - √(oracleValue D u F m) ≤
      √(treeEnergy (fun x => g x-v x) m b 0 1) + √w + √(treeEnergy v m d 0 1 + z) := by
  have h1 := Real.sqrt_le_sqrt (oracle_le f B m ht.1 ht.2.1)
  have h2 := (abs_le.mp (signal_change hf hu B m ht.1 hw)).2
  have h3 := (noise_change u B F m ht.1).trans (Real.sqrt_le_sqrt hn)
  have h4 := (Real.sqrt_le_sqrt hc).trans (root_add_le _ _)
  linarith only [h1,h2,h3,h4]

private theorem three_roots {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (√x + √y + √z)^2 ≤ 3*(x+y+z) := by
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hz,
    sq_nonneg (√x-√y),sq_nonneg (√x-√z),sq_nonneg (√y-√z)]

/-- Uniform L² control of the difference of the root optima. Clock increments
already include the scaling of the noise, usually 1/m in variance. -/
theorem sobolev_transfer [IsProbabilityMeasure μ] (h : BandData D η d b)
    (hf : SobolevSignal f g) (hu : SobolevSignal u v) (m : ℝ)
    (hx : GaussianClock μ X A) (hy : GaussianClock μ Y C)
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H) :
    Integrable (fun ω => (rootValue D f X m ω - rootValue D u Y m ω)^2) μ ∧
    (∫ ω, (rootValue D f X m ω - rootValue D u Y m ω)^2 ∂μ) ≤
      3*(treeEnergy (fun x => g x-v x) m b 0 1 + 96/(η*d)*(H 1-H 0) +
        (treeEnergy g m d 0 1 + treeEnergy v m d 0 1 +
          (96/(η*b)*(A 1-A 0) + 96/(η*b)*(C 1-C 0)))) := by
  obtain ⟨P,hp⟩ := h.pool
  obtain ⟨U,iu,pu,eu,ru⟩ := band_recovery h hf m hx.control
  obtain ⟨V,iv,pv,ev,rv⟩ := band_recovery h hu m hy.control
  obtain ⟨W,iw,pw,ew,rw'⟩ := gaussian_maximal_above hxy P (mul_pos h.pos h.small)
  let E := treeEnergy (fun x => g x-v x) m b 0 1
  let L := treeEnergy g m d 0 1 + treeEnergy v m d 0 1
  let Z := fun ω => 3*(E + W ω + (L + (U ω + V ω)))
  have iz : Integrable Z μ :=
    (((integrable_const E).add iw).add ((integrable_const L).add (iu.add iv))).const_mul _
  have bound (ω : Ω) : (rootValue D f X m ω - rootValue D u Y m ω)^2 ≤ Z ω := by
    have noise (T : Tree) (ht : T ∈ floorTrees D η (η*d) 0 1) :
        noiseSum (fun x => X x ω - Y x ω) (T.bins 0 1) ≤ W ω := by
      refine rw' ω _ (hp T ht) ht.1.bins_free.sep ?_
      intro e he
      obtain ⟨hl,_,hr⟩ := ht.1.bins_free.proper e he
      exact ⟨hl,hr,ht.2.2 e he,by linarith⟩
    have pg : 0 ≤ treeEnergy g m d 0 1 := treeEnergy_nonneg zero_le_one
    have pvv : 0 ≤ treeEnergy v m d 0 1 := treeEnergy_nonneg zero_le_one
    have pe : 0 ≤ E := treeEnergy_nonneg zero_le_one
    have pl : 0 ≤ L + (U ω + V ω) := add_nonneg (add_nonneg pg pvv) (add_nonneg (pu ω) (pv ω))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (three_roots pe (pw ω) pl)
    apply abs_sub_le_iff.mpr
    constructor
    · obtain ⟨T,ht,hw,hc⟩ := rv ω
      refine (compare_recovery hf hu ht hw hc (noise T ht)).trans ?_
      exact add_le_add le_rfl (Real.sqrt_le_sqrt (by unfold L; linarith [pu ω]))
    · obtain ⟨T,ht,hw,hc⟩ := ru ω
      have hn := noise T ht
      have hn' : noiseSum (fun x => Y x ω - X x ω) (T.bins 0 1) ≤ W ω := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hn
        intro e _
        dsimp only
        ring
      have he : treeEnergy (fun x => v x-g x) m b 0 1 = E := by
        unfold E treeEnergy
        simp_rw [sub_sq_comm (v _) (g _)]
      have h' := compare_recovery hu hf ht hw hc hn'
      rw [he] at h'
      exact h'.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (by unfold L; linarith [pv ω])))
  have im := (((oracle_measurable D f m hx.measurable).sqrt.sub
    (oracle_measurable D u m hy.measurable).sqrt).pow_const 2).aestronglyMeasurable (μ := μ)
  have ii : Integrable (fun ω => (rootValue D f X m ω - rootValue D u Y m ω)^2) μ :=
    iz.mono' im (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact bound ω)
  refine ⟨ii,(integral_mono ii iz bound).trans ?_⟩
  unfold Z
  have iuv : Integrable (fun ω => U ω + V ω) μ := iu.add iv
  have ie : Integrable (fun ω => E + W ω) μ := (integrable_const E).add iw
  have il : Integrable (fun ω => L + (U ω + V ω)) μ := (integrable_const L).add iuv
  rw [integral_const_mul,integral_add ie il,
    integral_add (integrable_const E) iw,integral_add (integrable_const L) iuv,
    integral_add iu iv,integral_const,integral_const]
  simp only [probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ew)
    (add_le_add le_rfl (add_le_add eu ev))) (by norm_num)

end OracleCount.HaarRisk
