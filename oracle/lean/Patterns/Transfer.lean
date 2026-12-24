module
public import Patterns.Value
public import HaarRisk.MeanBound
import Mathlib.Tactic

/-! # Changing the signal and the noise together

The least cost is stable, in mean square of its root, when f' changes little in L² and the noise
difference has a small clock. All bounds use only the least piece η of the menu. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk AlmostSure SharpRisk GeneralPilot

variable {ι : Type*} [Finite ι] {S : ι → Pattern} {η b d m : ℝ} {f g u v : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℝ → Ω → ℝ} {A C H : ℝ → ℝ}

/-- A finite set of bins that contains the bins of all wide trees. -/
theorem exists_pool (S : ι → Pattern) {a : ℝ} (ha : 0 < a) :
    ∃ P : Bins, ∀ T : PTree S, T.Wide a 0 1 → T.bins 0 1 ⊆ P := by
  classical
  have hf := wide_finite S ha zero_lt_one
  exact ⟨hf.toFinset.biUnion (fun T => T.bins 0 1),fun T ht _ he =>
    Finset.mem_biUnion.mpr ⟨T,hf.mem_toFinset.mpr ht,he⟩⟩

/-- Restricting the widths of bins to [η d, b] costs little in mean. The tree may depend on the
noise. -/
theorem Fine.recovery [Nonempty ι] (h : Fine S η) (hd : 0 < d) (hw : η*d ≤ 1) (hdb : d ≤ b)
    (hf : SobolevSignal f g) (m : ℝ) (hx : WindowControl μ X A) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧ (∫ ω, Z ω ∂μ) ≤ 96/(η*b)*(A 1-A 0) ∧
      ∀ ω, ∃ T : PTree S, T.Wide (η*d) 0 1 ∧ T.Narrow b 0 1 ∧
        cost f (fun x => X x ω) m T 0 1 ≤ value S f (fun x => X x ω) m 0 1 +
          (treeEnergy g m d 0 1 + Z ω) := by
  classical
  have hη := h.pos
  have hb := hd.trans_le hdb
  obtain ⟨P,hP⟩ := exists_pool S (mul_pos hη hd)
  obtain ⟨Z,hi,hz,he,hbound⟩ := hx.above P (mul_pos hη hb)
  refine ⟨Z,hi,hz,he,fun ω => ?_⟩
  obtain ⟨V,hV,hv⟩ := h.approx hf (fun x => X x ω) m hd hw
  obtain ⟨U,-,h1,h2,hU⟩ := h.refine (Classical.arbitrary ι) hb
    (mul_le_mul_of_nonneg_left hdb hη.le) le_rfl le_rfl V zero_lt_one hV
  refine ⟨U,h1,h2,(hU (fun x y => m^2 * bias f x y) (fun x y => (X y ω-X x ω)^2/(y-x))
    (fun x t y _ h1 h2 _ => ?_) fun x y _ h _ => div_nonneg (sq_nonneg _) (sub_pos.mpr h).le).trans ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (bias_split_le hf.cont h1 h2) (sq_nonneg m)
  refine (add_le_add hv ?_).trans_eq (add_assoc _ _ _)
  rw [U.fold_bins zero_lt_one,← Finset.sum_filter]
  refine hbound ω _ ((Finset.filter_subset _ _).trans (hP U h1)) (fun e he i hi =>
    U.free.sep e (Finset.mem_filter.mp he).1 i (Finset.mem_filter.mp hi).1) fun e he => ?_
  obtain ⟨he,hw⟩ := Finset.mem_filter.mp he
  obtain ⟨hl,_,hr⟩ := U.proper he
  exact ⟨hl,hr,hw,by linarith⟩

omit [Finite ι] in
private theorem compare (hf : SobolevSignal f g) (hu : SobolevSignal u v)
    {B F : ℝ → ℝ} {z w : ℝ} {T : PTree S} (hw : T.Narrow b 0 1)
    (hc : cost u F m T 0 1 ≤ value S u F m 0 1 + (treeEnergy v m d 0 1 + z))
    (hn : noiseSum (fun x => B x-F x) (T.bins 0 1) ≤ w) :
    √(value S f B m 0 1) - √(value S u F m 0 1) ≤
      √(treeEnergy (fun x => g x-v x) m b 0 1) + √w + √(treeEnergy v m d 0 1 + z) := by
  obtain ⟨V,hV,hb,hF⟩ := T.embed zero_lt_one
  have h1 := Real.sqrt_le_sqrt (value_le f B m T zero_lt_one)
  have h2 := (abs_le.mp (signal_change hf hu B m hV (b := b) (by rw [hb]; exact hw))).2
  have h3 := (noise_change u B F m hV).trans (Real.sqrt_le_sqrt (hb ▸ hn))
  have h4 := (Real.sqrt_le_sqrt hc).trans (root_add_le _ _)
  unfold objective at h2 h3
  simp only [hF] at h2 h3
  unfold cost at h1 h4
  linarith only [h1,h2,h3,h4]

private theorem three_roots {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (√x + √y + √z)^2 ≤ 3*(x+y+z) := by
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hz,
    sq_nonneg (√x-√y),sq_nonneg (√x-√z),sq_nonneg (√y-√z)]

def rootDiff (S : ι → Pattern) (f u : ℝ → ℝ) (X Y : ℝ → Ω → ℝ) (m : ℝ) (ω : Ω) :=
  √(value S f (fun x => X x ω) m 0 1) - √(value S u (fun x => Y x ω) m 0 1)

theorem Fine.transfer [Nonempty ι] [IsProbabilityMeasure μ] (h : Fine S η) (hd : 0 < d)
    (hw : η*d ≤ 1) (hdb : d ≤ b) (hf : SobolevSignal f g) (hu : SobolevSignal u v) (m : ℝ)
    (hx : GaussianClock μ X A) (hy : GaussianClock μ Y C)
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H) :
    Integrable (fun ω => rootDiff S f u X Y m ω^2) μ ∧
    (∫ ω, rootDiff S f u X Y m ω^2 ∂μ) ≤
      3*(treeEnergy (fun x => g x-v x) m b 0 1 + 96/(η*d)*(H 1-H 0) +
        (treeEnergy g m d 0 1 + treeEnergy v m d 0 1 +
          (96/(η*b)*(A 1-A 0) + 96/(η*b)*(C 1-C 0)))) := by
  obtain ⟨P,hp⟩ := exists_pool S (mul_pos h.pos hd)
  obtain ⟨U,iu,pu,eu,ru⟩ := h.recovery hd hw hdb hf m hx.control
  obtain ⟨V,iv,pv,ev,rv⟩ := h.recovery hd hw hdb hu m hy.control
  obtain ⟨W,iw,pw,ew,rw'⟩ := gaussian_maximal_above hxy P (mul_pos h.pos hd)
  let E := treeEnergy (fun x => g x-v x) m b 0 1
  let L := treeEnergy g m d 0 1 + treeEnergy v m d 0 1
  let Z := fun ω => 3*(E + W ω + (L + (U ω + V ω)))
  have iz : Integrable Z μ :=
    (((integrable_const E).add iw).add ((integrable_const L).add (iu.add iv))).const_mul _
  have bound (ω : Ω) : rootDiff S f u X Y m ω^2 ≤ Z ω := by
    have noise (T : PTree S) (ht : T.Wide (η*d) 0 1) :
        noiseSum (fun x => X x ω - Y x ω) (T.bins 0 1) ≤ W ω := by
      refine rw' ω _ (hp T ht) T.free.sep fun e he => ?_
      obtain ⟨hl,_,hr⟩ := T.proper he
      exact ⟨hl,hr,ht e he,by linarith⟩
    have pg : 0 ≤ treeEnergy g m d 0 1 := treeEnergy_nonneg zero_le_one
    have pvv : 0 ≤ treeEnergy v m d 0 1 := treeEnergy_nonneg zero_le_one
    have pe : 0 ≤ E := treeEnergy_nonneg zero_le_one
    have pl : 0 ≤ L + (U ω + V ω) := add_nonneg (add_nonneg pg pvv) (add_nonneg (pu ω) (pv ω))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (three_roots pe (pw ω) pl)
    apply abs_sub_le_iff.mpr
    constructor
    · obtain ⟨T,ht,hw,hc⟩ := rv ω
      refine (compare hf hu hw hc (noise T ht)).trans ?_
      exact add_le_add le_rfl (Real.sqrt_le_sqrt (by unfold L; linarith [pu ω]))
    · obtain ⟨T,ht,hw,hc⟩ := ru ω
      have hn' : noiseSum (fun x => Y x ω - X x ω) (T.bins 0 1) ≤ W ω := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) (noise T ht)
        dsimp only
        ring
      have he : treeEnergy (fun x => v x-g x) m b 0 1 = E := by
        unfold E treeEnergy
        simp_rw [sub_sq_comm (v _) (g _)]
      have h' := compare hu hf hw hc hn'
      rw [he] at h'
      exact h'.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (by unfold L; linarith [pv ω])))
  have im : AEStronglyMeasurable (fun ω => rootDiff S f u X Y m ω^2) μ :=
    (((value_measurable S f m 0 1 hx.measurable).sqrt.sub
      (value_measurable S u m 0 1 hy.measurable).sqrt).pow_const 2).aestronglyMeasurable
  have ii : Integrable (fun ω => rootDiff S f u X Y m ω^2) μ :=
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

private theorem slope_bound (hf : SobolevSignal f g) (hu : SobolevSignal u v)
    (he : slopeEnergy (fun x => g x-v x) ≤ 1) :
    slopeEnergy v ≤ 2*(slopeEnergy g+1) := by
  have hi := hf.sq 0 1
  have hj := (hf.sub hu).sq 0 1
  have h := intervalIntegral.integral_mono_on zero_le_one (hu.sq 0 1)
    ((hi.add hj).const_mul 2) (fun x _ => by
      nlinarith only [sq_nonneg (2*g x-v x)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj] at h
  unfold slopeEnergy at *
  linarith

private theorem clock_bound (hx : GaussianClock μ X A) (hy : GaussianClock μ Y C)
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H)
    (ha : A 1-A 0 ≤ 1/m) (hh : H 1-H 0 ≤ 1/m) : C 1-C 0 ≤ 4/m := by
  have h := integral_mono (hy.integrable_sq 0 1)
    (((hx.integrable_sq 0 1).add (hxy.integrable_sq 0 1)).const_mul 2) (fun ω => by
      dsimp only [Pi.add_apply]
      nlinarith only [sq_nonneg (2*(X 1 ω-X 0 ω)-(Y 1 ω-Y 0 ω))])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (hx.integrable_sq 0 1) (hxy.integrable_sq 0 1),
    hx.second zero_le_one,hy.second zero_le_one,hxy.second zero_le_one] at h
  rw [show (4:ℝ)/m = 4*(1/m) by ring]
  linarith

theorem Fine.rate [Nonempty ι] [IsProbabilityMeasure μ] (h : Fine S η) (h1 : η ≤ 1) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hm : 1 ≤ m)
    (hf : SobolevSignal f g) (hu : SobolevSignal u v)
    (hx : GaussianClock μ X A) (hy : GaussianClock μ Y C)
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H)
    (ha : A 1-A 0 ≤ 1/m) (hh : H 1-H 0 ≤ t^3/m)
    (he : slopeEnergy (fun x => g x-v x) ≤ t^6) :
    Integrable (fun ω => rootDiff S f u X Y m ω^2) μ ∧
    (∫ ω, rootDiff S f u X Y m ω^2 ∂μ) ≤ transferConstant g η * t^2 := by
  have hη := h.pos
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hroot : η*(t/m) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm',one_mul]
    exact (mul_le_of_le_one_right hη.le ht').trans (h1.trans hm)
  have ho : t/m ≤ 1/(m*t^2) := by
    rw [div_le_div_iff₀ hm' (by positivity)]
    have h3 := pow_le_one₀ ht.le ht' (n := 3)
    nlinarith only [mul_le_mul_of_nonneg_left h3 hm'.le]
  have hv := slope_bound hf hu (he.trans (pow_le_one₀ ht.le ht'))
  have hc := clock_bound hx hy hxy ha (hh.trans
    (div_le_div_of_nonneg_right (pow_le_one₀ ht.le ht') hm'.le))
  refine ⟨(h.transfer (div_pos ht hm') hroot ho hf hu m hx hy hxy).1,
    (h.transfer (div_pos ht hm') hroot ho hf hu m hx hy hxy).2.trans ?_⟩
  unfold treeEnergy
  have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ m^2*(1/(m*t^2))^2)
  have h2 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 96/(η*(t/m)))
  have h3 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ m^2*(t/m)^2)
  have h4 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 96/(η*(1/(m*t^2))))
  have h5 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 96/(η*(1/(m*t^2))))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2)
    (add_le_add (add_le_add le_rfl h3) (add_le_add h4 h5))) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold transferConstant slopeEnergy
  field_simp
  ring

def meanCost (μ : Measure Ω) (S : ι → Pattern) (f : ℝ → ℝ) (X : ℝ → Ω → ℝ) (m : ℝ) :=
  ∫ ω, value S f (fun x => X x ω) m 0 1 ∂μ

/-- One tree with bins of width about d bounds the mean cost of a block. -/
theorem Fine.block_mean [Nonempty ι] [IsProbabilityMeasure μ] (h : Fine S η) (hf : SobolevSignal f g)
    (hx : GaussianClock μ X A) (hd : 0 < d) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hw : η*d ≤ r-l) :
    (∫ ω, value S f (fun x => X x ω) m l r ∂μ) ≤ treeEnergy g m d l r + (A r-A l)/(η*d) := by
  obtain ⟨T,-,h1,h2,-⟩ := h.refine (Classical.arbitrary ι) hd le_rfl hl hr .leaf hlr
    (PTree.leaf_wide.mpr hw)
  obtain ⟨V,hv,hb,hF⟩ := T.embed hlr
  obtain ⟨hi,he⟩ := fixed_mean (m := m) (b := d) hf hx hv (mul_pos h.pos hd)
    (by rw [hb]; exact fun e he => ⟨h1 e he,h2 e he⟩)
  exact (integral_mono (value_integrable S f m hlr hx.measurable (hx.integrable_sq l r)) hi
    fun ω => (value_le f (fun x => X x ω) m T hlr).trans_eq (hF _).symm).trans he

theorem Fine.mean_bound [Nonempty ι] [IsProbabilityMeasure μ] (h : Fine S η) (h1 : η ≤ 1)
    (hf : SobolevSignal f g) (hx : GaussianClock μ X A) (ha : A 1-A 0 ≤ 1/m) (hm : 1 ≤ m) :
    meanCost μ S f X m ≤ slopeEnergy g + 1/η := by
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hη := h.pos
  refine (h.block_mean hf hx (d := 1/m) (by positivity) le_rfl zero_lt_one le_rfl ?_).trans
    (add_le_add (le_of_eq ?_) ?_)
  · rw [mul_one_div,sub_zero]
    exact (div_le_one hm').mpr (h1.trans hm)
  · unfold treeEnergy slopeEnergy
    field_simp
  · refine (div_le_div_of_nonneg_right ha (by positivity)).trans_eq ?_
    field_simp

/-- For each density one grid of nodes serves all large scales. -/
theorem nodal_mean [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ] (hf : H1Density f)
    (S : ι → Pattern) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ m : ℝ, 1 ≤ m → ∀ (X Y : ℝ → Ω → ℝ) (A C H : ℝ → ℝ),
      GaussianClock μ X A → GaussianClock μ Y C →
      GaussianClock μ (fun t ω => X t ω - Y t ω) H → A 1 - A 0 ≤ 1/m →
      H 1 - H 0 ≤ (∫ x in (0:ℝ)..1, (√(ext f x)-nodalNoise J f x)^2)/m →
      |meanCost μ S (ext f) X m - meanCost μ S (nodal J f) Y m| ≤ ε := by
  obtain ⟨η,h1,h⟩ := exists_fine S
  have hη := h.pos
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let M := slopeEnergy g + 1/η
  let δ := min 1 (ε/(2*√M+1))
  have hδ : 0 < δ := by unfold δ; positivity
  let K := transferConstant g η
  let t := min 1 (δ/(√K+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have hk : K*t^2 ≤ δ^2 := by
    have h : t*(√K+1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h' : 0 ≤ t*√K := by positivity
    rcases le_total 0 K with hp|hp
    · rw [mul_comm K,← Real.sq_sqrt hp,← mul_pow]
      exact pow_le_pow_left₀ h' (by linarith) 2
    · exact (mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)).trans (sq_nonneg _)
  filter_upwards [(nodal_signal_tendsto hf).eventually (gt_mem_nhds
    (show 0 < t^6 by positivity)), (nodal_noise_tendsto hf).eventually
      (gt_mem_nhds (show 0 < t^3 by positivity))] with J hj hn
  intro m hm X Y A C H hx hy hxy ha hh
  have hm' : 0 < m := zero_lt_one.trans_le hm
  obtain ⟨hi,hr⟩ := h.rate h1 ht ht' hm hf.dens.toSignal (nodal_signal f J)
    hx hy hxy ha (hh.trans (div_le_div_of_nonneg_right hn.le hm'.le)) hj.le
  have hb := (root_mean (value_measurable S (ext f) m 0 1 hx.measurable)
    (value_measurable S (nodal J f) m 0 1 hy.measurable)
    (fun _ => value_nonneg _ _ _ _ zero_lt_one) (fun _ => value_nonneg _ _ _ _ zero_lt_one)
    (value_integrable S (nodal J f) m zero_lt_one hy.measurable (hy.integrable_sq 0 1)) hi).2
  exact unroot (integral_nonneg fun _ => value_nonneg _ _ _ _ zero_lt_one)
    (integral_nonneg fun _ => value_nonneg _ _ _ _ zero_lt_one)
    (h.mean_bound h1 hf.dens.toSignal hx ha hm) he
    (hb.trans ((Real.sqrt_le_sqrt (hr.trans hk)).trans_eq (Real.sqrt_sq hδ.le)))

end OracleCount.Patterns
