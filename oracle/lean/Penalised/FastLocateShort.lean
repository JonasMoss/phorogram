module
public import Penalised.FastLocateLong
import Mathlib.Tactic

/-! The equality of scaled short risk and weighted short count to first order holds on both sides of the transition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateShort
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong MarkedMean
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}
variable {γ s : ℝ} {D S : Bins}

theorem squeeze {Y : ℕ → ℝ} {B : ℝ} (hb : 0 < B) (he : ∀ ε ∈ Ioc (0:ℝ) 1,
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ i in atTop, |Y i| ≤ ε*B+r i) :
    Tendsto Y atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := min 1 (δ/2/B)
  have hε : ε ∈ Ioc (0:ℝ) 1 := ⟨by unfold ε; positivity,min_le_left ..⟩
  have ht : ε*B ≤ δ/2 := (le_div_iff₀ hb).mp (min_le_right ..)
  obtain ⟨r,hr,h⟩ := he ε hε
  filter_upwards [h,hr.eventually (gt_mem_nhds (half_pos hδ))] with i hi hri
  rw [Real.dist_eq,sub_zero]
  linarith only [ht,hi,hri]

theorem count_le (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T) (p q : ℝ) :
    ∀ᶠ i in atTop, h i*countMean (data f (N i)) (fit i) (h i) (L i) (Icc p q) (fun _ => 1) ≤
      LocateBudget.size f (fit i) (h i) 0 1 := by
  have := P.dens.prob
  filter_upwards [r.reg.pos,r.reg.pos_w,r.obs,r.valid] with i hh hw ho hd
  have hi := MarkedMean.total_int (v := fun _ => 1) (I := Icc p q)
    ho hd hw measurableSet_Icc measurable_const zero_le_one (fun _ _ => by simp) (h i/L i^6)
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hi (LocateCount.integrable ho hd hw 0 1) ?_) hh.le
  filter_upwards [hd] with X hx
  rw [MarkedSum.one,LocateCount.unit hx.1]
  exact Nat.cast_le.mpr (Finset.card_le_card (fun _ he => (mem_bins.mp he).1))

theorem slope (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (hs : 0 < s) (hp : 0 ≤ p) (hq : q ≤ 1) (hst : ShapeSeparation.Steep f p q s) :
    Tendsto (fun i => spread γ f (data f (N i)) (fit i) (h i) (L i) (Icc p q) (Ico p q) (value f γ))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := bounded r P
  have hU := P.pos.trans_le P.ordered
  refine squeeze (by positivity : 0 < (3+U^γ)*C) ?_
  intro ε he
  obtain ⟨u,hu,happ⟩ := MarkedSlope.approximation r.reg P hg r.power r.price hs hp hq hst
    measurableSet_Ico Ioo_subset_Ico_self Ico_subset_Icc_self r.obs r.near he
  have hu' : Tendsto u atTop (𝓝 0) := by
    refine (hu.div_atTop r.reg.level).congr' ?_
    filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
    rw [mul_div_cancel_left₀ _ hi.ne']
  refine ⟨u,hu',?_⟩
  filter_upwards [hb,happ,count_le r P p q,r.reg.pos] with i hi hj hk hh
  rw [abs_of_nonneg (show 0 ≤ spread γ f (data f (N i)) (fit i) (h i) (L i) (Icc p q) (Ico p q) (value f γ)
    from mul_nonneg hh.le (integral_nonneg fun _ => abs_nonneg _)),← mul_assoc ε]
  exact hj.2.trans (add_le_add (mul_le_mul_of_nonneg_left (hk.trans hi)
    (mul_nonneg he.1.le (by positivity))) le_rfl)

theorem loss_int (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T) (hg : 0 ≤ γ) :
    ∀ᶠ i in atTop, ∀ J, MeasurableSet J →
      Integrable (fun X => (N i:ℝ)/L i*loss γ f X (fit i X) (h i/L i^6) J) (data f (N i)) := by
  obtain ⟨_,_,_,hb⟩ := MarkedCrude.polynomial r.reg P.dens P.positive hg
  have := P.dens.prob
  filter_upwards [hb,r.obs,r.valid] with i hi ho hd J hJ
  exact (MarkedCrude.integrable P.dens.cont hg hJ ho hd (fun X E => hi X E _ J)).const_mul _

/-- **The short bins cost their weighted number**, in mean absolute error and for every price of the order L. -/
theorem close (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U) (hg : 0 ≤ γ) :
    Tendsto (fun i => h i*∫ X, |(N i:ℝ)/L i*loss γ (ext f) X (fit i X) (h i/L i^6) univ -
      RawWeight.total true (h i/L i^6) (value (ext f) γ) (fit i X)| ∂data f (N i)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := model hf P
  have re := r.extend hf
  have := hR.dens.prob
  have hd : ∀ n, data f n = data (ext f) n := fun n => by rw [data,data,hf.law_ext]
  simp only [hd]
  let v := value (ext f) γ
  have hw := LocateLong.weight hR hg
  let G := fun (e : ℝ × ℝ) (i : ℕ) => h i*∫ X, |(N i:ℝ)/L i*loss γ (ext f) X (fit i X) (h i/L i^6) (Ico e.1 e.2) -
    RawWeight.total true (h i/L i^6) ((Icc e.1 e.2).indicator v) (fit i X)| ∂data (ext f) (N i)
  have hloc (e) (he : e ∈ D) : Tendsto (G e) atTop (𝓝 0) := by
    obtain ⟨hl,ht,hr⟩ := P.partition.proper _ he
    by_cases hs : e ∈ S
    · obtain ⟨F,s,t,M,β,hs',_,_,_,hpiece⟩ := P.slope _ hs
      have h := slope re hR hg hs' hl hr (fun y hy => ⟨_,hpiece.ext_deriv y hy,by
        rw [← sq_abs (F y)]
        exact pow_le_pow_left₀ hs'.le (hpiece.steep y (Ioo_subset_Icc_self hy)) 2⟩)
      simpa only [G,spread,MarkedSum.total_eq] using h
    have hx := LocateBudget.flat re hR hl hr ht.le (P.flat e he hs)
    have hu := (MarkedFlat.negligible re.reg hR hg re.power re.price hl hr
      (P.flat e he hs) measurableSet_Ico Ico_subset_Icc_self re.obs re.near).2
    have hy : Tendsto (fun i => spread γ (ext f) (data (ext f) (N i)) (fit i) (h i) (L i) (Icc e.1 e.2)
        (Ico e.1 e.2) (fun _ => 0)) atTop (𝓝 0) := by
      refine (hu.div_atTop r.reg.level).congr' ?_
      filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
      rw [mul_div_cancel_left₀ _ hi.ne']
    have ht := hy.add (hx.mul_const (U^γ))
    rw [zero_mul,add_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [r.reg.pos] with i hh
      exact mul_nonneg hh.le (integral_nonneg fun _ => abs_nonneg _)
    filter_upwards [r.reg.pos,r.reg.pos_w,re.obs,re.valid,loss_int re hR hg] with i hh hw' ho hv hi
    have i1 := hi (Ico e.1 e.2) measurableSet_Ico
    have i2 := (hw.ind (measurableSet_Icc (a := e.1) (b := e.2))).int ho hv hw' true (h i/L i^6)
    have i3 := LocateCount.integrable ho hv hw' e.1 e.2
    have hle := integral_mono_ae (i1.sub i2).abs (i1.abs.add (i3.const_mul (U^γ))) (hv.mono fun X hX =>
      (abs_sub _ _).trans (add_le_add le_rfl (LocateJunction.bound hX.1 hw.pos hw.bound true (h i/L i^6) e.1 e.2)))
    simp only [Pi.add_apply,Pi.sub_apply] at hle
    rw [integral_add i1.abs (i3.const_mul _),integral_const_mul] at hle
    simp only [G,spread,LocateBudget.size,MarkedSum.total,Finset.sum_const_zero,sub_zero]
    refine (mul_le_mul_of_nonneg_left hle hh.le).trans_eq ?_
    ring
  have hsum := (tendsto_finsetSum D hloc).add (r.reg.h_zero.mul_const (D.card*U^γ))
  simp only [Finset.sum_const_zero,zero_mul,add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [r.reg.pos] with i hh
    exact mul_nonneg hh.le (integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [r.reg.pos,r.reg.pos_w,re.obs,re.valid,loss_int re hR hg] with i hh hw' ho hv hi
  let d := h i/L i^6
  have ie (e : ℝ × ℝ) : Integrable (fun X => |(N i:ℝ)/L i*loss γ (ext f) X (fit i X) d (Ico e.1 e.2) -
      RawWeight.total true d ((Icc e.1 e.2).indicator v) (fit i X)|) (data (ext f) (N i)) :=
    ((hi _ measurableSet_Ico).sub ((hw.ind measurableSet_Icc).int ho hv hw' true d)).abs
  have hle := integral_mono_ae ((hi _ MeasurableSet.univ).sub (hw.int ho hv hw' true d)).abs
    ((integrable_finsetSum D fun e _ => ie e).add (integrable_const (D.card*U^γ))) (hv.mono fun X hX => by
      simp only [Pi.add_apply,Pi.sub_apply]
      rw [split_loss P.partition hX.1,LocateJunction.decompose P.partition hX.1 true _ (value (ext f) γ),
        Finset.mul_sum,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      refine (abs_sub_le _ (RawWeight.total true d ((Icc e.1 e.2).indicator v) (fit i X)) _).trans
        (add_le_add le_rfl (LocateJunction.edge hX.1 hw.pos hw.bound true d e.1 e.2)))
  simp only [Pi.add_apply,Pi.sub_apply] at hle
  rw [integral_add (integrable_finsetSum D fun e _ => ie e) (integrable_const _),
    integral_finsetSum D fun e _ => ie e,integral_const,probReal_univ,one_smul] at hle
  refine (mul_le_mul_of_nonneg_left hle hh.le).trans_eq ?_
  rw [mul_add,Finset.mul_sum]

theorem limit (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hg : 0 ≤ γ) :
    Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i) -
      LocateRaw.mass true f (fit i) (h i) (L i) (value (ext f) γ)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := model hf P
  have re := r.extend hf
  have hd : ∀ n, data (ext f) n = data f n := fun n => by rw [data,data,hf.law_ext]
  refine squeeze_zero_norm' ?_ (close r hf P hg)
  filter_upwards [r.reg.pos,r.reg.pos_w,r.obs,r.valid,loss_int re hR hg] with i hh hw' ho hv hi
  rw [hd] at hi
  have := hf.prob
  unfold MarkedRisk.risk expected LocateRaw.mass RawTransfer.mean
  simp only [mul_assoc (h i)]
  rw [integral_const_mul,← mul_sub,← integral_sub (hi _ MeasurableSet.univ)
    ((LocateLong.weight hR hg).int ho hv hw' true _),Real.norm_eq_abs,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs ..) hh.le

end OracleCount.Penalised.Extreme.Fast.LocateShort
