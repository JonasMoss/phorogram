module
public import Penalised.FastTransition
import Mathlib.Tactic

/-! Transfer to the realised divergence at the fitting power, including squared error. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {γ M K a A d L w r : ℝ} {n : ℕ} {X : Fin n → ℝ} {D : Bins}

/-- The binwise integral of the Bregman loss, with the truth first.
At power zero the real-valued expression represents twice forward KL
when all fitted heights are strictly positive. -/
def realized (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) :=
  ∑ e ∈ D, ∫ t in e.1..e.2, Bias.residual (Bias.phi γ) (Bias.psi γ)
    (f t) (sampleHeight X e.1 e.2)

theorem realized_one (hf : Continuous f) (hD : FreePartition D) (X : Fin n → ℝ) :
    realized 1 f X D = histLoss f X D := by
  have he (x y : ℝ) : Bias.residual (Bias.phi 1) (Bias.psi 1) x y = (x-y)^2 := by
    norm_num [Bias.residual,Bias.phi,Bias.psi,show (1:ℝ)+1 = (2:ℝ) by norm_num]
    ring
  rw [hD.histLoss_cont X hf]
  unfold realized lossOf binLossOf
  simp_rw [he]

private theorem reverse_bound {x y : ℝ} (hg : 0 ≤ γ) (hy : 0 < y)
    (hk : 0 ≤ K) (hp : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^(γ-1)-1| ≤ K*|t-1|)
    (hx : |x/y-1| ≤ 1/2) :
    0 ≤ Bias.residual (Bias.phi γ) (Bias.psi γ) y x ∧
    Bias.residual (Bias.phi γ) (Bias.psi γ) y x ≤ (1+K)*y^(γ-1)*(x-y)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hx' : 0 < x := by
    have hpos : 0 < x/y := by linarith
    rwa [lt_div_iff₀ hy,zero_mul] at hpos
  constructor
  · simpa using Bias.curvature hg hy hx' (k := 0)
      (fun z hz => rpow_nonneg ((lt_min hy hx').trans_le hz.1).le _)
  rw [sub_sq_comm x y]
  apply Bias.upper_curvature hg hy hx'
  intro z hz
  rw [uIcc_comm] at hz
  have ht : |z/y-1| ≤ 1/2 := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hy,div_le_iff₀ hy]
    rw [le_sub_iff_add_le,le_div_iff₀ hy] at hl
    rw [sub_le_iff_le_add,div_le_iff₀ hy] at hu
    exact ⟨(le_min hl (by linarith)).trans hz.1,hz.2.trans (max_le hu (by linarith))⟩
  have h := (abs_le.mp ((hp _ ht).trans (mul_le_mul_of_nonneg_left ht hk))).2
  rw [div_rpow ((lt_min hx' hy).trans_le hz.1).le hy.le,sub_le_iff_le_add,
    div_le_iff₀ (rpow_pos_of_pos hy _)] at h
  linarith only [h,mul_nonneg hk (rpow_nonneg hy.le (γ-1))]

theorem realized_bound (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hn : 2 ≤ n) (hg : 0 ≤ γ) (hk : 0 ≤ K)
    (hp : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^(γ-1)-1| ≤ K*|t-1|)
    (hr : r ≤ 1/2) (hx : Relative f X w r) (hD : Valid w D)
    (hd : 0 < d) (hl : 0 < L) (hn' : (n:ℝ) = d^3*L) :
    (∀ e ∈ D, 0 < sampleHeight X e.1 e.2) ∧
    Bias.scaledBias f γ d D ≤ d^2*realized γ f X D ∧
    d^2*realized γ f X D ≤ Bias.scaledBias f γ d D + (1+K)*fluctuation γ f X d L D := by
  let loss := fun e : ℝ × ℝ => ∫ t in e.1..e.2, Bias.residual (Bias.phi γ) (Bias.psi γ)
    (f t) (sampleHeight X e.1 e.2)
  let F := Bias.gap f (Bias.phi γ)
  let Z := fun e : ℝ × ℝ => powerWeight f γ e * score (densLaw f) (Ico e.1 e.2) X ^ 2
  have pt (e) (he : e ∈ D) : 0 < sampleHeight X e.1 e.2 ∧ F e ≤ loss e ∧
      d^2*loss e ≤ d^2*F e + (1+K)*Z e/(d*L) := by
    obtain ⟨hl',hlr,hu⟩ := hD.1.proper e he
    let y := Bias.avg f e
    let x := sampleHeight X e.1 e.2
    have hw := sub_pos.mpr hlr
    have hm := (mul_pos ha hw).trans_le (hs _ _ hl' hlr.le hu).1
    have hy : 0 < y := div_pos hm hw
    have heq : sampleMass X e.1 e.2 / (prim f e.2-prim f e.1) = x/y := by
      unfold x y Bias.avg sampleHeight
      field_simp
    have hrel := (hx e.1 e.2 hl' hu (hD.2 e he)).trans hr
    rw [heq] at hrel
    have hpos : 0 < x/y := by linarith [(abs_le.mp hrel).1]
    rw [lt_div_iff₀ hy,zero_mul] at hpos
    have hz := relative_sq hf hn ha hs X hl' hu hlr
    rw [heq,mass_eq hf hn hl' hlr.le hu,show prim f e.2 - prim f e.1 = (e.2-e.1)*y from
      (mul_div_cancel₀ _ hw.ne').symm] at hz
    have hZ : Z e = n*(e.2-e.1)*(y^(γ-1)*(x-y)^2) := by
      change y^γ * _ = _
      rw [← hz,rpow_sub hy,rpow_one]
      field_simp
    have he' : loss e = F e + (e.2-e.1)*Bias.residual (Bias.phi γ) (Bias.psi γ) y x :=
      Bias.decomposition hf.cont ((Bias.phi_cont hg).comp hf.cont) (hD.1.proper e he) _ _
    obtain ⟨h1,h2⟩ := reverse_bound hg hy hk hp hrel
    rw [he',hZ,hn']
    refine ⟨hpos,le_add_of_nonneg_right (mul_nonneg hw.le h1),?_⟩
    rw [mul_add]
    apply add_le_add le_rfl
    rw [le_div_iff₀ (by positivity : 0 < d*L)]
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ d^3*L*(e.2-e.1) by positivity)]
  refine ⟨fun e he => (pt e he).1,mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun e he => (pt e he).2.1) (sq_nonneg d),?_⟩
  have h := Finset.sum_le_sum fun e he => (pt e he).2.2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_div,
    ← Finset.mul_sum,mul_div_assoc] at h
  exact h

variable {w b : ℕ → ℝ} {D : Fit}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

/-- The relative-count event transfers any fixed power's population bias
limit to realised loss once the corresponding fluctuation vanishes. -/
theorem Model.realized_of_bias {α T : ℝ} (h : Model f g α M) (hg : 0 ≤ γ)
    (hw : Dense w) (hD : FittedRows f α w b D)
    (hbl : ConvergesProb μ (fun n X => Bias.scaledBias f γ (scale n) (D n X)) T)
    (hnl : ConvergesProb μ (fun n X => fluctuation γ f X (scale n) (Λ n) (D n X)) 0) :
    Tendsto (fun n => (μ n).real {X | ¬ ∀ e ∈ D n X, 0 < sampleHeight X e.1 e.2})
      atTop (𝓝 0) ∧
    ConvergesProb μ (fun n X => (scale n)^2 * realized γ f X (D n X)) (T) := by
  have := h.dens.prob
  obtain ⟨K,hk,hp⟩ := power_modulus (γ-1)
  obtain ⟨C,B,hC,hB,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  have hprob : ∀ᶠ z in probFilter μ, Relative f z.2 (w z.1) (C*relativeRate w z.1) := by
    change Tendsto (fun n => (μ n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)})
      atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun n => C*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul C
  let B₀ := fun z : Σ n, Fin n → ℝ => Bias.scaledBias f γ (scale z.1) (D z.1 z.2)
  let N := fun z : Σ n, Fin n → ℝ => fluctuation γ f z.2 (scale z.1) (Λ z.1) (D z.1 z.2)
  let L := fun z : Σ n, Fin n → ℝ => (scale z.1)^2 * realized γ f z.2 (D z.1 z.2)
  have hall : ∀ᶠ z in probFilter μ,
      (∀ e ∈ D z.1 z.2, 0 < sampleHeight z.2 e.1 e.2) ∧
      B₀ z ≤ L z ∧ L z ≤ B₀ z + (1+K)*N z := by
    have ht := probFilter_fst μ
    filter_upwards [hprob,probFilter_ae μ hD,ht.eventually (eventually_ge_atTop 2),
      ht.eventually (hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))),
      ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
      ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0))]
      with z hx hfit hn hr hl hd
    exact realized_bound h.dens h.means h.a_pos hn hg hk hp hr.le hx hfit.valid hd hl
      (scale_identity z.1 hl)
  rw [convergesProb_iff] at hbl hnl
  have ht : Tendsto (fun z => B₀ z + (1+K)*N z) (probFilter μ) (𝓝 (T)) := by
    have hsum := hbl.add (hnl.const_mul (1+K))
    rw [mul_zero,add_zero] at hsum
    exact hsum
  refine ⟨?_,(convergesProb_iff μ _ _).mpr ?_⟩
  · exact (show ∀ᶠ z in probFilter μ, ∀ e ∈ D z.1 z.2, 0 < sampleHeight z.2 e.1 e.2 from
      hall.mono fun _ hz => hz.1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbl ht
    (hall.mono fun _ hz => hz.2.1) (hall.mono fun _ hz => hz.2.2)

/-- At the fitting power, the realised loss has the sharp limit. The
probability of an empty fitted bin vanishes, including at power zero. -/
theorem Model.realized_limit (h : Model f g γ M) (hw : Dense w) (hb : Margin w b)
    (hD : FittedRows f γ w b D) :
    Tendsto (fun n => (μ n).real {X | ¬ ∀ e ∈ D n X, 0 < sampleHeight X e.1 e.2})
      atTop (𝓝 0) ∧
    ConvergesProb μ (fun n X => (scale n)^2 * realized γ f X (D n X)) (target M/2) := by
  obtain ⟨_,_,hbl,hnl,_⟩ := h.transition hw hb hD
  exact h.realized_of_bias h.power hw hD hbl hnl

theorem Model.l2_limit (h : Model f g 1 M) (hw : Dense w) (hb : Margin w b)
    (hD : FittedRows f 1 w b D) :
    ConvergesProb μ (fun n X => (scale n)^2 * histLoss f X (D n X)) (target M/2) := by
  have := h.dens.prob
  rw [convergesProb_iff]
  apply ((convergesProb_iff μ _ _).mp (h.realized_limit hw hb hD).2).congr'
  filter_upwards [probFilter_ae μ hD] with z hz
  rw [realized_one h.dens.cont hz.valid.1]

theorem Model.kl_count (h : Model f g 0 M) (hw : Dense w) (hb : Margin w b)
    (hD : FittedRows f 0 w b D) :
    ConvergesProb μ (fun n X => ((D n X).card:ℝ)/scale n) (target M) := by
  have ht := (h.transition hw hb hD).2.2.2.2
  simpa [tally,total,powerWeight] using ht

end OracleCount.Penalised.Extreme.Fast
