module
public import Penalised.FastSubNoise
import Mathlib.Tactic

/-! Sharp realised loss including nonvanishing fluctuations at subcritical prices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {γ M K a A d L w r : ℝ} {n : ℕ} {X : Fin n → ℝ} {D : Bins}

private theorem reverse_sandwich {x y : ℝ} (hg : 0 ≤ γ) (hy : 0 < y)
    (hk : 0 ≤ K) (hp : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^(γ-1)-1| ≤ K*|t-1|)
    (hr : r ≤ 1/2) (hx : |x/y-1| ≤ r) :
    (1-K*r)*y^(γ-1)*(x-y)^2 ≤ Bias.residual (Bias.phi γ) (Bias.psi γ) y x ∧
    Bias.residual (Bias.phi γ) (Bias.psi γ) y x ≤ (1+K*r)*y^(γ-1)*(x-y)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hx' : 0 < x := by
    have hpos : 0 < x/y := by linarith
    rwa [lt_div_iff₀ hy,zero_mul] at hpos
  have h (z : ℝ) (hz : z ∈ uIcc y x) :
      (1-K*r)*y^(γ-1) ≤ z^(γ-1) ∧ z^(γ-1) ≤ (1+K*r)*y^(γ-1) := by
    rw [uIcc_comm] at hz
    have ht : |z/y-1| ≤ r := by
      have hr₀ := (abs_nonneg _).trans hx
      rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hy,div_le_iff₀ hy]
      rw [le_sub_iff_add_le,le_div_iff₀ hy] at hl
      rw [sub_le_iff_le_add,div_le_iff₀ hy] at hu
      have := mul_nonneg hr₀ hy.le
      exact ⟨(le_min hl (by linarith)).trans hz.1,hz.2.trans (max_le hu (by linarith))⟩
    have hh := (hp _ (ht.trans hr)).trans (mul_le_mul_of_nonneg_left ht hk)
    rw [div_rpow ((lt_min hx' hy).trans_le hz.1).le hy.le,abs_le,le_sub_iff_add_le,
      sub_le_iff_le_add,le_div_iff₀ (rpow_pos_of_pos hy _),
      div_le_iff₀ (rpow_pos_of_pos hy _)] at hh
    constructor <;> linarith only [hh.1,hh.2]
  rw [sub_sq_comm x y]
  exact ⟨Bias.curvature hg hy hx' (fun z hz => (h z hz).1),
    Bias.upper_curvature hg hy hx' (fun z hz => (h z hz).2)⟩

theorem realized_sandwich (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hn : 2 ≤ n) (hg : 0 ≤ γ) (hk : 0 ≤ K)
    (hp : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^(γ-1)-1| ≤ K*|t-1|)
    (hr : r ≤ 1/2) (hx : Relative f X w r) (hD : Valid w D)
    (hd : 0 < d) (hl : 0 < L) (hn' : (n:ℝ) = d^3*L) :
    Bias.scaledBias f γ d D + (1-K*r)*fluctuation γ f X d L D ≤ d^2*realized γ f X D ∧
    d^2*realized γ f X D ≤ Bias.scaledBias f γ d D + (1+K*r)*fluctuation γ f X d L D := by
  let loss := fun e : ℝ × ℝ => ∫ t in e.1..e.2, Bias.residual (Bias.phi γ) (Bias.psi γ)
    (f t) (sampleHeight X e.1 e.2)
  let F := Bias.gap f (Bias.phi γ)
  let Z := fun e : ℝ × ℝ => powerWeight f γ e * score (densLaw f) (Ico e.1 e.2) X ^ 2
  have pt (e) (he : e ∈ D) : d^2*F e + (1-K*r)*Z e/(d*L) ≤ d^2*loss e ∧
      d^2*loss e ≤ d^2*F e + (1+K*r)*Z e/(d*L) := by
    obtain ⟨hl',hlr,hu⟩ := hD.1.proper e he
    let y := Bias.avg f e
    let x := sampleHeight X e.1 e.2
    have hw := sub_pos.mpr hlr
    have hm := (mul_pos ha hw).trans_le (hs _ _ hl' hlr.le hu).1
    have hy : 0 < y := div_pos hm hw
    have heq : sampleMass X e.1 e.2 / (prim f e.2-prim f e.1) = x/y := by
      unfold x y Bias.avg sampleHeight
      field_simp
    have hrel := hx e.1 e.2 hl' hu (hD.2 e he)
    rw [heq] at hrel
    have hz := relative_sq hf hn ha hs X hl' hu hlr
    rw [heq,mass_eq hf hn hl' hlr.le hu,show prim f e.2 - prim f e.1 = (e.2-e.1)*y from
      (mul_div_cancel₀ _ hw.ne').symm] at hz
    have hZ : Z e = n*(e.2-e.1)*(y^(γ-1)*(x-y)^2) := by
      change y^γ * _ = _
      rw [← hz,rpow_sub hy,rpow_one]
      field_simp
    have he' : loss e = F e + (e.2-e.1)*Bias.residual (Bias.phi γ) (Bias.psi γ) y x :=
      Bias.decomposition hf.cont ((Bias.phi_cont hg).comp hf.cont) (hD.1.proper e he) _ _
    obtain ⟨h1,h2⟩ := reverse_sandwich hg hy hk hp hr hrel
    rw [he',hZ,hn',mul_add]
    constructor <;> apply add_le_add le_rfl
    · rw [div_le_iff₀ (by positivity : 0 < d*L)]
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ d^3*L*(e.2-e.1) by positivity)]
    rw [le_div_iff₀ (by positivity : 0 < d*L)]
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ d^3*L*(e.2-e.1) by positivity)]
  have hlo := Finset.sum_le_sum fun e he => (pt e he).1
  have hhi := Finset.sum_le_sum fun e he => (pt e he).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_div,
    ← Finset.mul_sum,mul_div_assoc] at hlo hhi
  exact ⟨hlo,hhi⟩

variable {w p : ℕ → ℝ} {α q s : ℝ} {E : Fit} {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

/-- Realised loss for any fixed evaluation power, conditional on matching competitors.
At power zero this is the real-valued twice-KL expression on the high-probability
event of positive fitted heights. -/
theorem Model.sub_risk (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto (fun z => p z.1) l (𝓝 q)) (he : PriceRows f α w p E)
    (hm : MatchingShorts f α w M q l) :
    Tendsto (fun z => (scale z.1)^2 * realized γ f z.2 (E z.1 z.2)) l
      (𝓝 ((allocation f g γ/2)*(s^2+2/s))) := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  obtain ⟨_,hb,_⟩ := h.subcritical hw hg hl hq hq' hs heff hp he hm
  have hn := h.subcritical_noise hw hg hl hq hq' hs heff hp he hm
  obtain ⟨K,hk,hpow⟩ := power_modulus (γ-1)
  obtain ⟨C,B,_,_,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  have hprob : ∀ᶠ z in probFilter μ, Relative f z.2 (w z.1) (C*relativeRate w z.1) := by
    change Tendsto (fun n => (μ n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)})
      atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun z => C*relativeRate w z.1) l (𝓝 0) := by
    simpa [Function.comp_def] using (hw.relative_zero.comp ht).const_mul C
  have hlo := hb.add (((hr.const_mul K).const_sub 1).mul hn)
  have hhi := hb.add (((hr.const_mul K).const_add 1).mul hn)
  rw [mul_zero,sub_zero,one_mul] at hlo
  rw [mul_zero,add_zero,one_mul] at hhi
  rw [show allocation f g γ/2*(s^2+2/s) =
    s^2*(allocation f g γ/2)+allocation f g γ/s by ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [hprob.filter_mono hl,(probFilter_ae μ he).filter_mono hl,
      ht.eventually (eventually_ge_atTop 2),
      hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
      ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0))]
      with z hx hfit hnum hr hL hd
  · exact (realized_sandwich h.dens h.means h.a_pos hnum hg hk hpow hr.le hx hfit.valid
      hd hL (scale_identity z.1 hL)).1
  exact (realized_sandwich h.dens h.means h.a_pos hnum hg hk hpow hr.le hx hfit.valid
    hd hL (scale_identity z.1 hL)).2

end OracleCount.Penalised.Extreme.Fast
