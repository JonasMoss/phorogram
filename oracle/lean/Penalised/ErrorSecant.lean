module
public import Penalised.ErrorCoupling
public import Penalised.ErrorPatch
public import Penalised.ErrorMeas
import Mathlib.Tactic

/-! Transfer the Brownian secant back to the iid sample law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {a b c p q u ε η : ℝ} {w : ℕ → ℝ}

def PositiveCover (f : ℝ → ℝ) (a b u : ℝ) (w : ℕ → ℝ) (J : ℕ)
    {k : ℕ → ℕ} (x : (n : ℕ) → Fin (k n) → ℝ) :=
  CoversPatch a b w J x ∧ ∀ᶠ n in atTop, ∀ i, u ≤ f (x n i)

theorem empiricalSecant_measurable {n k J : ℕ} {x : Fin k → ℝ} {w : ℝ}
    (hf : H1Density f) (hw : 0 < w) (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i + w*J ≤ 1) :
    Measurable (empiricalSecant (n := n) f x w c p q J) :=
  ((empiricalBlockSum_measurable hf hw hl hr).sub
    (empiricalBlockSum_measurable hf hw hl hr)).div_const _

theorem empiricalSecant_limit (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0<c) (hp : 0≤p) (hu : 0<u)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ q : ℝ in 𝓝[≠] 0, ∀ᶠ J : ℕ in atTop,
      ∀ {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}, PositiveCover f a b u w J x →
      ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
        {X | ε < |empiricalSecant f (x n) (w n) c p q J X - patchLoss f a b c p/c|} ≤ η := by
  have hs : ∀ᶠ q : ℝ in 𝓝[≠] 0, |q| ≤ 1/2 :=
    ((continuous_abs.continuousAt.tendsto.eventually_lt_const
      (show |(0:ℝ)| < 1/2 by norm_num)).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs,patch_secant_limit hf ha hb hc hp hw
    (by positivity : 0 < η/2*(ε/2)^2)] with q hne hq hlim
  change q ≠ 0 at hne
  filter_upwards [eventually_gt_atTop 0,hlim] with J hJ h k x hx
  have hpos := abs_pos.mpr (mul_ne_zero hne hc.ne')
  have hblocks : ∀ᶠ n in atTop, (∀ i, 0 ≤ x n i) ∧ (∀ i, x n i+w n*J ≤ 1) ∧
      (∀ i, u ≤ f (x n i)) ∧ (∀ i j, i<j → x n i+w n*J ≤ x n j) := by
    filter_upwards [hx.1.1,hx.2] with n h1 h2
    exact ⟨fun i => ha.trans (h1.1 i),fun i => (h1.2.1 i).trans hb,h2,h1.2.2⟩
  filter_upwards [h hx.1,hblocks,width_window hc zero_lt_one hw,
    sumError_coupling p hf hc hu hJ hw hblocks
      (by positivity : 0 < ε*|q*c|/4) (half_pos hη)] with n hm hg hn hcpl
  obtain ⟨Ω,m,μ,prob,X,P,hX,hP,hi,hgood⟩ := hcpl
  have ht := (hm hP hi).tail (half_pos he)
  rw [mul_div_cancel_right₀ _ (by positivity : (ε/2)^2 ≠ 0)] at ht
  have hmeas := empiricalSecant_measurable (n := n) (c := c) (p := p) (q := q) hf
    hn.2.1 hg.1 hg.2.1
  have hset : MeasurableSet {Y : Fin n → ℝ | ε < |empiricalSecant f (x n) (w n) c p q J Y - patchLoss f a b c p/c|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas.sub_const _))
  rw [Measure.real,← hX.measure_preimage hset.nullMeasurableSet]
  refine le_trans ?_ ((add_le_add hgood ht).trans_eq (add_halves η))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hbad
  by_contra hno
  obtain ⟨h1,h2⟩ := not_or.mp hno
  simp only [mem_ofPred_eq,not_not,not_le] at h1 h2
  have hbnd := (h1.secant (c := c) hq).trans (show 2*(ε*|q*c|/4)/|q*c| ≤ ε/2 from
    (div_le_iff₀ hpos).mpr (by linarith))
  exact (not_lt_of_ge ((abs_sub_le _ _ _).trans
    ((add_le_add hbnd h2.le).trans_eq (add_halves ε)))) hbad

end OracleCount.Penalised.Local
