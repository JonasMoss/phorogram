module
public import Penalised.FastLocateJunction
import Mathlib.Tactic

/-! Scaled expected endpoint counts on a finite decomposition of the density. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateRaw
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget
open scoped Classical

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
  {w d M : ℝ} {v : ℝ → ℝ} {D : Bins}

structure Weight (v : ℝ → ℝ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  meas : Measurable v
  bound : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M

theorem Weight.ind (hv : Weight v M) {I : Set ℝ} (hi : MeasurableSet I) :
    Weight (I.indicator v) M := by
  refine ⟨hv.pos,hv.meas.indicator hi,fun x hx => ?_⟩
  by_cases h : x ∈ I
  · rw [indicator_of_mem h]; exact hv.bound _ hx
  rw [indicator_of_notMem h,abs_zero]; exact hv.pos

theorem Weight.int [IsFiniteMeasure μ] (hv : Weight v M)
    (obs : EventMeas.Observable F μ) (hd : ∀ᵐ X ∂μ, Valid w (F X)) (hw : 0 < w)
    (m : Bool) (d : ℝ) : Integrable (fun X => RawWeight.total m d v (F X)) μ :=
  RawWeight.total_int (RawMeas.single obs) hd hw hv.meas hv.bound m d

def mass (m : Bool) (f : ℝ → ℝ) (F : (Fin n → ℝ) → Bins) (h L : ℝ) (v : ℝ → ℝ) :=
  h * RawTransfer.mean (data f n) F h L m v

def localMass (m : Bool) (f : ℝ → ℝ) (F : (Fin n → ℝ) → Bins) (h L : ℝ)
    (v : ℝ → ℝ) (e : ℝ × ℝ) :=
  mass m f F h L ((Icc e.1 e.2).indicator v)

theorem short_eq (f : ℝ → ℝ) (F : (Fin n → ℝ) → Bins) (h L : ℝ) (v : ℝ → ℝ)
    (e : ℝ × ℝ) :
    localMass true f F h L v e = h*MarkedMean.countMean (data f n) F h L (Icc e.1 e.2) v := by
  unfold MarkedMean.countMean
  simp_rw [MarkedSum.total_eq]
  rfl

private theorem edge [IsProbabilityMeasure μ] (hv : Weight v M)
    (obs : EventMeas.Observable F μ) (hd : ∀ᵐ X ∂μ, Valid w (F X)) (hw : 0 < w)
    (m : Bool) (d p q : ℝ) :
    |(∫ X, RawWeight.total m d ((Icc p q).indicator v) (F X) ∂μ) -
      (∫ X, RawWeight.total m d ((Ico p q).indicator v) (F X) ∂μ)| ≤ M := by
  have h₁ := (hv.ind (measurableSet_Icc (a := p) (b := q))).int obs hd hw m d
  have h₂ := (hv.ind (measurableSet_Ico (a := p) (b := q))).int obs hd hw m d
  rw [← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans ?_
  have hu := integral_mono_ae (h₁.sub h₂).abs (integrable_const M)
    (hd.mono fun _ hx => LocateJunction.edge hx.1 hv.pos hv.bound m d p q)
  simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using hu

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T)
include r P

theorem split (hb : FreePartition D) (hv : Weight v M) (m : Bool) :
    Tendsto (fun i => mass m f (fit i) (h i) (L i) v -
      ∑ e ∈ D, localMass m f (fit i) (h i) (L i) v e) atTop (𝓝 0) := by
  have := P.dens.prob
  have ht := r.reg.h_zero.mul_const (D.card*M)
  rw [zero_mul] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [r.reg.pos,r.reg.pos_w,r.obs,r.valid] with i hh hw ho hd
  let d := h i/L i^6
  let I := fun a : ℝ × ℝ => (Ico a.1 a.2).indicator v
  have eq : RawTransfer.mean (data f (N i)) (fit i) (h i) (L i) m v =
      ∑ a ∈ D, ∫ X, RawWeight.total m d (I a) (fit i X) ∂data f (N i) := by
    have hi (a : ℝ × ℝ) (_ : a ∈ D) : Integrable
        (fun X => RawWeight.total m d (I a) (fit i X)) (data f (N i)) :=
      (hv.ind measurableSet_Ico).int ho hd hw m d
    rw [← integral_finsetSum _ hi]
    exact integral_congr_ae (hd.mono fun _ hx => LocateJunction.decompose hb hx.1 m d v)
  rw [Function.comp_apply,abs_sub_comm]
  unfold localMass mass
  rw [eq,← Finset.mul_sum,← mul_sub,abs_mul,abs_of_pos hh,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hh.le
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => M) (fun a _ => edge hv ho hd hw m d a.1 a.2)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

theorem flat (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (hf : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, f x = f y) (hv : Weight v M) (m : Bool) :
    Tendsto (fun i => localMass m f (fit i) (h i) (L i) v (p,q)) atTop (𝓝 0) := by
  have := P.dens.prob
  have ht := (LocateBudget.flat r P hp hq hpq hf).mul_const M
  rw [zero_mul] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [r.reg.pos,r.reg.pos_w,r.obs,r.valid] with i hh hw ho hd
  have hi := LocateCount.integrable ho hd hw p q
  have hu := (hv.ind (measurableSet_Icc (a := p) (b := q))).int ho hd hw m (h i/L i^6)
  unfold localMass mass RawTransfer.mean LocateBudget.size
  rw [Function.comp_apply,abs_mul,abs_of_pos hh,mul_assoc,mul_comm _ M,← integral_const_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (integral_mono_ae hu.abs (hi.const_mul M) (hd.mono fun _ hX =>
      LocateJunction.bound hX.1 hv.pos hv.bound m _ p q))) hh.le

end OracleCount.Penalised.Extreme.Fast.LocateRaw
