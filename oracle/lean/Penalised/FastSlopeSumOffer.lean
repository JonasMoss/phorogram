module
public import Penalised.FastSlopeSumTileBound
import Mathlib.Tactic

/-! A fixed cap K in score units on the long-bin loss and a constant charge q per short bin. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOffer
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

def amount (γ : ℝ) (f : ℝ → ℝ) (h L K : ℝ) (Y : Fin n → ℝ) (e : ℝ × ℝ) :=
  min K (max 0 (PressureValue.charge γ f h L Y {e}/h))

def fee (h L q : ℝ) (e : ℝ × ℝ) :=
  if e.2-e.1 ≤ h/L^6 then q else 0

def reward (γ : ℝ) (f : ℝ → ℝ) (h L K v q : ℝ) (Y : Fin n → ℝ) (e : ℝ × ℝ) :=
  -v * amount γ f h L K Y e - fee h L q e

def offer (f : ℝ → ℝ) (α γ h L K p v q : ℝ) (Y : Fin n → ℝ) (D : Bins) :=
  h * ∑ e ∈ D, marked α p Y (reward γ f h L K v q Y) e

def value (f : ℝ → ℝ) (α γ w h L K p v q x : ℝ) (Y : Fin n → ℝ) :=
  sSup {z | ∃ D, Feasible w x (x+tileWidth h L) D ∧ offer f α γ h L K p v q Y D = z}

theorem weight (hK : 0 ≤ K) (hv : |v| ≤ 1) (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ)
    (Y : Fin n → ℝ) (e : ℝ × ℝ) :
    |-v * amount γ f h L K Y e| ≤ K := by
  have hh : 0 ≤ amount γ f h L K Y e := le_min hK (le_max_left ..)
  rw [abs_mul,abs_neg,abs_of_nonneg hh]
  exact (mul_le_of_le_one_left hh hv).trans (min_le_left ..)

theorem long (hK : 0 ≤ K) (hv : |v| ≤ 1) (γ : ℝ) (f : ℝ → ℝ) (q : ℝ)
    (Y : Fin n → ℝ) (he : h/L^6 < e.2-e.1) :
    |reward γ f h L K v q Y e| ≤ K := by
  rw [reward,fee,ite_eq_right he.not_ge,sub_zero]
  exact weight hK hv _ _ _ _ _ _

theorem short (hK : 0 ≤ K) (hL : 0 ≤ L) (γ : ℝ) (f : ℝ → ℝ) (v q : ℝ)
    (Y : Fin n → ℝ) (he : e.2-e.1 ≤ h/L^6) :
    reward γ f h L K v q Y e = -q ∧ mark γ f h L v Y e = 0 := by
  have h₁ : PressureValue.charge γ f h L Y {e} = 0 := by
    rw [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton,
      ite_eq_right (not_not.mpr he),mul_zero]
  simp [reward,amount,fee,he,h₁,mark,min_eq_right hK,min_eq_right hL,
    max_eq_right (neg_nonpos.mpr hL)]

theorem agrees (R : Safe n k f α γ w h L) (hv : |v| ≤ 1)
    (hk : K ≤ L) (hi : Bias.Inside e) (hq : PressureValue.charge γ f h L Y {e} ≤ h*K) :
    reward γ f h L K v 0 Y e = mark γ f h L v Y e := by
  have hm := (div_le_iff₀' R.small.1).mpr hq
  have hp := div_nonneg (cell_nonneg R hi Y) R.small.1.le
  have ht : |-v * (PressureValue.charge γ f h L Y {e}/h)| ≤ L := by
    rw [abs_mul,abs_neg,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left hp hv).trans (hm.trans hk)
  rw [reward,amount,max_eq_right hp,min_eq_right hm,fee,ite_self,sub_zero,mark,mul_div_assoc,
    min_eq_right (abs_le.mp ht).2,max_eq_right (abs_le.mp ht).1]

theorem length (hh : 0 < h) (hl : 0 < L) (hD : Feasible w x (x+tileWidth h L) D) :
    (∑ e ∈ D, (e.2-e.1)) = tileWidth h L :=
  (ShapePatch.sum_length hD.1 (lt_add_of_pos_right _ (by unfold tileWidth; positivity))).trans
    (add_sub_cancel_left ..)

theorem crude (R : Site n k f α γ w h L p v x) (hK : 0 ≤ K)
    (Y : Fin n → ℝ) (q : ℝ) (hD : Feasible w x (x+tileWidth h L) D) :
    |offer f α γ h L K p v q Y D| ≤ tileWidth h L * SlopeSumEnvelope.ceiling n k +
        h * (n * (K + |q|)) := by
  have hh := R.safe.small.1
  have hl : 0 < L := by linarith [R.safe.level]
  have hu := Finset.sum_le_sum hD.2
  rw [Finset.sum_const,nsmul_eq_mul,length hh hl hD] at hu
  have hc : (D.card:ℝ) ≤ n := (mul_le_mul_iff_left₀ R.safe.width).mp
    (hu.trans (by linarith [R.left,R.right,R.safe.dense]))
  have hm (e) (_ : e ∈ D) : |reward γ f h L K v q Y e| ≤ K + |q| := by
    refine (abs_sub ..).trans (add_le_add (weight hK R.tilt _ _ _ _ _ _) ?_)
    unfold fee
    split
    · exact le_rfl
    simp
  have h₁ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
  rw [Finset.sum_const,nsmul_eq_mul] at h₁
  have h₂ := SlopeSumEnvelope.patch R.safe R.price (by simp : |(0:ℝ)| ≤ 1)
    R.left R.right (lt_add_of_pos_right _ (by unfold tileWidth; positivity)) hD Y
  rw [scoreAt,zero_mul,sub_zero,add_sub_cancel_left] at h₂
  simp only [offer,marked,Finset.sum_add_distrib,← criterion_sum]
  rw [mul_add]
  refine (abs_add_le ..).trans (add_le_add h₂ ?_)
  rw [abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right hc
    (add_nonneg hK (abs_nonneg _)))) hh.le

theorem code (hf : Continuous (ext f)) (hg : 0 ≤ γ) (n : ℕ) (α h L K p v q : ℝ) :
    Measurable fun r : (Fin n → ℝ) × Code => offer f α γ h L K p v q r.1 (decode r.2) := by
  have hu : Measurable fun r : (Fin n → ℝ) × Code =>
      ∑ e ∈ decode r.2, reward γ f h L K v q r.1 e := by
    refine sum_meas measurable_snd (g := fun r => reward γ f h L K v q r.1) ?_
    intro e he
    have hh : Measurable fun r : (Fin n → ℝ) × Code => PressureValue.charge γ f h L r.1 {e r} := by
      simp only [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton]
      exact (Measurable.ite (measurableSet_le (he.snd.sub he.fst) measurable_const).compl
        ((MarkedMeas.cell_meas (n := n) hf hg).comp (measurable_fst.prodMk he))
        measurable_const).const_mul _
    exact ((measurable_const.min (measurable_const.max (hh.div_const _))).const_mul _).sub
      (Measurable.ite (measurableSet_le (he.snd.sub he.fst) measurable_const)
        measurable_const measurable_const)
  simp only [offer,marked,Finset.sum_add_distrib,← criterion_sum]
  exact ((criterion_meas α p n).add hu).const_mul h

variable (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K) (q : ℝ)
include J hk

theorem above (Y : Fin n → ℝ) (hD : Feasible w x (x+tileWidth h L) D) :
    offer f α γ h L K p v q Y D ≤ value f α γ w h L K p v q x Y := by
  refine le_csSup ⟨tileWidth h L * SlopeSumEnvelope.ceiling n k + h * (n * (K + |q|)),?_⟩ ⟨D,hD,rfl⟩
  rintro _ ⟨E,hE,rfl⟩
  exact (le_abs_self _).trans (crude J hk Y q hE)

omit hk in
theorem below (Y : Fin n → ℝ) (hb : ∀ D, Feasible w x (x+tileWidth h L) D →
    offer f α γ h L K p v q Y D ≤ z) :
    value f α γ w h L K p v q x Y ≤ z := by
  obtain ⟨D,hD⟩ := J.exists_patch
  refine csSup_le ⟨_,D,(J.legal_patch hD).1,rfl⟩ ?_
  rintro _ ⟨E,hE,rfl⟩
  exact hb _ hE

omit hk in
theorem approx (_hk : 0 ≤ K) (q : ℝ) (Y : Fin n → ℝ) (he : 0 < δ) :
    ∃ D, Feasible w x (x+tileWidth h L) D ∧
      value f α γ w h L K p v q x Y ≤ offer f α γ h L K p v q Y D + δ := by
  by_contra! h'
  exact (sub_lt_self _ he).not_ge (below J q Y fun D hD => le_sub_iff_add_le.mpr (h' D hD).le)

theorem meas [SFinite ν] : AEMeasurable (value f α γ w h L K p v q x) ν := by
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  have ht : 0 < tileWidth h L := by unfold tileWidth; positivity
  let U := {r : (Fin n → ℝ) × Code | Feasible w x (x+tileWidth h L) (decode r.2) ∧
    t < offer f α γ h L K p v q r.1 (decode r.2)}
  have hu : MeasurableSet U := (measurable_snd (feasible_meas ht w x)).inter
    (measurableSet_lt measurable_const (code J.safe.cont J.safe.loss n α h L K p v q))
  have eq : (value f α γ w h L K p v q x) ⁻¹' Ioi t = {Y | ∃ c, (Y,c) ∈ U} := by
    ext Y
    change t < value f α γ w h L K p v q x Y ↔ _
    constructor
    · intro he
      by_contra hbad
      refine he.not_ge (below J q Y ?_)
      intro D hD
      exact le_of_not_gt fun h => hbad ⟨encode D,by simpa [U] using And.intro hD h⟩
    rintro ⟨c,hc,he⟩
    exact he.trans_le (above J hk q Y hc)
  rw [eq]
  exact ScanWinMeas.projects U hu

theorem integrable [IsFiniteMeasure ν] : Integrable (value f α γ w h L K p v q x) ν := by
  refine (integrable_const (tileWidth h L * SlopeSumEnvelope.ceiling n k + h * (n * (K + |q|)))).mono'
    (meas J hk q).aestronglyMeasurable (Eventually.of_forall fun Y => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨D,hD⟩ := J.exists_patch
  have hd := (J.legal_patch hD).1
  exact abs_le.mpr ⟨(abs_le.mp (crude J hk Y q hd)).1.trans (above J hk q Y hd),
    below J q Y fun _ he => (le_abs_self _).trans (crude J hk Y q he)⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumOffer
