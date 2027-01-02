module
public import Penalised.FastSlopeSumOuterFrame
import Mathlib.Tactic

/-! The physical exterior table for tilted local trials, with a supplied skip value. See oracle/notes/rare-exterior.md, A proxy for all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterTable
open Real Set MeasureTheory OuterCode ShapeReplace ScanWinShift SlopeSumOuterFrame SlopeSumMarked SlopeSumOffer PressureValue
open scoped Classical
variable {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ} {X : Ξ → Fin n → ℝ}
  {s t l r A B : Ξ → ℝ} {c : Ξ → Code} {w x z y h τ ρ α γ p v σ a L ξ K u q : ℝ}
  {f : ℝ → ℝ} {Y : Fin n → ℝ} {D F : Bins} {H : ℝ × ℝ → ℝ}

def row (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) (y h α p v σ a L A B : ℝ) (F : Bins) :=
  ScanObserved.anchor Y α p v σ y h A B a L (outside α p v Y H (y+h*A) (y+h*B) F)

def mk (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) (w x z y h τ ρ α p v σ a L ξ s : ℝ) : Table :=
  ⟨τ,ξ,a*√L,s,{e | ∃ A B F, Allowed w x z y h τ ρ A B F ∧ row Y H y h α p v σ a L A B F = e}⟩

theorem allowed_meas (hspan : x < z) (w y h τ ρ : ℝ) (hA : Measurable A) (hB : Measurable B)
    (hc : Measurable c) :
    MeasurableSet {i | Allowed w x z y h τ ρ (A i) (B i) (decode (c i))} := by
  have he (i : Ξ) : Allowed w x z y h τ ρ (A i) (B i) (decode (c i)) ↔
      Feasible w x z (decode (c i)) ∧ (y+h*A i,y+h*B i) ∈ decode (c i) ∧
      -3*ρ ≤ A i ∧ B i ≤ 3*ρ ∧ A i+ρ/2 ≤ 0 ∧ τ+ρ/2 ≤ B i :=
    ⟨fun H => ⟨H.frame.valid,H.frame.span,H.left,H.right,H.before,H.after⟩,
     fun ⟨u,f,x₁,x₂,x₃,x₄⟩ => ⟨⟨u,f⟩,x₁,x₂,x₃,x₄⟩⟩
  have hf : MeasurableSet {i | Feasible w x z (decode (c i))} :=
    by
      refine MeasurableSet.inter ((SlopeSumCode.piece_meas hspan).preimage hc)
        (forall_meas hc ?_)
      exact fun _ he => measurableSet_le measurable_const (he.snd.sub he.fst)
  simp only [he]
  refine hf.inter
    ((mem_of_meas hc ?_).inter ((measurableSet_le measurable_const hA).inter
    ((measurableSet_le hB measurable_const).inter
    ((measurableSet_le (hA.add_const _) measurable_const).inter
    (measurableSet_le measurable_const hB)))))
  fun_prop

theorem reward_meas (hf : Continuous (ext f)) (hg : 0 ≤ γ) (hX : Measurable X)
    {e : Ξ → ℝ × ℝ} (he : Measurable e) (h L K u q : ℝ) :
    Measurable fun i => reward γ f h L K u q (X i) (e i) := by
  have hh : Measurable fun i => PressureValue.charge γ f h L (X i) {e i} := by
    simp only [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton]
    exact (Measurable.ite (measurableSet_le (he.snd.sub he.fst) measurable_const).compl
      ((MarkedMeas.cell_meas (n := n) hf hg).comp (hX.prodMk he))
      measurable_const).const_mul _
  exact ((measurable_const.min (measurable_const.max (hh.div_const _))).const_mul _).sub
    (Measurable.ite (measurableSet_le (he.snd.sub he.fst) measurable_const)
      measurable_const measurable_const)

theorem outside_meas (hf : Continuous (ext f)) (hg : 0 ≤ γ) (hX : Measurable X)
    (hl : Measurable l) (hr : Measurable r) (hc : Measurable c) (α p v h L K u q : ℝ) :
    Measurable fun i => outside α p v (X i) (reward γ f h L K u q (X i))
      (l i) (r i) (decode (c i)) := by
  have hsum : Measurable fun i => ∑ e ∈ decode (c i), reward γ f h L K u q (X i) e :=
    sum_meas hc (g := fun i => reward γ f h L K u q (X i))
      (fun _ he => reward_meas hf hg hX he h L K u q)
  have hm := (OuterParams.outside_meas α p v hX hl hr hc).add
    ((hsum.sub (reward_meas hf hg hX (hl.prodMk hr) h L K u q)).div_const (v^α))
  convert hm using 1
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,OuterFrame.outside,SlopeSumOuterFrame.outside,marked,Finset.sum_add_distrib,← criterion_sum]
  ring

def params (hf : Continuous (ext f)) (hg : 0 ≤ γ) (hspan : x < z)
    (w y h τ ρ α p v σ a L ξ K u q : ℝ) (hX : Measurable X) (hs : Measurable s) :
    ScanWinMeas.Params (fun i => mk (X i) (reward γ f h L K u q (X i))
      w x z y h τ ρ α p v σ a L ξ (s i)) OuterParams.Param where
  clock := measurable_const
  endpoint := measurable_const
  trend := measurable_const
  skip := hs
  domain := {r | Allowed w x z y h τ ρ r.2.1 r.2.2.1 (decode r.2.2.2)}
  feasible := allowed_meas hspan w y h τ ρ measurable_snd.fst measurable_snd.snd.fst
    measurable_snd.snd.snd
  anchor := fun r => row (X r.1) (reward γ f h L K u q (X r.1)) y h α p v σ a L
    r.2.1 r.2.2.1 (decode r.2.2.2)
  left := measurable_snd.fst
  right := measurable_snd.snd.fst
  u := OuterParams.deviation_meas v σ y h a L (hX.comp measurable_fst) measurable_snd.fst
  w := OuterParams.deviation_meas v σ y h a L (hX.comp measurable_fst) measurable_snd.snd.fst
  cost := by
    have hl : Measurable fun r : Ξ × OuterParams.Param => y+h*r.2.1 := by fun_prop
    have hr : Measurable fun r : Ξ × OuterParams.Param => y+h*r.2.2.1 := by fun_prop
    exact ((outside_meas hf hg (hX.comp measurable_fst) hl hr measurable_snd.snd.snd α p v h L K u q).add
      (OuterParams.affine_meas α p v (hX.comp measurable_fst) hl hr)).sub_const (2*p)
  mem := by
    intro i e
    constructor
    · rintro ⟨A,B,F,hf,he⟩
      obtain ⟨d,rfl⟩ := decode_surjective F
      exact ⟨(A,B,d),hf,he⟩
    rintro ⟨⟨A,B,d⟩,hf,he⟩
    exact ⟨A,B,decode d,hf,he⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterTable
