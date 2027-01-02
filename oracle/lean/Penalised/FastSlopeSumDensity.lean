module
public import Penalised.FastSlopeSumBounds
import Mathlib.Tactic

/-! Endpoint integrability and a uniform estimate of the omitted mass of the tilted pressure. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumDensity
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}

theorem cost (H : Bounds f α γ h L e) (hp : p ∈ Icc (L/2) (2*L)) (hv : |v*a| ≤ L/2) :
    |PressureTilt.cost poolCurve L p (v*a)| ≤ 4*L^2 := by
  obtain ⟨hl,hq,hc,_,hf,ht⟩ := WienerTilt.range H.level hp.1 hv
  have hd := (SlopeBlockExpense.spacing_mem H.level hp hv).1
  have h₁ : WienerTilt.factor L p v a ≤ 4*L := by
    unfold WienerTilt.factor
    exact (div_le_div_of_nonneg_left hq.le (by norm_num) hd).trans (by linarith [hp.2])
  rw [← WienerTilt.pressure hl hq hc,abs_mul,abs_of_pos hf]
  exact (mul_le_mul h₁ (H.compact _ ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem bound (H : Bounds f α γ h L e) (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1)
    (hx : x ∈ Ioo e.1 e.2) : tiltDensity f α γ L p v x ≤ 8*L^4 := by
  have hl : 0 < L := by linarith [H.level]
  obtain ⟨hu,hu'⟩ := H.height _ hx
  obtain ⟨hr,hr',_⟩ := H.scale _ hx
  have hx' : |v*ratio f α γ x| ≤ L/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (H.tilt _ (Ioo_subset_Icc_self hx))
  have h₀ : |PressureTilt.cost poolCurve L p 0| ≤ 4*L^2 := by
    simpa using cost H hp (v := 0) (a := 1) (by simp; positivity)
  have hq : (ext f x)^α/PressureIntegral.radius f x ≤ L^2 := by
    rw [div_le_iff₀ hr]
    exact hu'.trans (by linarith only [mul_le_mul_of_nonneg_left hr' hl.le])
  have hi : PressureTilt.inc poolCurve L p (v*ratio f α γ x) ≤ 8*L^2 := by
    unfold PressureTilt.inc
    linarith only [(abs_le.mp h₀).1,(abs_le.mp (cost H hp hx')).2]
  exact (mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ (ext f x)^α/PressureIntegral.radius f x)).trans
      ((mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 8*L^2)).trans_eq (by ring))

theorem integrable (P : Conditions f D S l A) (he : e ∈ S)
    (H : Bounds f α γ h L e) (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1) :
    IntervalIntegrable (tiltDensity f α γ L p v) volume e.1 e.2 := by
  obtain ⟨F,s,_,_,_,hs,_,_,_,Q⟩ := P.slope _ he
  have ht := (P.partition.proper _ (P.subset he)).2.1
  let I := Icc e.1 e.2
  let r := fun x => (6*ext f x/(F x)^2)^((1:ℝ)/3)
  have hf (x) (hx : x ∈ I) : 0 < ext f x := P.pos.trans_le (Q.lower _ hx)
  have hd (x) (hx : x ∈ I) : 0 < (F x)^2 :=
    sq_pos_of_ne_zero (abs_pos.mp (hs.trans_le (Q.steep _ hx)))
  have hpos (x) (hx : x ∈ I) : 0 < r x :=
    rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (hf _ hx)) (hd _ hx)) _
  have hc : ContinuousOn r I :=
    ((continuousOn_const.mul Q.cont.continuousOn).div (Q.smooth.pow 2)
      (fun x hx => (hd x hx).ne')).rpow_const fun x hx =>
        Or.inl (div_pos (mul_pos (by norm_num) (hf x hx)) (hd x hx)).ne'
  have hq (t : ℝ) : ContinuousOn (fun x => (ext f x)^t) I :=
    Q.cont.continuousOn.rpow_const fun x hx => Or.inl (hf x hx).ne'
  have hinc : ContinuousOn (fun x => PressureTilt.inc poolCurve L p (v * ratio f α γ x)) I := by
    refine (inc_cont WienerTheorem.shape (by linarith [H.level,hp.1]) (K := L/2)
      (by linarith [H.level]) (by linarith [H.level])).comp (continuousOn_const.mul
      ((hq γ).div (hq α) (fun x hx => (rpow_pos_of_pos (hf x hx) _).ne'))) ?_
    intro x hx
    apply abs_le.mp
    change |v * ratio f α γ x| ≤ L/2
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (H.tilt _ hx)
  have hi := (((hq α).div hc (fun x hx => (hpos x hx).ne')).mul hinc).intervalIntegrable_of_Icc
    ht.le (μ := volume)
  apply hi.congr_uIoo
  rw [uIoo_of_le ht.le]
  intro x hx
  simp only [Pi.mul_apply,Pi.div_apply,tiltDensity,PressureIntegral.radius,r,(Q.deriv x hx).deriv]

end OracleCount.Penalised.Extreme.Fast.SlopeSumDensity
