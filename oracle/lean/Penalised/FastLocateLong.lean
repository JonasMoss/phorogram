module
public import Penalised.FastLocateRaw
import Mathlib.Tactic

/-! The expected population weight of long endpoints across all slopes and flats. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateLong
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}
variable {γ : ℝ} {D S : Bins}

def value (f : ℝ → ℝ) (γ x : ℝ) := f x ^ γ

def allocationOn (f : ℝ → ℝ) (γ : ℝ) (e : ℝ × ℝ) :=
  ∫ x in e.1..e.2, (ext f x)^γ / (6*ext f x/(deriv f x)^2)^((1:ℝ)/3)

def target (f : ℝ → ℝ) (γ : ℝ) (S : Bins) := ∑ e ∈ S, allocationOn f γ e

theorem weight (P : MarkedCell.Model f g b U T) (hg : 0 ≤ γ) : LocateRaw.Weight (value f γ) (U^γ) := by
  have hU := P.pos.trans_le P.ordered
  refine ⟨by positivity,P.dens.cont.measurable.pow_const _,fun x hx => ?_⟩
  have hp := (P.positive x hx).le
  unfold value
  rw [abs_of_nonneg (rpow_nonneg hp _)]
  exact rpow_le_rpow hp (P.upper x hx) hg

private theorem identify {F a : ℝ → ℝ} {s M β : ℝ}
    (piece : RawSmooth.Piece f F p q b U s T M β) (hpq : p ≤ q) (hb : 0 < b)
    (ha : ∀ y ∈ Icc p q, 0 < a y ∧ (F y)^2/ext f y*(a y)^3 = 6) (γ : ℝ) :
    (∫ y in p..q, value (ext f) γ y/a y) = allocationOn f γ (p,q) := by
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hpq]
  intro x hx
  have hi := Ioo_subset_Icc_self hx
  obtain ⟨hpos,he⟩ := ha x hi
  have hf := hb.trans_le (piece.lower x hi)
  have hF : F x ≠ 0 := fun h => by simp [h] at he
  have eq : a x = (6*ext f x/(F x)^2)^((1:ℝ)/3) := by
    apply (show Odd 3 by decide).pow_inj.mp
    rw [← rpow_mul_natCast (by positivity : 0 ≤ 6*ext f x/(F x)^2)]
    norm_num
    field_simp at he ⊢
    linarith only [he]
  simp only [value,(piece.deriv x hx).deriv,eq]

theorem limit (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hg : 0 ≤ γ) :
    Tendsto (fun i => LocateRaw.mass false f (fit i) (h i) (L i) (value (ext f) γ)) atTop
      (𝓝 (target f γ S)) := by
  obtain ⟨R,hR⟩ := model hf P
  let v := value (ext f) γ
  let A := fun e : ℝ × ℝ => if e ∈ S then allocationOn f γ e else 0
  have hdata (n) : data (ext f) n = data f n := by rw [data,hf.law_ext]
  have hloc (e) (he : e ∈ D) :
      Tendsto (fun i => localMass false f (fit i) (h i) (L i) v e) atTop (𝓝 (A e)) := by
    obtain ⟨hl,ht,hr⟩ := P.partition.proper _ he
    by_cases hs : e ∈ S
    · obtain ⟨F,s,t,M,β,hs',hT,hM,hβ,hpiece⟩ := P.slope _ hs
      obtain ⟨a,B,τ,hB,hτ,hc,ha⟩ := EndpointShort.spacing hpiece ht.le P.pos hs'
      have hmin : 0 < 10*τ := mul_pos (by norm_num) hτ.1
      have hv : ContinuousOn v (Icc e.1 e.2) :=
        hpiece.cont.continuousOn.rpow_const fun y hy => Or.inl (P.pos.trans_le
          (hpiece.lower y hy)).ne'
      have hw (y) (hy : y ∈ Icc e.1 e.2) : 0 ≤ v y :=
        rpow_nonneg (P.pos.trans_le (hpiece.lower y hy)).le _
      have hx := EndpointLimit.mean r.reg r.price r.power P.pos hR.ordered hs' hf hR.slopes
        hT hM hβ hB hmin hpiece ht.le hc ha hv hw r.obs r.near
      rw [identify hpiece ht.le P.pos (fun y hy => ⟨hmin.trans_le (ha y hy).1,(ha y hy).2.2⟩)] at hx
      simpa only [A,ite_eq_left hs,localMass,LocateRaw.mass] using hx
    have hx := LocateRaw.flat (r.extend hf) hR hl hr ht.le (P.flat e he hs) (weight hR hg) false
    simpa only [A,ite_eq_right hs,localMass,LocateRaw.mass,RawTransfer.mean,hdata] using hx
  have hsum := tendsto_finsetSum D hloc
  have he := LocateRaw.split (r.extend hf) hR P.partition (weight hR hg) false
  have he' : Tendsto (fun i => LocateRaw.mass false f (fit i) (h i) (L i) v -
      ∑ e ∈ D, localMass false f (fit i) (h i) (L i) v e) atTop (𝓝 0) := by
    simpa only [localMass,LocateRaw.mass,RawTransfer.mean,hdata,v] using he
  have hA : ∑ e ∈ D, A e = target f γ S := by
    have eq : D.filter (fun e => e ∈ S) = S := by
      ext e
      exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨P.subset h,h⟩⟩
    unfold A
    rw [← Finset.sum_filter,eq]
    rfl
  simpa only [sub_add_cancel,zero_add,hA] using he'.add hsum

end OracleCount.Penalised.Extreme.Fast.LocateLong
