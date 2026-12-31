module
public import DropCuts.Charge
public import SharpRisk.Positive
import Mathlib.Tactic

/-! The best sub-partition of every fit with a small width and a price that is not too high has risk
at most (C+ε)L in the mean. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth SharpRisk
open Penalised.Extreme.Fast.WienerClock (amp amp_int amp_avg)

variable {W : Path} {θ h : ℝ} {m K : ℕ} {A : Set Path}

theorem charge_int (hA : MeasurableSet A) (hh : 0 < h) (hm : 0 < m) (j : ℕ) : Integrable (charge A θ h m K j) wiener := by
  by_cases hj : j < K
  · have : charge A θ h m K j = fun W => (1+4*θ)*opt (meshRisk W h (j*(m*h))) m+m*θ+
        ∑ k ∈ Finset.range (K+1), (Bad A h m j k).indicator (crude h m j (k+1)) W := by
      ext W; simp only [charge,ite_eq_left hj]
    rw [this]
    exact (((mesh_mean hh hm j).1.const_mul _).add (integrable_const _)).add
      (integrable_finsetSum _ fun k _ => (crude_int hh hm j (k+1)).indicator (bad_measurable hA h m j k))
  · have : charge A θ h m K j = crude h m j 1 := by ext W; simp only [charge,ite_eq_right hj]
    rw [this]; exact crude_int hh hm j 1

theorem charge_mean (hA : MeasurableSet A) (hh : 0 < h) (hm : 0 < m) {j : ℕ} (hj : j < K) {τ : ℝ}
    (hb : ∫ W, ∑ k ∈ Finset.range (K+1), (Bad A h m j k).indicator (crude h m j (k+1)) W ∂wiener ≤ τ) :
    ∫ W, charge A θ h m K j W ∂wiener ≤ (1+4*θ)*modelRisk 1 1 h m+m*θ+τ := by
  obtain ⟨i1,e1⟩ := mesh_mean hh hm j
  have i2 : Integrable (fun W => (1+4*θ)*opt (meshRisk W h (j*(m*h))) m+m*θ) wiener :=
    (i1.const_mul _).add (integrable_const _)
  have i3 : Integrable (fun W => ∑ k ∈ Finset.range (K+1), (Bad A h m j k).indicator (crude h m j (k+1)) W) wiener :=
    integrable_finsetSum _ fun k _ => (crude_int hh hm j (k+1)).indicator (bad_measurable hA h m j k)
  simp only [charge,ite_eq_left hj]
  rw [integral_add i2 i3,integral_add (i1.const_mul _) (integrable_const _),integral_const_mul,e1]
  simp only [integral_const,probReal_univ,one_smul]
  linarith

theorem crude_mean (hh : 0 < h) (hm : 0 < m) (j s : ℕ) : ∫ W, crude h m j s W ∂wiener =
    ((s+2)*(m*h))^3/12+8*(((s+2)*(m*h))*Penalised.Extreme.Fast.WienerClock.moment 2)/h := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have i := (((amp_int (a := j*(m*h)) (d := (s+2)*(m*h)) (by positivity) (by positivity) 2).const_mul 8).div_const h)
  unfold crude
  rw [integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul,integral_div,integral_const_mul,
    amp_avg (by positivity) (by positivity),Real.sq_sqrt (by positivity)]

/-- **Upper bound.** The same η serves for all widths and prices, and Y does not depend on the fit. -/
theorem drop_upper {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ d p : ℝ, 0 < d → 0 ≤ p → d*Real.exp p ≤ η*√(1+p)^3 →
    ∀ᶠ L : ℝ in atTop, ∃ Y : Path → ℝ, Integrable Y wiener ∧ ∫ W, Y W ∂wiener ≤ (sharpC+ε)*L ∧
      ∀ W l, IsFit d p L W l → ∃ l', Drops L l l' ∧ total (risk W 1) l' ≤ Y W := by
  have hC := sharpC_pos
  obtain ⟨⟨⟨m,h⟩,hm,hh⟩,hmh⟩ := exists_lt_of_ciInf_lt (show sharpC < sharpC+ε/8 by linarith)
  simp only at hm hh hmh
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set T := (m:ℝ)*h
  have hT : 0 < T := by positivity
  have hM : modelRisk 1 1 h m ≤ (sharpC+ε/8)*T := ((div_lt_iff₀ hT).mp hmh).le
  set θ := min (1/4) (min (ε*h/8) (ε/(32*(sharpC+ε))))
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1/4 := min_le_left _ _
  have hθ2 : θ ≤ ε*h/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ3 : θ*(32*(sharpC+ε)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hq : 0 < θ*((1-θ)*h)/(4*(1+1/θ)) := by
    have : 0 < 1-θ := by linarith
    positivity
  set ω := √(θ*((1-θ)*h)/(4*(1+1/θ)))
  have hω : 0 < ω := Real.sqrt_pos.mpr hq
  have hω2 : 4*ω^2*(1+1/θ) ≤ θ*((1-θ)*h) := by
    rw [Real.sq_sqrt hq.le]; apply le_of_eq; field_simp
  obtain ⟨β,hβ,hbad⟩ := bad_sum hh hm (show 0 < ε*T/8 by positivity)
  obtain ⟨D,hD,hD0,η,hη,hsite⟩ := site_small hω (show 0 < θ*h by positivity) hβ
  refine ⟨η,hη,fun d p hd hp hdp => ?_⟩
  have hs := hsite d p hd hp hdp h (hD0.trans (by nlinarith))
  set A := Good ω (√(2*p)+√(2*d)*D) d D
  have hA : MeasurableSet A := good_measurable ..
  set M := ((1+2)*T)^3/12+8*(((1+2)*T)*Penalised.Extreme.Fast.WienerClock.moment 2)/h
  filter_upwards [eventually_ge_atTop (2*h),eventually_ge_atTop (2*M/ε)] with L hL hL2
  set K := ⌊(L-2*h)/T⌋₊
  have hK1 : (K:ℝ) ≤ (L-2*h)/T := Nat.floor_le (div_nonneg (by linarith) hT.le)
  have hK2 : (L-2*h)/T < K+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hT] at hK1
  rw [div_lt_iff₀ hT] at hK2
  refine ⟨fun W => ∑ j ∈ Finset.range (K+1), charge A θ h m K j W,
    integrable_finsetSum _ fun j _ => charge_int hA hh hm j,?_,fun W l hf =>
      path_bound hf hd hp hD hθ hθ1 hh hD0 hω2 hω.le le_rfl hm (by linarith) (by linarith)⟩
  rw [integral_finsetSum _ fun j _ => charge_int hA hh hm j,Finset.sum_range_succ]
  have e1 : ∫ W, charge A θ h m K K W ∂wiener = M := by
    have : charge A θ h m K K = crude h m K 1 := by ext W; simp only [charge,ite_eq_right (lt_irrefl K)]
    rw [this,crude_mean hh hm]; simp only [Nat.cast_one,M,T]
  have e2 (j : ℕ) (hj : j ∈ Finset.range K) : ∫ W, charge A θ h m K j W ∂wiener ≤ (sharpC+ε/2)*T := by
    refine (charge_mean hA hh hm (Finset.mem_range.mp hj) (hbad A hA hs j (K+1))).trans ?_
    have a1 : (1+4*θ)*modelRisk 1 1 h m ≤ (1+4*θ)*((sharpC+ε/8)*T) := by gcongr
    have a2 : 4*θ*(sharpC+ε/8) ≤ ε/8 := by nlinarith
    have a3 : 4*θ*(sharpC+ε/8)*T ≤ ε/8*T := by gcongr
    have a4 : (m:ℝ)*θ ≤ m*(ε*h/8) := by gcongr
    have a5 : (m:ℝ)*(ε*h/8) = ε/8*T := by simp only [T]; ring
    linarith
  have e3 := Finset.sum_le_sum e2
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e3
  have e4 : M ≤ ε/2*L := by rw [div_le_iff₀ hε] at hL2; linarith
  have e5 : (K:ℝ)*T*(sharpC+ε/2) ≤ L*(sharpC+ε/2) := by gcongr; linarith
  rw [e1]; linarith

end OracleCount.DropCuts
