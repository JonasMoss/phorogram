module
public import BestCount.Event
public import DropCuts.Main
import Mathlib.Tactic

/-! **The loss of least squares bins at the best number of bins.** On [0,L] the data are x²/2+W(x). For every m
take the exact least squares fit with m bins of width at least d. Even at the best m, chosen with the truth known,
the loss per unit of length is about (6^(2/3)/12)·(2 log(1/d))^(2/3), so it is unbounded as d → 0. The proof on
paper is in oracle/notes/least-squares-count.md. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts

variable {W : Path} {d L e ε : ℝ} {m : ℕ} {l : List Bin}

/-- The least loss over all numbers m of bins, where each m has its exact least squares fit. -/
def countRisk (d L : ℝ) (W : Path) : ℝ := sInf {r | ∃ m l, IsBest d L m W l ∧ total (risk W 1) l = r}

/-- With large probability the path is fine. -/
theorem fine_event (he : 0 < e) (he1 : e ≤ 1/100) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
    Sizes e d L (real d) (logs d) ⌈L/real d⌉₊ ∧ ∃ Z : Path → ℝ, Integrable Z wiener ∧ (∀ W, 0 ≤ Z W) ∧
      ∫ W, Z W ∂wiener ≤ ε ∧ ∀ W, Z W < 1 → Fine e d L (real d) (logs d) ⌈L/real d⌉₊ W := by
  obtain ⟨C,hC,hcross⟩ := cross_bound he (by linarith)
  set τ := (ε/16)^2
  have hτ : 0 < τ := by positivity
  have hτs : √τ = ε/16 := Real.sqrt_sq (by positivity)
  filter_upwards [noise_bound he (by linarith) (show 0 < ε/4 by linarith),
    miss_small he (by linarith) (show 0 < 3/4*(e*ε) by positivity),
    logs_tendsto.eventually (eventually_gt_atTop 0),self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    real_tendsto.eventually (eventually_ge_atTop (max 4 (max (1/e) (4*C/ε)))),
    width_logs.eventually_le_const (show 0 < τ/16 by positivity)] with d hN hM Λ0 hd hd4 hH hdH
  have d0 : 0 < d := hd
  have hd4 : 4*d ≤ 1 := by have : d ≤ 1/4 := hd4; linarith
  set H := real d
  set Λ := logs d
  obtain ⟨H4,hH⟩ := max_le_iff.mp hH
  obtain ⟨He,HC⟩ := max_le_iff.mp hH
  have H0 : 0 < H := by linarith
  have H1 : 1 ≤ e*H := by rw [div_le_iff₀ he] at He; linarith
  have HC : 4*C ≤ ε*H := by rw [div_le_iff₀ hε] at HC; linarith
  have cube : H^3 = 6*Λ := real_cube Λ0.le
  filter_upwards [hcross,eventually_ge_atTop H,eventually_gt_atTop 0,eventually_ge_atTop (8*d),
    eventually_ge_atTop (H/e)]
    with L ⟨Y2,i2,p2,m2,b2⟩ hLH L0 hLd hLe
  set r := ⌈L/H⌉₊
  have r1 : L ≤ r*H := by have := Nat.le_ceil (L/H); rwa [div_le_iff₀ H0] at this
  have r2 : r*H ≤ L+H := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ L/H by positivity)).le
    calc r*H ≤ (L/H+1)*H := by gcongr
      _ = _ := by field_simp
  have hP : 0 < H^2*L := by positivity
  have L1 : Λ ≤ e*(H^2*L) := by
    rw [div_le_iff₀ he] at hLe
    have : H^2*H ≤ H^2*(L*e) := by gcongr
    have : 0 < H^3 := by positivity
    linarith
  have z : Sizes e d L H Λ r := ⟨d0,L0,H0,cube,H1,L1,r1,r2⟩
  refine ⟨z,?_⟩
  obtain ⟨Y1,i1,p1,m1,b1⟩ := hN L L0.le
  have h0 : 0 ≤ L/r := by positivity
  set S : Path → ℝ := fun W => ∑ i ∈ Finset.range (r-1), miss √((1-e)*Λ) d (L/r) (1+i) W
  set n := ⌊L/(4*d)⌋₊
  set Q : Path → ℝ := fun W => ∑ i ∈ Finset.range n, quiet τ d i W
  have iS : Integrable S wiener := integrable_finsetSum _ fun i _ => (hM _ h0 _).1
  have iQ : Integrable Q wiener := integrable_finsetSum _ fun i _ => (quiet_mean d0 hτ.le i).1
  have pS (W : Path) : 0 ≤ S W := Finset.sum_nonneg fun i _ => (miss_bounds ..).1
  have pQ (W : Path) : 0 ≤ Q W := Finset.sum_nonneg fun i _ => (quiet_bounds ..).1
  have mS : ∫ W, S W ∂wiener ≤ r*(3/4*(e*ε)) := by
    simp only [S]
    rw [integral_finsetSum _ fun i _ => (hM _ h0 _).1]
    refine (Finset.sum_le_sum fun i _ => (hM _ h0 _).2).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    gcongr; exact Nat.sub_le _ _
  have mQ : ∫ W, Q W ∂wiener ≤ n*(ε/8) := by
    simp only [Q]
    rw [integral_finsetSum _ fun i _ => (quiet_mean d0 hτ.le i).1]
    refine (Finset.sum_le_sum fun i _ => (quiet_mean d0 hτ.le i).2).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hτs]
    exact le_of_eq (by ring)
  have n0 : (0:ℝ) < n := by
    have : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one,one_le_div (by positivity)]; linarith)
    exact_mod_cast this
  set E := e*(H^2*L)
  have hE : 0 < E := by positivity
  have hEL : L ≤ E := by
    have : 1*1*L ≤ (e*H)*H*L := by gcongr; linarith
    simp only [E]; linarith
  have hEC : 4*C*L ≤ ε*E := by
    have : 4*C*1*L ≤ (ε*H)*(e*H)*L := by gcongr
    simp only [E]; linarith
  have hEr : 3*(e*(Λ*r)) ≤ E := by
    have : H^3*r ≤ H^2*(L+L) := by nlinarith [mul_le_mul_of_nonneg_left r2 (sq_nonneg H)]
    rw [cube] at this
    simp only [E]; nlinarith
  refine ⟨fun W => (Y1 W+Y2 W+Λ*S W)/E+2/n*Q W,((((i1.add i2).add (iS.const_mul Λ)).div_const E).add (iQ.const_mul _)),
    fun W => ?_,?_,fun W hW => ?_⟩
  · have := p1 W; have := p2 W; have := pS W; have := pQ W; positivity
  · have a1 : Integrable (fun W => (Y1 W+Y2 W+Λ*S W)/E) wiener := ((i1.add i2).add (iS.const_mul Λ)).div_const E
    have a2 : Integrable (fun W => Y1 W+Y2 W) wiener := i1.add i2
    rw [integral_add a1 (iQ.const_mul _),integral_div,integral_add a2 (iS.const_mul Λ),integral_add i1 i2,
      integral_const_mul,integral_const_mul]
    have t1 : (∫ W, Y1 W ∂wiener+∫ W, Y2 W ∂wiener+Λ*∫ W, S W ∂wiener)/E ≤ 3/4*ε := by
      rw [div_le_iff₀ hE]
      have q1 : Λ*∫ W, S W ∂wiener ≤ Λ*(r*(3/4*(e*ε))) := by gcongr
      have q2 : ε*(3*(e*(Λ*r))) ≤ ε*E := by gcongr
      have q3 : ε/4*L ≤ ε/4*E := by gcongr
      linarith
    have t2 : 2/n*∫ W, Q W ∂wiener ≤ ε/4 := by
      calc 2/n*∫ W, Q W ∂wiener ≤ 2/n*(n*(ε/8)) := by gcongr
        _ = _ := by field_simp; norm_num
    linarith
  · have k0 : 0 ≤ 2/n*Q W := mul_nonneg (by positivity) (pQ W)
    have k1 : 0 ≤ Λ*S W := mul_nonneg Λ0.le (pS W)
    have k2 : 0 ≤ (Y1 W+Y2 W+Λ*S W)/E := div_nonneg (by linarith [p1 W,p2 W]) hE.le
    have k3 : (Y1 W+Y2 W+Λ*S W)/E < 1 := by simp only at hW; linarith
    have k4 : 2/n*Q W < 1 := by simp only at hW; linarith
    rw [div_lt_one hE] at k3
    rw [div_mul_eq_mul_div,div_lt_one n0] at k4
    have hX (l : List Bin) (hl : BestWidth.Wide d 0 L l) :
        |2*total (cross W 1) l| ≤ e*total (Penalised.Local.bias 1) l+e*(H^2*L) :=
      (b2 W d l d0 hl).trans (by linarith [p1 W])
    refine ⟨fun l hl => (b1 W l hl).trans (by linarith [p2 W]),hX,fun j hj => ?_,fun m h1 h2 => ?_⟩
    · exact few_of z he1 hd4 H4 hLH hX (by linarith [p1 W,p2 W]) hj
    · exact many_of z he1 hd4 hLd hτ hdH hX k4.le h1 h2

theorem risk_nonneg' (hd : 0 < d) (h : BestWidth.Wide d 0 L l) : 0 ≤ total (risk W 1) l := by
  rw [risk_parts]; exact add_nonneg (bias_nonneg hd h) (Wide.noise_nonneg hd h)

theorem countRisk_le (hd : 0 < d) (h : IsBest d L m W l) : countRisk d L W ≤ total (risk W 1) l :=
  csInf_le ⟨0,by rintro _ ⟨m,l,h,rfl⟩; exact risk_nonneg' hd h.1⟩ ⟨m,l,h,rfl⟩

/-- The constant of the theorem is (6Λ)^(2/3)/12. -/
theorem real_sq (h : 0 ≤ logs d) : real d^2 = 6^(2/3:ℝ)*logs d^(2/3:ℝ) := by
  unfold real
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),Real.mul_rpow (by norm_num) h]; norm_num

/-- **The best number of bins.** For small least widths d and then long intervals, the least loss over all
numbers of bins, each with its exact least squares fit, is (6^(2/3)/12)(2 log(1/d))^(2/3) per unit of length,
up to a factor near 1 and with probability near 1. -/
theorem best_count (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
    wiener {W | ε ≤ |countRisk d L W/((2*Real.log (1/d))^(2/3:ℝ)*L)-6^(2/3:ℝ)/12|} ≤ ENNReal.ofReal ε := by
  set c : ℝ := 6^(2/3:ℝ)
  have c0 : 0 < c := by positivity
  set t := min (1/20) (ε/(4*c))
  have t0 : 0 < t := by simp only [t]; positivity
  have t1 : t ≤ 1/20 := min_le_left _ _
  have t2 : c*t ≤ ε/4 := by
    have : t ≤ ε/(4*c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set e := min (t^4) (t^2/100)
  have e0 : 0 < e := by simp only [e]; positivity
  have e1 : e ≤ t^2/100 := min_le_right _ _
  have e2 : e ≤ t^4 := min_le_left _ _
  have e3 : e ≤ 1/100 := by nlinarith
  filter_upwards [fine_event e0 e3 hε,logs_tendsto.eventually (eventually_gt_atTop 0),self_mem_nhdsWithin] with d h1 Λ0 hd
  have d0 : 0 < d := hd
  filter_upwards [h1,eventually_ge_atTop d] with L ⟨z,Z,iZ,pZ,mZ,hZ⟩ hL
  have L0 := z.L0
  have main (W : Path) (hW : Z W < 1) : |countRisk d L W/((2*Real.log (1/d))^(2/3:ℝ)*L)-c/12| < ε := by
    have f := hZ W hW
    obtain ⟨l,hl⟩ := exists_fit d0 hL ((1+t)^3*logs d) W
    have up := (countRisk_le d0 (fit_best hl)).trans (upper_det z f e0 t0 t1 e2 hl)
    have low : (1/12-t)*(real d^2*L) ≤ countRisk d L W := by
      refine le_csInf ⟨_,_,l,fit_best hl,rfl⟩ ?_
      rintro _ ⟨m,k,hk,rfl⟩
      refine lower_det z f e0 e3 (y := 1-t) (by linarith) (by linarith) (by nlinarith) ?_ hk
      have := lower_choice t0 (by linarith); linarith
    rw [real_sq Λ0.le] at up low
    have q : 0 < logs d^(2/3:ℝ)*L := by positivity
    change |countRisk d L W/(logs d^(2/3:ℝ)*L)-c/12| < ε
    have a1 : countRisk d L W/(logs d^(2/3:ℝ)*L) ≤ c*(1/12+2*t) := by rw [div_le_iff₀ q]; linarith
    have a2 : c*(1/12-t) ≤ countRisk d L W/(logs d^(2/3:ℝ)*L) := by rw [le_div_iff₀ q]; linarith
    rw [abs_lt]; constructor <;> linarith
  have hsub : {W | ε ≤ |countRisk d L W/((2*Real.log (1/d))^(2/3:ℝ)*L)-c/12|} ⊆ {W | 1 ≤ Z W} := fun W hW => by
    by_contra hc
    exact absurd (main W (not_le.mp hc)) (not_lt.mpr hW)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ pZ) iZ 1
  linarith

end OracleCount.BestCount
