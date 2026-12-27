module
public import Penalised.FastWienerBlock
import Mathlib.Tactic

/-! Exact signed block costs before the Brownian clock change. See oracle/notes/price-loss-tilt.md, equation (5), and oracle/notes/response-profile.md, Empirical comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerPhysical
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile LongResponse LossTilt WienerTilt WienerBlock
open scoped Classical

variable {n : ℝ} {L p v k c a s T ε : ℝ} {D : Bins}

def item (L p v k : ℝ) (W : Path) (e : Bin) :=
  L*WienerCost.cubic e + p - √L*xterm W e - Local.noise W e +
    v*k*(WienerCost.cubic e + Local.noise W e/L)

def expense (L p v k : ℝ) (W : Path) (D : Bins) := ∑ e ∈ D, item L p v k W e

theorem terms (a : ℝ) (hs : 0 < s) (W : Path) {e : Bin} (h : 0 ≤ e.1) (he : e.1 < e.2) :
    let r := WienerMap.pair (atTime a s) e
    let V := viewed a s W
    WienerCost.cubic r = s^6*WienerCost.cubic e ∧
      xterm W r = s^3*xterm V e ∧ Local.noise W r = Local.noise V e := by
  have hu (t : ℝ) := WienerAffine.edge a hs t W h he
  have h₀ := hu 0
  have h₁ := hu 1
  have h₂ := hu (-1)
  simp only [Prod.mk.eta,bill,weighted] at h₀ h₁ h₂
  dsimp only
  exact ⟨by linarith only [h₀],by linarith only [h₀,h₁,h₂],by linarith only [h₀,h₁,h₂]⟩

theorem item_eq (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) (a : ℝ) (W : Path)
    {e : Bin} (h : 0 ≤ e.1) (he : e.1 < e.2) :
    let d := spacing L p v k
    let V := look a d W
    item L p v k W (WienerMap.pair (atTime a (√d)) e) =
      d * LossTilt.cost L p v k (WienerCost.cubic e+1-LongResponse.clock L p (v*k)*
        xterm V e) (Local.noise V e) (LossTilt.q L p v k) := by
  let d := spacing L p v k
  have hd : 0 < d := Price.root_pos (by positivity) hc
  have hr := terms a (sqrt_pos.mpr hd) W h he
  dsimp only [viewed] at hr
  have hsqrt : (√d)^3 = √(d^3) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity),← pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt hd.le]
  rw [show (√d)^6 = d^3 by rw [show 6 = 2*3 by decide,pow_mul,sq_sqrt hd.le],
    hsqrt,sq_sqrt hd.le] at hr
  dsimp only
  rw [item,hr.1,hr.2.1,hr.2.2,LossTilt.cost,← mul_assoc (spacing L p v k),
    mul_div_cancel₀ p (show spacing L p v k ≠ 0 from hd.ne')]
  simpa only [mul_one] using LossTilt.dilation hL hp hc (WienerCost.cubic e) 1
    (xterm (look a d W) e) (Local.noise (look a d W) e)

theorem expense_eq (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) (a : ℝ) (W : Path)
    (h : Fits 0 T D) : let d := spacing L p v k
    expense L p v k W (stretch a (√d) D) = d * adjusted L p v k (look a d W) D := by
  have hd : 0 < spacing L p v k := Price.root_pos (by positivity) hc
  have hin : Function.Injective (atTime a (√(spacing L p v k))) := fun x y hxy =>
    mul_left_cancel₀ (by positivity : (√(spacing L p v k))^2 ≠ 0) (add_left_cancel hxy)
  have hi : InjOn (WienerMap.pair (atTime a (√(spacing L p v k)))) ↑D :=
    fun _ _ _ _ he => Prod.ext (hin (congrArg Prod.fst he)) (hin (congrArg Prod.snd he))
  dsimp only [expense,stretch,WienerMap.image,adjusted]
  rw [Finset.sum_image hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ he => item_eq hL hp hc a W
    (h.1.proper _ he).1 (h.1.proper _ he).2.1


/-- An unnormalised block on the original Brownian clock, with all knot
positions allowed in the dilated spacing interval. -/
theorem block (hn : 4 ≤ n) (hL : 4 ≤ L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2)
    (hk : |k| ≤ c) (he : 0 < ε) (ha : 0 ≤ a) :
    let d := spacing L p v k
    ∃ A B : Path → ℝ, Integrable A wiener ∧ Integrable B wiener ∧
      (∀ W D, Fits 0 n D → A W ≤ expense L p v k W (stretch a (√d) D)) ∧
      (∀ W, ∃ D, Fits 0 n D ∧ expense L p v k W (stretch a (√d) D) ≤ B W) ∧
      (n*d)*(phi L p v k - ε) ≤ (∫ W, A W ∂wiener) ∧
      (∫ W, B W ∂wiener) ≤ (n*d)*(phi L p v k + ε + WienerTilt.penalty L v c*K) +
        p*WienerRepair.price := by
  obtain ⟨hl,hq,hc,hd,_⟩ := WienerTilt.range hL hp hv
  obtain ⟨A,B,hi,hj,h₁,h₂,h₃,h₄⟩ := WienerBlock.sandwich hn hL hp hv hk he
  let d := spacing L p v k
  have hs := WienerClock.law ha hd
  refine ⟨fun W => d*A (look a d W),fun W => d*B (look a d W),
    (hs.integrable_comp_of_integrable hi).const_mul d,
    (hs.integrable_comp_of_integrable hj).const_mul d,?_,?_,?_,?_⟩
  · intro W D h
    rw [expense_eq hl hq hc a W h]
    exact mul_le_mul_of_nonneg_left (h₁ _ _ h) hd.le
  · intro W
    obtain ⟨D,h,hd'⟩ := h₂ (look a d W)
    refine ⟨D,h,?_⟩
    rw [expense_eq hl hq hc a W h]
    exact mul_le_mul_of_nonneg_left hd' hd.le
  · rw [integral_const_mul]
    erw [avg hs hi]
    exact le_trans (le_of_eq (by dsimp [d]; ring)) (mul_le_mul_of_nonneg_left h₃ hd.le)
  rw [integral_const_mul]
  erw [avg hs hj]
  refine (mul_le_mul_of_nonneg_left h₄ hd.le).trans_eq ?_
  rw [mul_add (spacing _ _ _ _),← mul_assoc (spacing _ _ _ _) (factor _ _ _ _),
    factor,mul_div_cancel₀ _ hd.ne']
  ring

end OracleCount.Penalised.Extreme.Fast.WienerPhysical
