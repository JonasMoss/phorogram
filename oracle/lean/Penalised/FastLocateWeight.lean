module
public import Penalised.FastLocateEmpirical
import Mathlib.Tactic

/-! At prices asymptotic to L, the expected penalty minus the short-bin loss at the fitting power approaches the long allocation integral. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateWeight
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong MarkedMean LocatePenalty
open scoped Classical

def paid {n : ℕ} (f : ℝ → ℝ) (α : ℝ) (F : (Fin n → ℝ) → Bins) (h : ℝ) :=
  h * ∫ X, penalty α X (F X) ∂data f n

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}
variable {D S : Bins}

theorem replacement (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T) :
    Tendsto (fun i => paid f α (fit i) (h i) -
      (LocateRaw.mass false f (fit i) (h i) (L i) (value f α) +
        LocateRaw.mass true f (fit i) (h i) (L i) (value f α))) atTop (𝓝 0) := by
  have := P.dens.prob
  have hU := P.pos.trans_le P.ordered
  obtain ⟨k,hk⟩ := exists_nat_ge α
  obtain ⟨J,hJ,hpow⟩ := LocatePenalty.lipschitz P.pos U α
  obtain ⟨C,_,hcount⟩ := LocateBudget.bounded r P
  obtain ⟨B,hB,hout⟩ := ShapeHeight.eventual_dens r.reg P.pos hU (k+1)
  let K := ShapeHeight.coeff b U (k+1)
  let R := fun i => ShapeHeight.rate (N i) (W i) K
  let M := J*T + 2*U^α
  have h₀ : Tendsto (fun i => J*R i*C + h i*M + h i*((1+2*U^α)*B)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      ((((ShapeHeight.rate_limit r.reg K).const_mul J).mul_const C).add
        (r.reg.h_zero.mul_const M)).add (r.reg.h_zero.mul_const ((1+2*U^α)*B))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [r.valid,r.reg.pos_w,r.reg.pos,r.obs,hcount,hout,
    ShapeHeight.eventually_size r.reg P.pos 0,
    (tendsto_natCast_atTop_atTop.comp r.reg.size).eventually (eventually_ge_atTop (1:ℝ))]
    with i hd hw hh ho hi htail hw' hn
  change 1 ≤ (N i:ℝ) at hn
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨hprob,hgood⟩ := htail P.dens P.slopes
  let E := ShapeHeight.exceptional f (N i) (W i) b U (k+1)
  let d := h i/L i^6
  let Y := fun X => penalty α X (fit i X) - proxyWeight f α d (fit i X)
  have hy := LocateEmpirical.integrable r.power hn hw hw'.1 ho hd
  have hraw := (LocateLong.weight P r.power).int ho hd hw
  have hz : Integrable Y (data f (N i)) := hy.sub ((hraw false d).add (hraw true d))
  have hnumb := LocateCount.integrable ho hd hw 0 1
  have hT := P.nn
  have hR : 0 ≤ R i := by
    have := ShapeHeight.coeff_pos P.pos hU (k+1)
    unfold R ShapeHeight.rate K
    positivity
  have hbd : |∫ X, Y X ∂data f (N i)| ≤
      J*R i*(∫ X, number (fit i X) 0 1 ∂data f (N i)) + M +
        (1+2*U^α)*(N i:ℝ)^(k+1)*(data f (N i)).real E := by
    refine LocateEmpirical.exceptional (ShapeHeight.exceptional_meas ..) hz hnumb ?_
    filter_upwards [hd] with X hX
    rw [LocateCount.unit hX.1]
    exact ⟨by unfold M; positivity,LocateEmpirical.crude P r.power hk hn hw hw'.1 hX X d,
      fun h => LocatePenalty.compare P r.power hX (hgood _ h) hJ hpow d⟩
  have hE : (1+2*U^α)*(N i:ℝ)^(k+1)*(data f (N i)).real E ≤ (1+2*U^α)*B := by
    exact (mul_le_mul_of_nonneg_left hprob (by positivity)).trans_eq (by field_simp)
  have eq : paid f α (fit i) (h i) -
      (LocateRaw.mass false f (fit i) (h i) (L i) (value f α) +
        LocateRaw.mass true f (fit i) (h i) (L i) (value f α)) =
      h i*(∫ X, Y X ∂data f (N i)) := by
    unfold Y proxyWeight paid LocateRaw.mass RawTransfer.mean
    have ha : Integrable (fun X => proxyWeight f α d (fit i X)) (data f (N i)) :=
      (hraw false d).add (hraw true d)
    unfold proxyWeight at ha
    rw [integral_sub hy ha,integral_add (hraw false d) (hraw true d),mul_sub,mul_add]
  rw [Function.comp_apply,eq,abs_mul,abs_of_pos hh]
  unfold LocateBudget.size at hi
  refine (mul_le_mul_of_nonneg_left hbd hh.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg hJ hR),
    mul_le_mul_of_nonneg_left hE hh.le]

theorem limit (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U) :
    Tendsto (fun i => paid f α (fit i) (h i) -
      MarkedRisk.risk α f (fit i) (h i) (L i)) atTop (𝓝 (LocateLong.target f α S)) := by
  obtain ⟨R,hR⟩ := model hf P
  have hdata (n) : data (ext f) n = data f n := by rw [data,hf.law_ext]
  have hp := replacement (r.extend hf) hR
  simp only [paid,LocateRaw.mass,RawTransfer.mean,hdata] at hp
  have ht := (hp.add (LocateLong.limit r hf P r.power)).sub (LocateShort.limit r hf P r.power)
  rw [zero_add,sub_zero] at ht
  refine ht.congr fun i => ?_
  unfold paid LocateRaw.mass RawTransfer.mean
  ring

end OracleCount.Penalised.Extreme.Fast.LocateWeight
