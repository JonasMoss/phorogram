module
public import Penalised.FastLocateLong
import Mathlib.Tactic

/-! The equality of scaled short risk and weighted short count to first order holds on both sides of the transition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateShort
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong MarkedMean
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}
variable {γ s : ℝ} {D S : Bins}

theorem squeeze {Y : ℕ → ℝ} {B : ℝ} (hb : 0 < B) (he : ∀ ε ∈ Ioc (0:ℝ) 1,
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ i in atTop, |Y i| ≤ ε*B+r i) :
    Tendsto Y atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := min 1 (δ/2/B)
  have hε : ε ∈ Ioc (0:ℝ) 1 := ⟨by unfold ε; positivity,min_le_left ..⟩
  have ht : ε*B ≤ δ/2 := (le_div_iff₀ hb).mp (min_le_right ..)
  obtain ⟨r,hr,h⟩ := he ε hε
  filter_upwards [h,hr.eventually (gt_mem_nhds (half_pos hδ))] with i hi hri
  rw [Real.dist_eq,sub_zero]
  linarith only [ht,hi,hri]

theorem count_le (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T) (p q : ℝ) :
    ∀ᶠ i in atTop, h i*countMean (data f (N i)) (fit i) (h i) (L i) (Icc p q) (fun _ => 1) ≤
      LocateBudget.size f (fit i) (h i) 0 1 := by
  have := P.dens.prob
  filter_upwards [r.reg.pos,r.reg.pos_w,r.obs,r.valid] with i hh hw ho hd
  have hi := MarkedMean.total_int (v := fun _ => 1) (I := Icc p q)
    ho hd hw measurableSet_Icc measurable_const zero_le_one (fun _ _ => by simp) (h i/L i^6)
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hi (LocateCount.integrable ho hd hw 0 1) ?_) hh.le
  filter_upwards [hd] with X hx
  rw [MarkedSum.one,LocateCount.unit hx.1]
  exact Nat.cast_le.mpr (Finset.card_le_card (fun _ he => (mem_bins.mp he).1))

theorem slope (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (hs : 0 < s) (hp : 0 ≤ p) (hq : q ≤ 1) (hst : ShapeSeparation.Steep f p q s) :
    Tendsto (fun i => expected γ f (data f (N i)) (fit i) (h i) (L i) (Ico p q) -
      localMass true f (fit i) (h i) (L i) (value f γ) (p,q)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := bounded r P
  have hU := P.pos.trans_le P.ordered
  refine squeeze (by positivity : 0 < (3+U^γ)*C) ?_
  intro ε he
  obtain ⟨u,hu,happ⟩ := MarkedSlope.approximation r.reg P hg r.power r.price hs hp hq hst
    measurableSet_Ico Ioo_subset_Ico_self Ico_subset_Icc_self r.obs r.near he
  have hu' : Tendsto u atTop (𝓝 0) := by
    refine (hu.div_atTop r.reg.level).congr' ?_
    filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
    rw [mul_div_cancel_left₀ _ hi.ne']
  refine ⟨u,hu',?_⟩
  filter_upwards [hb,happ,count_le r P p q] with i hi hj hk
  rw [short_eq,← mul_assoc ε]
  exact hj.trans (add_le_add (mul_le_mul_of_nonneg_left (hk.trans hi)
    (mul_nonneg he.1.le (by positivity))) le_rfl)

theorem limit (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hg : 0 ≤ γ) :
    Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i) -
      LocateRaw.mass true f (fit i) (h i) (L i) (value (ext f) γ)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := model hf P
  have re := r.extend hf
  let v := value (ext f) γ
  let Y := fun (e : ℝ × ℝ) (i : ℕ) =>
    expected γ (ext f) (data (ext f) (N i)) (fit i) (h i) (L i) (Ico e.1 e.2)
  let X := fun (e : ℝ × ℝ) (i : ℕ) =>
    localMass true (ext f) (fit i) (h i) (L i) v e
  have hloc (e) (he : e ∈ D) : Tendsto (fun i => Y e i-X e i) atTop (𝓝 0) := by
    obtain ⟨hl,ht,hr⟩ := P.partition.proper _ he
    by_cases hs : e ∈ S
    · obtain ⟨F,s,t,M,β,hs',_,_,_,hpiece⟩ := P.slope _ hs
      refine slope re hR hg hs' hl hr ?_
      intro y hy
      refine ⟨_,hpiece.ext_deriv y hy,?_⟩
      rw [← sq_abs (F y)]
      exact pow_le_pow_left₀ hs'.le (hpiece.steep y (Ioo_subset_Icc_self hy)) 2
    have hx : Tendsto (X e) atTop (𝓝 0) :=
      LocateRaw.flat re hR hl hr ht.le (P.flat e he hs) (LocateLong.weight hR hg) true
    have hu := MarkedFlat.negligible re.reg hR hg re.power re.price hl hr
      (P.flat e he hs) measurableSet_Ico Ico_subset_Icc_self re.obs re.near
    have hy : Tendsto (Y e) atTop (𝓝 0) := by
      refine (hu.div_atTop r.reg.level).congr' ?_
      filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
      rw [mul_div_cancel_left₀ _ hi.ne']
    simpa only [sub_zero] using hy.sub hx
  have hs := split_mean re.reg hR hg P.partition re.obs re.valid
  have hu := (tendsto_finsetSum D hloc).sub
    (LocateRaw.split re hR P.partition (LocateLong.weight hR hg) true)
  simp only [Finset.sum_const_zero,sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hs] with i hi
  have hd : data f (N i) = data (ext f) (N i) := by rw [data,data,hf.law_ext]
  unfold MarkedRisk.risk Y X
  rw [Finset.sum_sub_distrib,← hi]
  simp only [localMass,LocateRaw.mass,RawTransfer.mean,hd,v]
  ring

end OracleCount.Penalised.Extreme.Fast.LocateShort
