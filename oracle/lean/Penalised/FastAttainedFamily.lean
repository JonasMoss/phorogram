module
public import Penalised.FastAttainedPrice
import Mathlib.Tactic

/-! Expected loss over a family of fits indexed by deterministic price. No regularity in the price variable or attainment of a finite-sample infimum is needed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedFamily
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit AttainedTrial AttainedRisk AttainedGlobal MarkedResponse CurveAudit AttainedPrice
open scoped Classical

structure Family (N : ℕ → ℕ) (L h W : ℕ → ℝ) (f : ℝ → ℝ) (α : ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) : Prop where
  reg : Regime atTop N L h W
  power : 0 ≤ α
  spec : ∀ᶠ i in atTop, ∀ p, 0 ≤ p →
    EventMeas.Observable (E i p) (data f (N i)) ∧
    ∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α p X) (E i p X)

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

theorem exists_family (reg : Regime atTop N L h W) (ha : 0 ≤ α) (f : ℝ → ℝ) :
    ∃ E, Family N L h W f α E := by
  refine ⟨fun i p => powerEstimator α (fun _ => W i) (fun _ => p) (N i),reg,ha,?_⟩
  filter_upwards [reg.pos_w,reg.pos,reg.width_eq,reg.level.eventually (eventually_ge_atTop 1),
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one)] with i hw hh he hl hh' p hp
  have hu : W i ≤ 1 := by
    rw [he,ScanBlocks.width]
    exact (mul_le_of_le_one_right hh.le (exp_le_one_iff.mpr (by
      linarith [log_nonneg hl]))).trans hh'.le
  obtain ⟨hc,hm⟩ := powerEstimator_spec (n := N i) (w := fun _ => W i)
    (price := fun _ => p) ha hw hu hp
  exact ⟨EventMeas.of_coded hc _,Eventually.of_forall hm⟩

def prices (L : ℕ → ℝ) (t : ℝ) (i : ℕ) := EndpointPrice.price (L i) t
def usePrice (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (z : ℕ → ℝ) (i : ℕ) := E i (z i)
def riskAt (γ : ℝ) (f : ℝ → ℝ) (h : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (i : ℕ) (p : ℝ) := full γ f (E i p) (h i)
def best (γ : ℝ) (f : ℝ → ℝ) (h : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (i : ℕ) :=
  sInf (riskAt γ f h E i '' Ici 0)
def scaledGap (γ : ℝ) (f : ℝ → ℝ) (h L : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (z : ℕ → ℝ) (i : ℕ) :=
  L i * (riskAt γ f h E i (z i) - best γ f h E i)

theorem prices_nn (hl : Tendsto L atTop atTop) (t : ℝ) : ∀ᶠ i in atTop, 0 ≤ prices L t i := by
  filter_upwards [ShapeSpacing.price hl (price_ratio hl t),hl.eventually (eventually_gt_atTop 0)]
    with i hi hp
  exact le_trans (by positivity) hi.1

theorem trial (r : Family N L h W f α E) (hz : ∀ᶠ i in atTop, 0 ≤ z i) :
    Trial N L h W z f α (usePrice E z) :=
  ⟨r.reg,r.power,hz,(r.spec.and hz).mono fun _ a => (a.1 _ a.2).1,
    (r.spec.and hz).mono fun _ a => (a.1 _ a.2).2⟩

theorem approx (γ : ℝ) (f : ℝ → ℝ) (h L : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (hl : Tendsto L atTop atTop) :
    ∃ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) ∧ ∀ᶠ i in atTop, scaledGap γ f h L E z i < 1/L i := by
  have ha (i) : ∃ p ≥ 0, riskAt γ f h E i p < best γ f h E i + 1/(max 1 (L i))^2 := by
    have hn := (nonempty_Ici (a := (0:ℝ))).image (riskAt γ f h E i)
    obtain ⟨_,⟨p,hp,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hn
      (lt_add_of_pos_right _ (show 0 < 1/(max 1 (L i))^2 by positivity))
    exact ⟨p,hp,ht⟩
  choose z hz ht using ha
  refine ⟨z,Eventually.of_forall hz,?_⟩
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with i hi
  have hp := zero_lt_one.trans_le hi
  have hb := ht i
  rw [max_eq_right hi] at hb
  rw [scaledGap,mul_comm,← lt_div_iff₀ hp,← div_mul_eq_div_div,← sq]
  linarith only [hb]

theorem lower (r : Family N L h W f α E) (hf : H1Density f)
    (P : Conditions f D S b U) (hg : 0 ≤ γ) :
    ∀ᶠ i in atTop, ∀ p ≥ 0, best γ f h E i ≤ riskAt γ f h E i p := by
  obtain ⟨_,H⟩ := model hf P
  filter_upwards [r.spec,r.reg.size.eventually (eventually_ge_atTop 2)] with i hi hn p hp
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hp)
  rintro _ ⟨q,hq,rfl⟩
  unfold riskAt full
  apply mul_nonneg (sq_nonneg _)
  apply integral_nonneg_of_ae
  filter_upwards [(hi q hq).2] with X hx
  exact Finset.sum_nonneg fun e he => MarkedCrude.nonneg H.positive hg hn (hx.valid.1.proper e he)

end OracleCount.Penalised.Extreme.Fast.AttainedFamily
