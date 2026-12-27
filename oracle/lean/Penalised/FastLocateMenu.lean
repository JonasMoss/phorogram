module
public import Penalised.FastLocateProbe
public import Penalised.FastEstimator
import Mathlib.Tactic

/-! A measurable comparison fit at each alternative price, retaining the original fit at its own price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateMenu
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}


def menu (α : ℝ) (W z : ℕ → ℝ) (fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins)
    (i : ℕ) (p : ℝ) : (Fin (N i) → ℝ) → Bins :=
  if p = z i then fit i else powerEstimator α (fun _ => W i) (fun _ => p) (N i)

@[simp] theorem same (i : ℕ) : menu α W z fit i (z i) = fit i := ite_eq_left rfl

private theorem nonneg {y : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hy : Tendsto (fun i => y i/L i) atTop (𝓝 1)) : ∀ᶠ i in atTop, 0 ≤ y i := by
  filter_upwards [ShapeSpacing.price hl hy,hl.eventually (eventually_gt_atTop 0)]
    with i hi hp
  exact le_trans (by positivity) hi.1

variable (r : Row N L h W z f α fit)
include r

theorem spec :
    ∀ᶠ i in atTop, ∀ p, 0 ≤ p →
      EventMeas.Observable (menu α W z fit i p) (data f (N i)) ∧
      ∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α p X) (menu α W z fit i p X) := by
  filter_upwards [r.obs,r.near,r.reg.pos_w,r.reg.pos,r.reg.width_eq,
    r.reg.level.eventually (eventually_ge_atTop 1),
    r.reg.h_zero.eventually (gt_mem_nhds zero_lt_one)] with i ho hn hw hh he hl hh'
  have hw' : W i ≤ 1 := by
    rw [he,width]
    exact (mul_le_of_le_one_right hh.le (exp_le_one_iff.mpr (by
      linarith [log_nonneg hl]))).trans hh'.le
  intro p hp
  by_cases hz : p = z i
  · subst p; rw [same]; exact ⟨ho,hn⟩
  obtain ⟨hc,hm⟩ := powerEstimator_spec (n := N i) (w := fun _ => W i)
    (price := fun _ => p) r.power hw hw' hp
  simp only [menu,ite_eq_right hz]
  exact ⟨EventMeas.of_coded hc _,Eventually.of_forall hm⟩

theorem row {y : ℕ → ℝ} (hy : Tendsto (fun i => y i/L i) atTop (𝓝 1)) :
    Row N L h W y f α (fun i => menu α W z fit i (y i)) := by
  have hspec := (spec r).and (nonneg r.reg.level hy)
  exact ⟨r.reg,r.power,hy,hspec.mono fun _ hi => (hi.1 _ hi.2).1,
    hspec.mono fun _ hi => (hi.1 _ hi.2).2⟩

theorem comparison (hf : H1Density f) :
    ∀ᶠ i in atTop, ∀ p, z i + 1 ≤ p →
      paid f α (menu α W z fit i p) (h i) ≤ paid f α (fit i) (h i) + 2*h i := by
  have := hf.prob
  filter_upwards [spec r,r.obs,r.near,r.reg.pos,r.reg.pos_w,nonneg r.reg.level r.price,
    ShapeHeight.eventually_size r.reg zero_lt_one 0,
    (tendsto_natCast_atTop_atTop.comp r.reg.size).eventually (eventually_ge_atTop (1:ℝ))]
    with i hi ho hm hh hw hz hsize hn
  intro p hp
  obtain ⟨ho',hm'⟩ := hi p (by linarith)
  have hd := LocateEmpirical.integrable r.power hn hw hsize.1 ho (hm.mono fun _ hx => hx.valid)
  have hd' := LocateEmpirical.integrable r.power hn hw hsize.1 ho' (hm'.mono fun _ hx => hx.valid)
  simpa only [paid,div_inv_eq_mul,mul_comm] using
    mean_weight_compare (inv_pos.mpr hh) hp hm hm' hd hd'

end OracleCount.Penalised.Extreme.Fast.LocateMenu
