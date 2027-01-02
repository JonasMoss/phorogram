module
public import Penalised.FastMarkedTransfer
import Mathlib.Tactic

/-! Short bins starting in a successful slope tile have standardized square close to L. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedWindow
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate RawLattice
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ s α p q ε : ℝ} {J : Set ℝ}
  {N : ℕ → ℕ} {V Y W Z : ℕ → ℝ}

theorem sandwich (hL : Tendsto V atTop atTop) (hz : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (C K : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x, Z i-K ≤ x → x ≤ V i+C*log (V i) → |(V i)⁻¹*x-1| ≤ ε := by
  have hlo := hz.sub (tendsto_const_nhds (x := K) |>.div_atTop hL)
  have hl : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hhi := (hl.const_mul C).const_add 1
  rw [sub_zero] at hlo
  rw [mul_zero,add_zero] at hhi
  filter_upwards [hlo.eventually (lt_mem_nhds (sub_lt_self 1 he)),
    hhi.eventually (gt_mem_nhds (lt_add_of_pos_right 1 he)),
    hL.eventually (eventually_gt_atTop 0)] with i hlo hhi hL x hx hy
  have h₁ := div_le_div_of_nonneg_right hx hL.le
  have h₂ := div_le_div_of_nonneg_right hy hL.le
  rw [sub_div] at h₁
  rw [add_div,div_self hL.ne',mul_div_assoc] at h₂
  rw [← div_eq_inv_mul,abs_le]
  constructor <;> linarith only [h₁,h₂,hlo,hhi]

theorem uniform (reg : Regime atTop N V Y W) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (ha : 0 ≤ α) (hz : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (hs : 0 < s) (hp : 0 ≤ p) (hq : q ≤ 1) (hf : ShapeSeparation.Steep f p q s)
    (hj : Ioo p q ⊆ J) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ k ∈ eligible (Y i) 1 0 p q B,
      ∃ E : Set (Fin (N i) → ℝ), (data f (N i)).real E ≤ C/(V i)^6 ∧
      ∀ X ∉ E, ∀ D, NearMax (W i) 1 (criterion α (Z i) X) D →
        ∀ e ∈ D, e.2-e.1 ≤ Y i/V i^6 →
        e.1 ∈ Icc (RawClip.a (Y i) 1 0 p k) (RawClip.b (Y i) 1 0 q k) →
        |MarkedSum.delta γ f (fun x => (f x)^γ) X (V i) J e| ≤ ε*(3+U^γ) := by
  obtain ⟨B,hB,hgeo⟩ := ShapeIsolate.uniform reg ha P.pos P.ordered hs P.dens P.slopes
  have hB' := zero_lt_one.trans_le hB
  let A := 32*B
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨δ,_,C,hC,hsite⟩ := hgeo (2*A+1) T (by positivity) P.nn
  refine ⟨A+1,by positivity,C,hC,?_⟩
  filter_upwards [reg.pos,reg.level.eventually (eventually_ge_atTop 1),hsite,
    ShapeSpacing.price reg.level hz,sandwich reg.level hz C (7+ShapeIsolate.slack α b) he.1,
    MarkedCell.uniform reg P hg (ShapeHeight.coeff b U 6) he.1]
    with i hh hl hi hprice hsand hacc k hk
  let y := EventPhase.origin (Y i) 1 0 k
  let l := y - A*Y i
  let r := y + Y i*1 + A*Y i
  have hk' := (mem_eligible.mp hk).2
  have hl' : p < l := by unfold l y; linarith only [hk'.1,hh]
  have hr' : r < q := by unfold r y; linarith only [hk'.2,hh]
  have hw : l ≤ r := by unfold l r; linarith only [hh,mul_pos hA hh]
  have h1 := hp.trans hl'.le
  have h2 := hr'.le.trans hq
  obtain ⟨E,_,hE,hgood⟩ := hi.2 l r h1 hw h2 (by unfold r l; linarith only)
    (fun x hx => hf x (Ioo_subset_Ioo hl'.le hr'.le hx)) (fun x hx z hz' =>
      P.lip x (Icc_subset_Icc h1 h2 hx) z (Icc_subset_Icc h1 h2 hz'))
  refine ⟨E,hE,fun X hx D hd e hd' hshort ht => ?_⟩
  obtain ⟨ha',hb'⟩ := RawClip.eligible_eq hk' hh (by positivity)
  rw [ha',hb'] at ht
  change e.1 ∈ Icc y (y+Y i*1) at ht
  obtain ⟨hgood,hshape⟩ := hgood X hx
  have hlo : l ≤ e.1-32*(B*Y i) := by unfold l A; linarith only [ht.1]
  have hhi : e.1+32*(B*Y i) ≤ r := by unfold r A; linarith only [ht.2]
  have hpad : Y i ≤ 32*(B*Y i) := by linarith only [hh,mul_le_mul_of_nonneg_right hB hh.le]
  have hleft : l ≤ e.1 := by linarith only [hlo,hpad,hh]
  have hright : e.1 < r := by linarith only [hhi,hpad,hh]
  have hw' := hd.valid.2 _ hd'
  have hin := hd.valid.1.proper _ hd'
  refine MarkedSum.good P hg (hacc X hgood.heights) hin hw' hshort
    (hj ⟨hl'.trans_le hleft,hright.trans hr'⟩) ⟨he.1.le,he.2⟩ ?_
  rcases hshape hprice hd _ _ hd' _ (left_mem_Icc.mpr hin.2.1.le) hlo hhi with h|h
  · exact (hi.1.not_ge (h.1.trans hshort)).elim
  have hlen := hshort.trans (div_le_self hh.le (one_le_pow₀ hl))
  exact hsand _ h.2.1 (hgood.sharp.2 _ _ hleft (by linarith only [hlen,hhi,hpad]) hw'
    (hlen.trans (le_mul_of_one_le_right hh.le (one_le_pow₀ hl))))

end OracleCount.Penalised.Extreme.Fast.MarkedWindow
