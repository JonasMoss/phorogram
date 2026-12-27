module
public import Penalised.FastSlopeSumExpectation
import Mathlib.Tactic

/-! Simultaneous insertion at pressure precision, with no assumptions about the chosen partition. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumInsertion
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}

/-- One integrable bound, valid simultaneously for every original histogram,
set of prescribed cuts, and bounded additive perturbation. -/
theorem expected (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ,
      Integrable J (ScanPooled.data f (N i)) ∧ (∀ Y, 0 ≤ J Y) ∧
      V i * (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ ε ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), Allows (N i) Y α (A i) (W i) (V i) (J Y) := by
  have := hf.prob
  obtain ⟨M,hmod⟩ := MarkedPieces.model hf P
  obtain ⟨k,hk⟩ := SlopeSumSample.safe reg hf P ha (le_refl 0)
  have hl := P.pos
  have hU := hl.trans_le hmod.ordered
  obtain ⟨C₁,_,hE⟩ := ShapeHeight.eventual_dens reg hl hU (k+8)
  obtain ⟨C₂,_,hR⟩ := ShapePairRate.global_bound reg hl hU 2 hmod.dens hmod.slopes
  have hK := (ShapeHeight.coeff_pos hl hU (k+8)).le
  let c := ShapePairRate.factor 2 l U
  have hc : 0 ≤ c := by unfold c ShapePairRate.factor ShapePairRate.bound; positivity
  let a := SlopeSumInsert.factor α l U M
  let b := SlopeSumMarked.multiplier α U
  have hlog : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have ht := hlog.const_mul c
  rw [mul_zero] at ht
  filter_upwards [hk,hE,hR,ShapeResidual.eventually_ready reg hl hK M α,
    ht.eventually (gt_mem_nhds zero_lt_one),reg.pos_n,
    (tendsto_natCast_atTop_atTop.comp reg.size).eventually (eventually_ge_atTop C₁),
    (vanish reg a b C₂).eventually (gt_mem_nhds he)]
    with i hs hE hR hready hsmall hn hC hε
  obtain ⟨hs,hwidth,_⟩ := hs
  obtain ⟨hP,hG⟩ := hE hmod.dens hmod.slopes
  obtain ⟨Z,hZ,hi,hm,hpack⟩ := hR
  have hL : 1 ≤ V i := by linarith [hs.level]
  have hpos := zero_lt_one.trans_le hL
  change c*(log (V i)/V i) < 1 at hsmall
  rw [← mul_div_assoc,div_lt_iff₀ hpos] at hsmall
  have ht' : V i+c*log (V i) ∈ Icc 0 (2*V i) :=
    ⟨add_nonneg hpos.le (mul_nonneg hc (log_nonneg hL)),by linarith⟩
  let E := ShapeHeight.exceptional (ext f) (N i) (A i) l U (k+8)
  have he' : (ScanPooled.data f (N i)).real E ≤ 1/(N i:ℝ)^(k+7) := by
    unfold ScanPooled.data
    rw [← hf.law_ext]
    refine hP.trans ?_
    change C₁ ≤ (N i:ℝ) at hC
    refine (div_le_div_of_nonneg_right hC (by positivity :
      (0:ℝ) ≤ (N i:ℝ)^(k+8))).trans_eq ?_
    rw [pow_succ' _ (k+7)]
    field_simp
  have hgood : ∀ᵐ Y ∂ScanPooled.data f (N i), Y ∉ E →
      Allows (N i) Y α (A i) (W i) (V i) (2*a/V i^3 + W i*b*Z Y) := by
    unfold ScanPooled.data
    rw [← hf.law_ext]
    filter_upwards [hpack] with Y hy hY
    apply good hmod hready ha hs.width _ (hG Y hY) ht' hy
    linarith only [hwidth, mul_le_mul_of_nonneg_right hs.level hs.width.le,hs.width]
  have hb : 0 ≤ b := by unfold b SlopeSumMarked.multiplier;positivity
  have hi' : Integrable Z (ScanPooled.data f (N i)) := by
    unfold ScanPooled.data;rw [← hf.law_ext];exact hi
  have hm' : (∫ Y, Z Y ∂ScanPooled.data f (N i)) ≤ C₂/(W i*(V i)^3) := by
    unfold ScanPooled.data;rw [← hf.law_ext];exact hm
  obtain ⟨J,hj,hj',hu,hall⟩ := insert_bound hs (SlopeSumInsert.positive hl hU α M) hb
    (ShapeHeight.exceptional_meas ..) he' hi' hZ hm' hgood
  exact ⟨J,hj,hj',hu.trans hε.le,hall⟩


/-- Specialisation in the original doubled score with zero mark. -/
theorem original (hu : Allows n Y α w h L ε) (hp : p ∈ Icc (L/2) (2*L))
    (hG : Spaced w G) (hg : G.card*tileWidth h L ≤ 2)
    (hb : Valid w B) (hl : 0 ≤ L) :
    ∃ C, Valid w C ∧ (∀ x ∈ G, IsKnot C x) ∧
      h*criterion α p Y B ≤ h*criterion α p Y C + ε := by
  obtain ⟨C,hC,hk,hc⟩ := hu _ hp _ hG hg (fun _ => 0) (by simpa) _ hb
  exact ⟨C,hC,hk,by simpa only [marked,add_zero,← criterion_sum] using hc⟩

/-- The charge is in original score units. At the two signs of v use the
same absolute cutoff. The capped criterion is auxiliary. -/
def capped (γ : ℝ) (f : ℝ → ℝ) (h L p v α : ℝ) (Y : Fin n → ℝ) (D : Bins) :=
  let mark := fun e => max (-L) (min L (-v * PressureValue.charge γ f h L Y {e}/h))
  h*criterion α p Y D + h*(∑ e ∈ D, mark e)

theorem clipped (hu : Allows n Y α w h L ε) (hp : p ∈ Icc (L/2) (2*L))
    (hG : Spaced w G) (hg : G.card*tileWidth h L ≤ 2)
    (hb : Valid w B) (hl : 0 ≤ L) (γ : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    ∃ C, Valid w C ∧ (∀ x ∈ G, IsKnot C x) ∧
      capped γ f h L p v α Y B ≤ capped γ f h L p v α Y C + ε := by
  let mark := fun e => max (-L) (min L (-v * PressureValue.charge γ f h L Y {e}/h))
  have hmark : ∀ e, |mark e| ≤ L := fun e =>
    abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  obtain ⟨C,hC,hk,hc⟩ := hu _ hp _ hG hg mark hmark _ hb
  exact ⟨C,hC,hk,by simpa only [marked,Finset.sum_add_distrib,← criterion_sum,mul_add,capped,mark] using hc⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumInsertion
