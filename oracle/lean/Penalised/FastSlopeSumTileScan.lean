module
public import Penalised.FastSlopeSumTrial
import Mathlib.Tactic

/-! Sharp scan caps on a complete slope tile, including pairs whose outer endpoints can leave the tile. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTileScan
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {j : ℕ}

theorem cover (hh : 0 < h) (hl : 1 ≤ L) (x : ℝ) :
    ∃ I : Bins, (I.card:ℝ) ≤ 6*L^4 ∧
      (∀ d ∈ I, x ≤ d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ x+tileWidth h L ∧ d.2-d.1 ≤ h) ∧
      ∀ z ∈ Icc x (x+tileWidth h L), ∃ d ∈ I, z ∈ Icc d.1 d.2 := by
  let y := x+tileWidth h L
  have h₀ := one_le_pow₀ hl (n := 4)
  have h₁ : h ≤ tileWidth h L := le_mul_of_one_le_right hh.le h₀
  obtain ⟨I,hI,hs,hm⟩ := SlopeSumRefine.patch (e := (x,y)) (w := h/4)
    (by positivity) (by linarith : 4*(h/4) ≤ h) (by dsimp [y];linarith)
  refine ⟨insert (y,y) I,?_,?_,?_⟩
  · have hi : ((insert (y,y) I).card:ℝ) ≤ I.card+1 := by exact_mod_cast Finset.card_insert_le ..
    have he : 4*(y-x)/h = 4*L^4 := by unfold y tileWidth; field_simp; ring
    change (I.card:ℝ) ≤ 1+4*(y-x)/h at hm
    linarith
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl|hd
    · dsimp [y];exact ⟨by linarith,le_rfl,le_rfl,by linarith⟩
    obtain ⟨ha,ht,hb⟩ := hI.1.proper _ hd
    exact ⟨ha,ht.le,hb,hs _ hd⟩
  intro z hz
  rcases hz.2.eq_or_lt with rfl|ht
  · exact ⟨(y,y),Finset.mem_insert_self ..,le_rfl,le_rfl⟩
  obtain ⟨d,hd,hz⟩ := hI.1.covers z ⟨hz.1,ht⟩
  exact ⟨d,Finset.mem_insert_of_mem hd,hz.1,hz.2.le⟩

theorem gather [IsFiniteMeasure ν] (hh : 0 < h) (hl : 1 ≤ L) (hw : 0 < w)
    (hu : 3*u ≤ 1) (hx : 0 ≤ x) (hy : x+tileWidth h L ≤ 1) (hK : 0 ≤ K)
    (hs : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ h →
      ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ ν.real E ≤ K ∧
        ∀ Y ∉ E, ShapeLocalPair.Good Q Y w u p q T) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ ν.real E ≤ 6*L^4*K ∧
      ∀ Y ∉ E, ShapeLocalPair.Good Q Y w u x (x+tileWidth h L) T := by
  obtain ⟨I,hI,hi,hc⟩ := cover hh hl x
  choose! E hE hm hg using fun d hd => hs d.1 d.2 (hx.trans (hi d hd).1)
    (hi d hd).2.1 ((hi d hd).2.2.1.trans hy) (hi d hd).2.2.2
  refine ⟨⋃ d ∈ I, E d,MeasurableSet.biUnion I.finite_toSet.countable hE,?_,?_⟩
  · have hp := Finset.sum_le_sum hm
    rw [Finset.sum_const,nsmul_eq_mul] at hp
    exact (measureReal_biUnion_finset_le _ _).trans
      (hp.trans (mul_le_mul_of_nonneg_right hI hK))
  intro Y hY
  apply ShapeLocalPair.of_pairs hw hu hx hy
  intro e he ht
  obtain ⟨d,hd,hz⟩ := hc _ ht
  exact (hg d hd Y (fun h => hY (mem_iUnion₂.mpr ⟨d,hd,h⟩))).1 e he hz


theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (j : ℕ) :
    ∃ C > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ i in atTop, V i+C*log (V i) ≤ 2*V i ∧
      ∀ x, 0 ≤ x → x+tileWidth (W i) (V i) ≤ 1 →
        ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
          (ScanPooled.data f (N i)).real E ≤ M/(V i)^j ∧ ∀ Y ∉ E,
          ShapeLocalPair.Good (densLaw (ext f)) Y (A i) (W i*(V i)^3)
            x (x+tileWidth (W i) (V i)) (V i+C*log (V i)) := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hl := P.pos
  have hU := hl.trans_le hm.ordered
  obtain ⟨M,hM,hR⟩ := ShapePairRate.windows reg hl hU zero_le_one (j+3) hm.dens hm.slopes
  let c := ShapePairRate.factor (j+3) l U
  have hc : 0 < c := by unfold c ShapePairRate.factor ShapePairRate.bound; positivity
  have hlog : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have ht := hlog.const_mul c
  have hu : Tendsto (fun i => W i*(V i)^3) atTop (𝓝 0) := by
    simpa only [rpow_one,rpow_natCast] using reg.h_pow zero_lt_one (↑(3:ℕ))
  rw [mul_zero] at ht
  refine ⟨c,hc,6*M,by positivity,?_⟩
  filter_upwards [hR,reg.pos,reg.pos_w,reg.level.eventually (eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds zero_lt_one),hu.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))] with i hi hh hw hv hs hu
  have hp := zero_lt_one.trans_le hv
  change c*(log (V i)/V i) < 1 at hs
  rw [← mul_div_assoc,div_lt_iff₀ hp] at hs
  refine ⟨by linarith,?_⟩
  intro x hx hy
  have := hm.dens.prob
  unfold ScanPooled.data
  rw [← hf.law_ext]
  simp only [one_mul] at hi
  obtain ⟨E,hE,hm',hg⟩ := gather hh hv hw (by linarith : 3*(W i*(V i)^3) ≤ 1)
    hx hy (by positivity) hi
  refine ⟨E,hE,hm'.trans_eq ?_,hg⟩
  rw [show j+3+1 = j+4 by omega,pow_add]
  field_simp

end OracleCount.Penalised.Extreme.Fast.SlopeSumTileScan
