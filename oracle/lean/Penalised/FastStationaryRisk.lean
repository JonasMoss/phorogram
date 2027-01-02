module
public import Penalised.FastStationaryWindow
import Mathlib.Tactic

/-! A simultaneous bound for all bins touching an adaptive window, measured in units of h²/L. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryRisk
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumUnion SlopeSumLoss StationaryGeometry ShapePacking ShapeSparse ShapeResidual StationaryCost StationaryWindow
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

variable {k : ℕ} {z : ℝ} {d : ℝ × ℝ}

/-- Includes the full loss on each intersecting bin, with the original
power-dependent smoothing. The factor h*n equals L/h². -/
def risk (f : ℝ → ℝ) (γ h : ℝ) (Y : Fin n → ℝ) (B : Bins) (d : ℝ × ℝ) :=
  h * ∑ e ∈ meets B d, (n:ℝ)*MarkedBase.cell γ (ext f) Y e

def size (d : ℝ × ℝ) (h L a : ℝ) := h*L+4*L*(d.2-d.1)/a

theorem size_pos (hd : Window f d T L a s) (hh : 0 < h) (hl : 0 < L) :
    0 < size d h L a := by
  have := sub_pos.mpr hd.inside.2.1
  have := zero_lt_one.trans_le hd.scale.1
  unfold size
  positivity

theorem nonneg (P : MarkedCell.Model (ext f) g l U T) (hg : 0 ≤ γ)
    (hn : 2 ≤ n) (hh : 0 < h) (hb : Valid w B) (Y : Fin n → ℝ) (d : ℝ × ℝ) :
    0 ≤ risk f γ h Y B d := by
  refine mul_nonneg hh.le (Finset.sum_nonneg fun e he => mul_nonneg (Nat.cast_nonneg _) ?_)
  exact MarkedCrude.nonneg P.positive hg hn (hb.1.proper e (Finset.mem_filter.mp he).1)

theorem crude (H : Safe n k f α γ w h L) (hv : v ∈ Icc (0:ℝ) (2*L))
    (hb : NearMax w 1 (criterion α v Y) B) (d : ℝ × ℝ) :
    risk f γ h Y B d ≤ h*((n:ℝ)*L+2*(n:ℝ)^(k+3)) := by
  have hsub : meets B d ⊆ B := Finset.filter_subset _ _
  have hC := SlopeSumSelected.always H (K := 1) le_rfl (R := 0) le_rfl Y v hv B hb _ hsub
  rw [one_mul,zero_add] at hC
  have ht := (Finset.sum_le_sum hb.valid.2).trans
    (lengths hb.valid.1.proper (SlopeSumLoss.inside hb.valid (Finset.Subset.refl B) H.width))
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  have hm : ((meets B d).card:ℝ) ≤ n := le_trans (by exact_mod_cast Finset.card_le_card hsub)
    ((mul_le_mul_iff_left₀ H.width).mp (ht.trans H.dense))
  exact mul_le_mul_of_nonneg_left (hC.trans
    (add_le_add (mul_le_mul_of_nonneg_right hm (by linarith [H.level])) le_rfl)) H.small.1.le

theorem bounded (H : Sample (ext f) g l U w h L K α v Y B)
    (hr : ShapeResidual.Ready n w K α l T h L) (hT : 0 ≤ T)
    (hu : 1/(l/2)^α ≤ L) (hpack : Packing (densLaw (ext f)) w (h*L^3) z Y R)
    (hz : z ∈ Icc (0:ℝ) (101/100*L)) (hv : v ∈ Icc (98/100*L) (2*L))
    (hw : 4*w ≤ h*L^3) (hR : 0 ≤ R) (hM : 0 < M)
    (hsel : ∀ Z, 0 ≤ Z → Global (densLaw (ext f)) w (2*L) Y Z →
      ∀ C ⊆ B, (∑ e ∈ C, (n:ℝ)*MarkedBase.cell γ (ext f) Y e) ≤ M*(C.card*L+Z))
    (hd : Window (ext f) d T L a s) :
    risk f γ h Y B d ≤ M*StationaryWindow.factor l T*size d h L a +
      M*((StationaryWindow.factor l T+1)*(h*R) + 8/L^2) := by
  have hh := hr.pos
  have hL := zero_lt_one.trans_le H.level
  have ha := zero_lt_one.trans_le hd.scale.1
  have hn := StationaryWindow.count H hr hT hu hpack hz hv hR hd
  have ht := SlopeSumWide.widen
    (remove_cutoff H.dens H.slopes H.positive H.size H.width hw hz.1 hpack)
    (show z ≤ 2*L by linarith [hz.2])
  have hs := hsel _ (add_nonneg hR (div_nonneg (by linarith [hz.1]) (by positivity)))
    ht (meets B d) (Finset.filter_subset _ _)
  have hZ : 4*z/(h*L^3) ≤ 8*L/(h*L^3) :=
    div_le_div_of_nonneg_right (by linarith [hz.2]) (by positivity)
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hn hL.le) (add_le_add le_rfl hZ)) hM.le)) hh.le).trans_eq ?_
  unfold size
  field_simp
  ring

end OracleCount.Penalised.Extreme.Fast.StationaryRisk
