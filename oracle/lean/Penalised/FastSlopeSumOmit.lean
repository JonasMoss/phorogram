module
public import Penalised.FastSlopeSumGaps
import Mathlib.Tactic

/-! The positive omitted charges on slopes pay for their own clipping threshold or count toward a vanishing gap allowance. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOmit
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss SlopeSumSelected SlopeSumTiling SlopeSumBounds SlopeSumGrid SlopeSumMask SlopeSumGaps SlopeSumMissed
open SlopeSumUnion
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

def outsideCharge (S : Bins) (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ) (Y : Fin n → ℝ) (B : Bins) :=
  ∑ e ∈ B, if onSlope S e then 0 else PressureValue.charge γ f h L Y {e}

theorem nonneg (H : Safe n k f α γ w h L) (he : Bias.Inside e) (G : Finset ℝ)
    (Y : Fin n → ℝ) :
    0 ≤ omitted G γ f h L Y e := by
  unfold omitted
  split
  · exact le_max_right ..
  exact SlopeSumClip.cell_nonneg H he Y

theorem scale (H : Safe n k f α γ w h L) (he : Bias.Inside e) (hc : (n:ℝ)*h^3 = L)
    (Y : Fin n → ℝ) :
    L * PressureValue.charge γ f h L Y {e} ≤ h*((n:ℝ)*MarkedBase.cell γ (ext f) Y e) := by
  have hh := H.small.1
  rw [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton]
  split
  · rw [← hc]
    exact le_of_eq (by unfold MarkedBase.cell; field_simp)
  rw [mul_zero,mul_zero]
  exact mul_nonneg hh.le (mul_nonneg (Nat.cast_nonneg _) (MarkedCrude.nonneg
    (fun x hx => (H.values x hx).1) H.loss H.sample he))

theorem long (hp : 0 < omitted G γ f h L Y e) (hn : ¬covered G (tileWidth h L) e) :
    h/L^6 ≤ e.2-e.1 := by
  by_contra! he
  simp only [omitted,hn,↓reduceIte,PressureValue.charge,powerLoss,longs,Finset.sum_filter,
    Finset.sum_singleton,he.le,not_true_eq_false,mul_zero,lt_self_iff_false] at hp

theorem chosen (H : Safe n k f α γ w h L) (P : Conditions f D S l U)
    (hc : (n:ℝ)*h^3 = L) (hK : 1 ≤ K) (hk : K ≤ L)
    (hr : SlopeSumSelected.Limit f S α γ w L K Y R)
    (hv : v ∈ Icc (0:ℝ) (2*L)) (hb : NearMax w 1 (criterion α v Y) B)
    (hg : Tiling G S (tileWidth h L)) (hd : C ⊆ B)
    (hx : ∀ e ∈ C, onSlope S e) (ho : ∀ e ∈ C, 0 < omitted G γ f h L Y e) :
    L * (∑ e ∈ C, omitted G γ f h L Y e) ≤ K*(fee S h L + h*R) := by
  let m := covered G (tileWidth h L)
  have hh := H.small.1
  have hl := zero_lt_one.trans_le (hK.trans hk)
  have hsum (e) (he : e ∈ C) :
      L * omitted G γ f h L Y e + (if m e then h*(K*L) else 0) ≤
        h*((n:ℝ)*MarkedBase.cell γ (ext f) Y e) := by
    refine le_trans ?_ (scale H (hb.valid.1.proper _ (hd he)) hc Y)
    have hp := ho _ he
    by_cases hm : m e
    · unfold m at hm ⊢
      rw [ite_eq_left hm]
      simp only [omitted,hm,↓reduceIte] at hp ⊢
      rw [max_eq_left ((lt_max_iff.mp hp).resolve_right (lt_irrefl _)).le]
      linarith only [mul_le_mul_of_nonneg_right hk (mul_pos hh hl).le]
    unfold m at hm ⊢
    simp only [omitted,hm,↓reduceIte,add_zero,le_refl]
  have hbound := (Finset.sum_le_sum hsum)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at hbound
  have he := mul_le_mul_of_nonneg_left (hr v hv B hb C hd hx) hh.le
  have hgap := SlopeSumGaps.count P hg hh hl hb.valid H.width (C := C.filter fun e => ¬m e)
    (fun _ he => hd (Finset.mem_filter.mp he).1)
    (fun e he => hx e (Finset.mem_filter.mp he).1) (fun _ he => (Finset.mem_filter.mp he).2)
    (fun e he => long (ho e (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2)
  have hcard : ((C.filter m).card:ℝ) + (C.filter (fun e => ¬m e)).card = C.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := C) m
  linarith only [hbound,he,mul_le_mul_of_nonneg_left hgap (zero_lt_one.trans_le hK).le,
    congrArg (fun x => h*(K*L)*x) hcard]


theorem compare (H : Safe n k f α γ w h L) (P : Conditions f D S l U)
    (hc : (n:ℝ)*h^3 = L) (hK : 1 ≤ K) (hk : K ≤ L)
    (hr : SlopeSumSelected.Limit f S α γ w L K Y R)
    (hv : v ∈ Icc (0:ℝ) (2*L)) (hb : NearMax w 1 (criterion α v Y) B)
    (hg : Tiling G S (tileWidth h L)) :
    L * missed G γ f h L Y B ≤
      L * outsideCharge S γ f h L Y B + K*(fee S h L + h*R) := by
  let F := omitted G γ f h L Y
  let C := B.filter fun e => onSlope S e ∧ 0 < F e
  have hi := chosen H P hc hK hk hr hv hb hg (C := C) (Finset.filter_subset _ _)
    (fun _ he => (Finset.mem_filter.mp he).2.1) (fun _ he => (Finset.mem_filter.mp he).2.2)
  have he : missed G γ f h L Y B =
      outsideCharge S γ f h L Y B + ∑ e ∈ C, F e := by
    unfold missed outsideCharge C
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hx : onSlope S e
    · have hf : 0 ≤ F e := SlopeSumOmit.nonneg H (hb.valid.1.proper _ he) G Y
      change F e = _
      rcases hf.eq_or_lt with h|h
      · simp [hx,← h]
      simp [hx,h]
    have hnot : ¬covered G (tileWidth h L) e := by
      rintro ⟨x,hy,h₁,h₂⟩
      obtain ⟨d,hd,hl,hr⟩ := hg.inside x hy
      exact hx (SlopeSumUnion.single hd (hl.le.trans h₁) (h₂.trans hr.le))
    simp [hx,omitted,hnot]
  rw [he,mul_add]
  exact add_le_add le_rfl hi

end OracleCount.Penalised.Extreme.Fast.SlopeSumOmit
