module
public import Penalised.FastSlopeSumRunProfile
public import Penalised.FastSlopeSumRunBalance
import Mathlib.Tactic

/-! Midpoint control at every interior interface of a tilted trial, with
a common constant over all tiles, prices, tilts and surcharges in the
logarithmic window. See oracle/notes/rare-exterior.md, A proxy for all
exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunQuarter
open Real Set Filter ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumTrial
  SlopeSumMarked SlopeSumOffer SlopeSumRunScale SlopeSumRunProfile

variable {n : ℕ} {f : ℝ → ℝ} {Y : Fin n → ℝ} {B D S : Bins} {H : ℝ × ℝ → ℝ}
  {a a₀ l U α γ w h L p K δ R T C J x s t u r Z b c : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}

/-- The selected start itself is a valid center for both the old and
new profiles. The total span is bounded by three times the width cap. -/
theorem point (ht : Trial w x (x+tileWidth h L) 1 (marked α p Y H) B)
    (hs : Separated f Y B h L p δ R T) (hc : ShapeInterface.Cut B (h/L^6) s t u r)
    (hpr : Profile f Y α w h L p x t R a C) (hv : 0 < ext f t)
    (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K) (hscale : 7*K+1 ≤ √(L*log L))
    (hw : 0 < w) (hh : 0 < h) (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hd : 0 < δ) (hR : 0 < R)
    (hmin : w ≤ δ*h) (hcut : h/L^6 ≤ δ*h) (hJ : 1/(ext f t)^α ≤ J) (hC : C ≤ J) :
    |(2*t-s-r)/h| ≤ ShapeBalance.coeff a₀ δ J (3*R) * (log L/L)^(1/4:ℝ) := by
  obtain ⟨h₁,h₂,hleft,hright,hmid⟩ := hc
  obtain ⟨hx,hst,_⟩ := ht.feasible.1.proper _ h₁
  obtain ⟨_,hur,hy⟩ := ht.feasible.1.proper _ h₂
  have h₃ : t-s < R*h := hs.1 _ h₁
  have h₄ : r-u < R*h := hs.1 _ h₂
  have h₅ : 0 ≤ u-t ∧ u-t < R*h := by
    rcases hmid with rfl|hm
    · rw [sub_self]
      exact ⟨le_rfl,mul_pos hR hh⟩
    exact ⟨(sub_pos.mpr (ht.feasible.1.proper _ hm.1).2.1).le,hs.1 _ hm.1⟩
  have h₆ : δ*h ≤ t-s := le_of_not_gt fun h => hleft.not_ge (hs.2.2 _ _ h₁ h).1
  have h₇ : δ*h ≤ r-u := le_of_not_gt fun h => hright.not_ge (hs.2.2 _ _ h₂ h).1
  have h₈ : (r-s)/h ≤ 3*R := (div_le_iff₀ hh).mpr (by linarith only [h₃,h₄,h₅.2])
  have h₉ : |s-t| ≤ 4*R*h := by
    rw [abs_le]
    constructor <;> linarith only [h₃,hst]
  have h₁₀ : |r-t| ≤ 4*R*h := by
    rw [abs_le]
    constructor <;> linarith only [h₄,h₅.1,h₅.2,hur]
  exact SlopeSumRunBalance.of_estimates (hpr.estimates hw hx hy h₉ h₁₀)
    ht hv hK hmark hscale hh hL hl ha ha' hd hmin hcut le_rfl le_rfl h₁ h₂ h₆ h₇ hmid
    h₈ hJ (mul_le_mul_of_nonneg_right hC (sqrt_nonneg _))

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hδ : 0 < δ) (hR : 0 < R) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hZ : 0 < Z) (hb : 0 < b) :
    ∃ J > (0:ℝ), ∀ᶠ i in atTop, ∀ d ∈ S, ∀ x,
      d.1 < x → x+tileWidth (W i) (V i) < d.2 →
      ∀ Y : Fin (N i) → ℝ, SlopeSumRunEvent.Evidence f Y l U (A i) (W i) (V i) x Z b →
      ∀ T, SlopeSumRunEvent.Geometry f Y α γ (A i) (W i) (V i) K x δ R T c →
      ∀ p ∈ Icc (V i) (2*V i), ∀ q ∈ Icc 0 (c*log (V i)), ∀ v, |v| ≤ 1 →
      ∀ B, Trial (A i) x (x+tileWidth (W i) (V i)) 1
        (marked α p Y (reward γ f (W i) (V i) K v q Y)) B →
      ∀ s t u r, ShapeInterface.Cut B (W i/(V i)^6) s t u r →
        |(2*t-s-r)/W i| ≤ J * (log (V i)/V i)^(1/4:ℝ) := by
  by_cases hs : S.Nonempty
  · obtain ⟨_,hm⟩ := MarkedPieces.model hf P
    have hu := P.pos.trans_le hm.ordered
    obtain ⟨a₀,ha₀,C,hC,hprof⟩ := SlopeSumRunProfile.uniform reg hf P hs ha hR
      (ShapeHeight.coeff_pos P.pos hu 80).le hZ.le hb.le
    let J := max (ShapeIsolate.slack α l) C
    have hJ := hC.trans_le (le_max_right (ShapeIsolate.slack α l) C)
    refine ⟨ShapeBalance.coeff a₀ δ J (3*R),by unfold ShapeBalance.coeff J; positivity,?_⟩
    filter_upwards [hprof,reg.pos,reg.pos_w,reg.level.eventually (eventually_ge_atTop 1),
      (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
      ShapeSpacing.widths reg 0 hδ,SlopeSumRunBalance.scale reg.level hK c]
      with i hp hh hw hL hlog hmin hscale d hd x hx hy Y hY T hg p hprice q hq v hv B hfit
        s t u r hcut
    have ht : t ∈ Icc x (x+tileWidth (W i) (V i)) := by
      obtain ⟨h₁,h₂,h₃⟩ := hfit.feasible.1.proper _ hcut.1
      exact ⟨h₁.trans h₂.le,h₃⟩
    obtain ⟨hl,htile⟩ := hp d hd x hx hy Y hY.heights hY.long hY.pairs p hprice t ht
    obtain ⟨hl',_,hr'⟩ := P.partition.proper _ (P.subset hd)
    have height := P.lower t (Icc_subset_Icc (hl'.trans hx.le) (hy.le.trans hr') ht)
    change 1 ≤ log (V i) at hlog
    have hpos := zero_le_one.trans hL
    have hk := add_nonneg hK (mul_nonneg hc (zero_le_one.trans hlog))
    have hmark (e) := (SlopeSumRunScale.mark hK hv hq.1 γ f (W i) (V i) hpos Y e).trans
      (add_le_add le_rfl hq.2)
    exact point hfit (hg.2 p hprice q hq v hv B hfit) hcut htile (P.pos.trans_le height)
      hk hmark (hscale _ le_rfl) hw hh hL hlog ha₀ hl hδ hR (by simpa using hmin.1)
      hg.1.le ((SlopeSumRunScale.unit P.pos ha ((half_le_self P.pos.le).trans height)).trans
        (le_max_left ..)) (le_max_right ..)
  exact ⟨1,zero_lt_one,Eventually.of_forall fun _ d hd => (hs ⟨d,hd⟩).elim⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunQuarter
