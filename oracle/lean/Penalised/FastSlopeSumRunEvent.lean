module
public import Penalised.FastSlopeSumRunIsolation
import Mathlib.Tactic

/-! Isolation of the short bins of every perturbed trial, uniformly over the logarithmic surcharge window. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunEvent
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumMarked SlopeSumTrial SlopeSumOffer ShapeResidual SlopeSumRunScale SlopeSumRunCost SlopeSumRunMerge SlopeSumRuns SlopeSumRunIsolation SlopeSumTileBound SlopeSumLongScan
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {E : Set (Fin n → ℝ)} {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}
  {Λ : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {ε : ℝ}

def Geometry (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L K x δ R T c : ℝ) :=
  h/L^6 < δ*h ∧ ∀ p ∈ Icc L (2*L), ∀ q ∈ Icc 0 (c*log L), ∀ v, |v| ≤ 1 →
    ∀ B, Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v q Y)) B →
      Separated f Y B h L p δ R T

structure Evidence (f : ℝ → ℝ) (Y : Fin n → ℝ) (l U w h L x Z b : ℝ) : Prop where
  heights : ShapeHeight.Heights (ext f) Y w l U (ShapeHeight.coeff l U 80)
  long : Noise f Y x h L Z
  pairs : ShapeLocalPair.Good (densLaw (ext f)) Y w (h*L^3)
    x (x+tileWidth h L) (L+b*log L)

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) :
    ∃ δ > (0:ℝ), ∃ R > (0:ℝ), ∃ T > (0:ℝ), ∃ Z > (0:ℝ), ∃ b > (0:ℝ),
      ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ d ∈ S,
      ∀ x, d.1 ≤ x → x+tileWidth (W i) (V i) ≤ d.2 →
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (ScanPooled.data f (N i)).real E ≤ C/(V i)^80 ∧ ∀ Y ∉ E,
        Evidence f Y l U (A i) (W i) (V i) x Z b ∧
        Geometry f Y α γ (A i) (W i) (V i) K x δ R T c := by
  have := hf.prob
  obtain ⟨M,hm⟩ := MarkedPieces.model hf P
  have hu := P.pos.trans_le hm.ordered
  obtain ⟨R,hR,_,_,hctrl⟩ := SlopeSumTileBound.uniform reg hf P hs ha hg
  obtain ⟨C₀,hC₀,hctrl⟩ := hctrl 80
  obtain ⟨b,hb₀,C₁,hC₁,hsca⟩ := SlopeSumTileScan.uniform reg hf P 80
  obtain ⟨C₂,hC₂,hhei⟩ := ShapeHeight.eventual_dens reg P.pos hu 80
  obtain ⟨Z,hZ₀,C₃,hC₃,hnoise⟩ := SlopeSumLongScan.uniform reg hf P
  let δ := ShapeResidual.cutoff l (M*(4*R)+1)
  have hd : 0 < δ := ShapeResidual.cutoff_pos P.pos _
  let T := SlopeSumRunScale.margin l α K c
  have hT : 0 < T := SlopeSumRunScale.margin_pos P.pos hK hc
  have hready := ShapeResidual.eventually_ready reg P.pos
    (ShapeHeight.coeff_pos P.pos hu 80).le (M*(4*R)+1) α
  have hpow (j : ℕ) (hj : j ≠ 0) : Tendsto (fun i => V i^j) atTop atTop :=
    (tendsto_pow_atTop hj).comp reg.level
  refine ⟨δ,hd,R,hR,T,hT,Z,hZ₀,b,hb₀,C₀+C₁+C₂+C₃,by positivity,?_⟩
  have ht : (0:ℝ) < 1/10 := by norm_num
  filter_upwards [hctrl,hsca,hhei,hready,reg.pos_w,hnoise,
    (hpow 3 (by decide)).eventually (eventually_ge_atTop (4*R)),
    (hpow 4 (by decide)).eventually (eventually_ge_atTop (4*R)),
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (hpow 6 (by decide))).eventually (gt_mem_nhds hd),
    small_log reg.level b ht,small_log reg.level (Z*U) hd,
    small_log reg.level Z (by norm_num : (0:ℝ) < 1/2),small_log reg.level T ht,
    reg.level.eventually (eventually_ge_atTop K),
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hj hhei hr hw hlong hR' hlen hδ hb hZ hZ' hT' hk hlog hsmall e he x hx hy
  obtain ⟨h₁,_,h₂⟩ := P.partition.proper _ (P.subset he)
  have hx' := h₁.trans hx
  have hy' := hy.trans h₂
  obtain ⟨E,hE,hu₁,hg₁⟩ := hi e he x hx hy
  obtain ⟨F,hF,hu₂,hg₂⟩ := hj.2 x hx' hy'
  let G := ShapeHeight.exceptional (ext f) (N i) (A i) l U 80
  obtain ⟨hu₃,hg₃⟩ := hhei hm.dens hm.slopes
  have hG : (ScanPooled.data f (N i)).real G ≤ C₂/(N i:ℝ)^80 := by
    unfold ScanPooled.data;rw [← hf.law_ext]; exact hu₃
  obtain ⟨I,hI,hu₄,hg₄⟩ := hlong x hx' hy'
  have hV : 0 < V i := by linarith [hr.level]
  have hn : V i ≤ (N i:ℝ) := hr.cube.symm.trans_le (mul_le_of_le_one_right
    (Nat.cast_nonneg _) (pow_le_one₀ hr.pos.le hsmall.le))
  refine ⟨E ∪ F ∪ G ∪ I,((hE.union hF).union (ShapeHeight.exceptional_meas ..)).union hI,?_,?_⟩
  · rw [add_div,add_div,add_div]
    refine (measureReal_union_le ..).trans (add_le_add ((measureReal_union_le ..).trans (add_le_add
      ((measureReal_union_le ..).trans (add_le_add hu₁ hu₂)) (hG.trans ?_))) hu₄)
    gcongr
  intro Y hY
  change 1 ≤ log (V i) at hlog
  have hh := hr.pos
  have hscale : W i/V i^6 < δ*W i := by
    simpa only [div_eq_inv_mul,mul_one] using mul_lt_mul_of_pos_right hδ hh
  have hev : Evidence f Y l U (A i) (W i) (V i) x Z b :=
    ⟨hg₃ Y (fun h => hY (.inl (.inr h))),hg₄ Y (fun h => hY (.inr h)),
      hg₂ Y (fun h => hY (.inl (.inl (.inr h))))⟩
  refine ⟨hev,hscale,?_⟩
  intro p hp q hq v hv B hfit
  have hp' := show p ∈ Icc 0 (2*V i) from ⟨hV.le.trans hp.1,hp.2⟩
  have H : SlopeSumRunCost.Setup f _ Y α p l U M (A i) (W i) (V i) x
      (x+tileWidth (W i) (V i)) R (ShapeHeight.coeff l U 80) Z (V i+b*log (V i)) :=
    ⟨hm,ha,hp',hw,hx',hy',hR,hR',hr,hev.heights,hev.pairs,hev.long,
      by linarith only [hb],hscale.le,by change _ ≤ δ*_;linarith only [hZ],by linarith only [hZ']⟩
  have hwidth := hg₁ Y (fun h => hY (.inl (.inl (.inl h)))) p hp' _
    (fun e _ _ h => (SlopeSumOffer.long hK hv γ f q Y h).trans hk) B hfit
  apply SlopeSumRunIsolation.separated H hfit hp.1 (add_nonneg hK hq.1)
    (SlopeSumRunScale.mark hK hv hq.1 γ f _ _ hV.le Y) (fun e he => (hwidth e he).1)
    (SlopeSumRunScale.budget P.pos hK hlog hq.2) (by change T*log (V i) ≤ _;linarith only [hT']) _ rfl
  rw [add_sub_cancel_left,tileWidth,mul_comm (W i),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlen hh.le

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunEvent
