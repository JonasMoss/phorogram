module
public import Penalised.FastSlopeSumTerminalCost
import Mathlib.Tactic

/-! No short bins survive a logarithmic surcharge at or above the reference price, including bins touching either tile endpoint. See oracle/notes/response-pressure.md, Terminal comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTerminal
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds
  SlopeSumMarked SlopeSumTrial SlopeSumTileBound SlopeSumOffer ShapeResidual ScanPower
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B D S : Bins}
  {a b c u w h L p m U l r x y z α K M T R γ q v s J : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ} {e d : ℝ × ℝ}


open SlopeSumTerminalPair

def Clear (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L x y K p q : ℝ) : Prop :=
  ∀ v, |v| ≤ 1 → ∀ B, Trial w x y 1 (marked α p Y (reward γ f h L K v q Y)) B →
    ∀ e ∈ B, h/L^6 < e.2-e.1

theorem deterministic (P : MarkedCell.Model (ext f) g l U M) (ha : 0 ≤ α)
    (hr : ShapeResidual.Ready n w J α l (M*(2*R)) h L)
    (hw : 0 < w) (hx : 0 ≤ x) (hy : y ≤ 1) (ht : h/L^6 < y-x)
    (hR : 0 < R) (hR' : R ≤ L^3)
    (hg : ShapeHeight.Heights (ext f) Y w l U J)
    (hc : Controlled f Y α γ w h L x y R s)
    (hscan : ShapeLocalPair.Good (densLaw (ext f)) Y w (h*L^3) x y T)
    (hT : T ≤ 2*L) (hK : K ∈ Icc (0:ℝ) L) (hp : p ∈ Icc 0 (2*L))
    (hq : 0 ≤ q) (hbig : ∀ r ∈ Icc l U, (T-p+13)*r^α + 3*K + 1 < q) :
    Clear f Y α γ w h L x y K p q := by
  intro v hv B hfit e he
  by_contra! hshort
  obtain ⟨a,b,c,h₁,h₂,hs⟩ := neighbour hfit.feasible.1
    (show (e.1,e.2) ∈ B from he) hshort ht
  have hsave := SlopeSumTerminalPair.allowance hfit hw h₁ h₂ hv hK.1 hq hs
  have hall := hc p hp _ (fun _ _ _ hd =>
    (SlopeSumOffer.long hK.1 hv γ f q Y hd).trans hK.2) B hfit
  have h₃ : b-a < R*h := (hall _ h₁).1
  have h₄ : c-b < R*h := (hall _ h₂).1
  have hd : w ≤ b-a := hfit.feasible.2 _ h₁
  have he' : w ≤ c-b := hfit.feasible.2 _ h₂
  have ha₀ : x ≤ a := (hfit.feasible.1.proper _ h₁).1
  have hc₀ : c ≤ y := (hfit.feasible.1.proper _ h₂).2.2
  have h₅ := hx.trans ha₀
  have h₆ := hc₀.trans hy
  have hmax : R*h ≤ h*L^3 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hR' hr.pos.le
  have hz := hscan.1 (a,b,c) ⟨h₅,h₆,hd,h₃.le.trans hmax,he',h₄.le.trans hmax⟩
    (show b ∈ Icc x y from ⟨by linarith,by linarith⟩)
  have hm (u) (hu : u ∈ Icc a c) (t) (ht : t ∈ Icc a c) :
      |ext f u - ext f t| ≤ M*(2*R)*h := by
    refine (P.lip u (Icc_subset_Icc h₅ h₆ hu) t (Icc_subset_Icc h₅ h₆ ht)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) P.nn
    constructor <;> linarith only [hu.1,hu.2,ht.1,ht.2,h₃,h₄]
  obtain ⟨r,hr',hcost⟩ := SlopeSumTerminalCost.pair hr P.dens P.slopes P.pos hg ha hw hp
    h₅ h₆ hd he' (mul_nonneg P.nn (by positivity)) hm hz hT hs
  linarith only [hbig r hr',hsave,hcost]

theorem tile_length (hh : 0 < h) (hL : 1 < L) (x : ℝ) :
    h/L^6 < x+tileWidth h L - x := by
  rw [add_sub_cancel_left]
  exact (div_lt_self hh (one_lt_pow₀ hL (by decide : (6:ℕ) ≠ 0))).trans_le
    (le_mul_of_one_le_right hh.le (one_le_pow₀ hL.le))

def threshold (C K l α : ℝ) := C+13+(3*K+2)/l^α

theorem enough (hl : 0 < l) (hu : l ≤ U) (hK : 0 ≤ K) (ha : 0 ≤ α)
    (hL : 1 ≤ log L) (hq : 0 ≤ q)
    (h : L + threshold c K l α * log L ≤ p + q/U^α) :
    ∀ r ∈ Icc l U, (L+c*log L-p+13)*r^α + 3*K + 1 < q := by
  intro r hr
  have h₁ := rpow_pos_of_pos hl α
  have h₂ := rpow_pos_of_pos (hl.trans_le hu) α
  have h₃ := rpow_pos_of_pos (hl.trans_le hr.1) α
  have h₄ := mul_le_mul_of_nonneg_left (rpow_le_rpow hl.le hr.1 ha)
    (by positivity : 0 ≤ (3*K+2)/l^α)
  rw [div_mul_cancel₀ _ h₁.ne'] at h₄
  have h₅ := mul_le_mul_of_nonneg_left (rpow_le_rpow (hl.le.trans hr.1) hr.2 ha)
    (div_nonneg hq h₂.le)
  rw [div_mul_cancel₀ _ h₂.ne'] at h₅
  have hx : L+c*log L-p+13+(3*K+2)/l^α ≤ q/U^α := by
    unfold threshold at h
    linarith only [h,hL,mul_le_mul_of_nonneg_left hL
      (by positivity : 0 ≤ (3*K+2)/l^α)]
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_right hx h₃.le]

def Effective (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L x K U c : ℝ) : Prop :=
  ∀ p ∈ Icc (0:ℝ) (2*L), ∀ q, 0 ≤ q → L + c*log L ≤ p + q/U^α →
    Clear f Y α γ w h L x (x+tileWidth h L) K p q

def Last (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L x K c : ℝ) : Prop :=
  ∀ p ∈ Icc L (2*L), ∀ q, c*log L ≤ q →
    Clear f Y α γ w h L x (x+tileWidth h L) K p q

theorem effective (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hK : 0 ≤ K) (j : ℕ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ e ∈ S,
      ∀ x, e.1 ≤ x → x+tileWidth (W i) (V i) ≤ e.2 →
        ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
          (ScanPooled.data f (N i)).real E ≤ C/(V i)^j ∧ ∀ Y ∉ E,
          Effective f Y α γ (A i) (W i) (V i) x K U c := by
  obtain ⟨M,hm⟩ := MarkedPieces.model hf P
  have hu := P.pos.trans_le hm.ordered
  obtain ⟨R,hR,_,_,hctrl⟩ := SlopeSumTileBound.uniform reg hf P hs ha hg
  obtain ⟨C₀,hC₀,hctrl⟩ := hctrl j
  obtain ⟨c,hc,C₁,hC₁,hsca⟩ := SlopeSumTileScan.uniform reg hf P j
  obtain ⟨C₂,hC₂,hhei⟩ := ShapeHeight.eventual_dens reg P.pos hu j
  have hthreshold : 0 < threshold c K l α := by have := P.pos; unfold threshold; positivity
  have hl : Tendsto (fun i => V i^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp reg.level
  have hready := ShapeResidual.eventually_ready reg P.pos
    (ShapeHeight.coeff_pos P.pos hu j).le (M*(2*R)) α
  refine ⟨_,hthreshold,C₀+C₁+C₂,by positivity,?_⟩
  filter_upwards [hctrl,hsca,hhei,hready,reg.pos_w,hl.eventually (eventually_ge_atTop R),
    reg.level.eventually (eventually_ge_atTop K),
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hj hhei hr hw hR' hk hlog hsmall e he x hx hy
  obtain ⟨h₁,_,h₂⟩ := P.partition.proper _ (P.subset he)
  have hx' := h₁.trans hx
  have hy' := hy.trans h₂
  obtain ⟨E,hE,ht,hg⟩ := hi e he x hx hy
  obtain ⟨F,hF,ht',hg'⟩ := hj.2 x hx' hy'
  let G := ShapeHeight.exceptional (ext f) (N i) (A i) l U j
  obtain ⟨ht'',hg''⟩ := hhei hm.dens hm.slopes
  have hG : (ScanPooled.data f (N i)).real G ≤ C₂/(N i:ℝ)^j := by
    unfold ScanPooled.data;rw [← hf.law_ext]; exact ht''
  have hL : 1 < V i := by linarith [hr.level]
  have hV := zero_lt_one.trans hL
  have hn : V i ≤ (N i:ℝ) := hr.cube.symm.trans_le (mul_le_of_le_one_right
    (Nat.cast_nonneg _) (pow_le_one₀ hr.pos.le hsmall.le))
  refine ⟨E ∪ F ∪ G,(hE.union hF).union (ShapeHeight.exceptional_meas ..),?_,?_⟩
  · rw [add_div,add_div]
    refine (measureReal_union_le ..).trans (add_le_add
      ((measureReal_union_le ..).trans (add_le_add ht ht')) (hG.trans ?_))
    gcongr
  intro Y hY p hp q hq' hq
  change 1 ≤ log (V i) at hlog
  exact deterministic hm ha hr hw hx' hy' (tile_length hr.pos hL x)
    hR hR' (hg'' Y (fun h => hY (.inr h)))
    (hg Y (fun h => hY (.inl (.inl h)))) (hg' Y (fun h => hY (.inl (.inr h))))
    hj.1 ⟨hK,hk⟩ hp hq' (enough P.pos hm.ordered hK ha hlog hq' hq)


theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hK : 0 ≤ K) (j : ℕ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ e ∈ S,
      ∀ x, e.1 ≤ x → x+tileWidth (W i) (V i) ≤ e.2 →
        ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
          (ScanPooled.data f (N i)).real E ≤ C/(V i)^j ∧ ∀ Y ∉ E,
          Last f Y α γ (A i) (W i) (V i) x K c := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hu := rpow_pos_of_pos (P.pos.trans_le hm.ordered) α
  obtain ⟨c,hc,C,hC,hi⟩ := effective reg hf P hs ha hg hK j
  refine ⟨c*U^α,by positivity,C,hC,?_⟩
  filter_upwards [hi,reg.level.eventually (eventually_ge_atTop 1)] with i hi hl e he x hx hy
  obtain ⟨E,hE,h₁,h₂⟩ := hi e he x hx hy
  refine ⟨E,hE,h₁,?_⟩
  intro Y hY p hp q hq
  have ht : c * log (V i) ≤ q / U^α := (le_div_iff₀ hu).mpr (by linarith only [hq])
  have hq' := (mul_nonneg (mul_nonneg hc.le hu.le) (log_nonneg hl)).trans hq
  exact h₂ Y hY p ⟨(zero_le_one.trans hl).trans hp.1,hp.2⟩ q hq' (add_le_add hp.1 ht)

end OracleCount.Penalised.Extreme.Fast.SlopeSumTerminal
