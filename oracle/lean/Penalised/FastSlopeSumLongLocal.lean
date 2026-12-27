module
public import Penalised.FastSlopeSumLongScan
public import Penalised.FastSlopeSumChain
public import Penalised.FastSlopeSumTriplet
import Mathlib.Tactic

/-! Uniform patch rigidity for tilted local trials, including both tile endpoints. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongLocal
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily SlopeSumCapMean SlopeSumSelector SlopeSumKeep SlopeSumSelectorTilt SlopeSumActive SlopeSumResponse SlopeSumTerminalValue SlopeSumPatch SlopeSumLongScan SlopeSumTerminal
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
theorem close (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (hd : d ∈ S) (hR : 1 ≤ R) (hK : 0 ≤ K) (hT : 0 ≤ T) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x, d.1 < x → x+tileWidth (W i) (V i) < d.2 →
      ∀ Y : Fin (N i) → ℝ, ShapeHeight.Heights (ext f) Y (A i) l U T →
      Noise f Y x (W i) (V i) c →
      ∀ H : ℝ × ℝ → ℝ, (∀ e : ℝ × ℝ, (W i)/(V i)^6 < e.2-e.1 → |H e| ≤ K) →
      ∀ B, Trial (A i) x (x+tileWidth (W i) (V i)) 1 (marked α (Z i) Y H) B →
      (∀ e ∈ B, (W i)/(V i)^6 < e.2-e.1) → (∀ e ∈ B, e.2-e.1 ≤ R*W i) →
      ∀ e ∈ B, ∃ z ∈ Ico x (x+tileWidth (W i) (V i)),
        |(e.2-e.1)/(W i) - PressureIntegral.radius f z| < ε := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨F,s,J,M,β,hs,_,hM,hβ,Q⟩ := P.slope d hd
  have hl := P.pos
  have hu := hl.trans_le hm.ordered
  obtain ⟨m,hm',δ,hδ,test⟩ := ShapeCubic.uniform
    (SlopeBlockSlope.radius_pos hu (abs_pos.mpr hs.ne')) hε
  let G := (m:ℝ)*R
  have hG : 0 ≤ G := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hR)
  let C := ShapeTrend.coeff l U c G (M*G^(1+β)) J
  have hC : 0 < C := ShapeTrend.coeff_pos hl hu.le hc hG _ _
  let E := fun i => C * √(V i * log (V i))
  have hE : Tendsto (fun i => E i/V i) atTop (𝓝 0) := ShapeLinear.normalised_limit reg.level C
  have hz := (hp.sub_const 1).abs
  rw [sub_self,abs_zero] at hz
  filter_upwards [reg.pos,reg.level.eventually (eventually_ge_atTop 1),
    reg.width_eq,OuterGain.widths reg.level,SlopeSumKeep.prices reg.level hp ho,
    ((tendsto_pow_atTop (α := ℝ) (by decide : 4 ≠ 0)).comp reg.level).eventually
      (eventually_ge_atTop G),hz.eventually (gt_mem_nhds hδ),
    (SlopeSumTriplet.error_limit reg.level hE m K (1/l^α)).eventually (gt_mem_nhds hδ),
    SlopeSumTriplet.ready reg.level hE m K (1/l^α) (J^2/l),
    ShapeTrend.uniform reg hβ hl hT ha hM U c G J] with
      i hh hL hw hw' hpr hlen hz' he' hready hu' x hx hy Y hY hn H hH B ht hlong hwidth e he
  have hp' := zero_lt_one.trans_le hL
  have hsize : (m:ℝ)*(R*W i) ≤ x+tileWidth (W i) (V i)-x := by
    rw [add_sub_cancel_left,tileWidth,mul_comm (W i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlen hh.le
  obtain ⟨a,b,D,h₁,h₂,hab,hd',hD,hcard,hmem,hsize'⟩ :=
    SlopeSumChain.bounded ht.feasible.1 he (by omega : 1 ≤ m) hh hR hwidth hsize
  have hax : a ∈ Ioo d.1 d.2 := ⟨hx.trans_le h₁,hab.trans (h₂.trans_lt hy)⟩
  have hax' := Ioo_subset_Icc_self hax
  have hv := hl.trans_le (Q.lower _ hax')
  have hF := hs.trans_le (Q.steep _ hax')
  have hF' := abs_pos.mp hF
  let u := F a / √(ext f a)
  have hu2 : u^2 = (F a)^2/ext f a := by unfold u;rw [div_pow,sq_sqrt hv.le]
  have hpow : u^2 ≤ J^2/l := by
    rw [hu2,← sq_abs (F a)]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hF.le (Q.slope a hax') 2) hl (Q.lower _ hax')
  have hcube : u^2*SlopeBlockSlope.radius (ext f a) (F a)^3 = 6 := by
    have h : SlopeBlockSlope.radius (ext f a) (F a)^3 = 6*ext f a/(F a)^2 :=
      PressureBase.cube (by positivity)
    rw [hu2,h]
    field_simp
  have hbound := (SlopeBlockSlope.bounds hl ⟨Q.lower a hax',Q.upper a hax'⟩ hs
    ⟨Q.steep a hax',Q.slope a hax'⟩).2
  have hw₀ : A i ≤ W i / (V i)^6 := by
    rw [hw]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hw'.2.1 hh.le
  have hest : ∀ l' r', a ≤ l' → r' ≤ b → A i ≤ r'-l' → W i/(V i)^6 ≤ r'-l' →
      |ShapeMerge.cost α (Z i) (ext f a) Y l' r' -
        u^2*V i*ShapeLinear.profile ((l'-a)/W i) ((r'-a)/W i)| ≤ E i := by
    intro l' r' hl' hr' hwid hlen'
    have hlt := sub_pos.mp (lt_of_lt_of_le (by positivity : 0 < W i/(V i)^6) hlen')
    have hspan : b-a ≤ G*W i := by unfold G;rw [mul_assoc];exact hsize'
    have hq := hr'.trans (h₂.trans hy.le)
    have hp₀ := hax'.1.trans hl'
    rw [hu2]
    exact hu' hm.dens hm.slopes hY ⟨hp'.le.trans hpr.1,hpr.2⟩
      (Q.left.trans hp₀) (hq.trans Q.right) hwid
      (by rw [abs_of_nonneg (sub_nonneg.mpr hl')];linarith)
      (by rw [abs_of_nonneg (sub_nonneg.mpr (hl'.trans hlt.le))];linarith)
      hp₀ hq hax' (Q.lower a hax') (Q.slope a hax') Q.ext_deriv
      (fun z hz => Q.holder z (Ioo_subset_Icc_self hz) a hax')
      (hn _ _ (h₁.trans hl') (hr'.trans h₂) hlen')
  have hcomp := SlopeSumTriplet.compare ht hd' hD h₁ h₂ hab hm' hcard hh hp' hw₀ hpr.1 hv
    (one_div_le_one_div_of_le (rpow_pos_of_pos hl α) (rpow_le_rpow hl.le (Q.lower a hax') ha))
    hK (show 0 ≤ E i by unfold E;positivity) hpow hready (fun j hj => hlong j (hd' hj))
    (fun j _ _ hj => hH j hj) hest
  refine ⟨a,⟨h₁,hab.trans_le h₂⟩,?_⟩
  unfold PressureIntegral.radius
  rw [(Q.deriv a hax).deriv]
  exact test le_rfl hcomp (SlopeBlockSlope.radius_pos hv hF) hbound hcube hz'.le he'.le _ hmem

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongLocal
