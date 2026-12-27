module
public import Penalised.FastEventApply
import Mathlib.Tactic

/-! Shifted rare-scan levels for the local tilted fits. The pathwise
comparison includes the tilt and thus needs no local optimality failure
event. See oracle/notes/rare-exterior.md, Two shifts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanPool
open Real Set Filter Topology MeasureTheory ScanPooled ScanSlice ScanWinShift
open GeneralPilot HaarRisk EventPoint EventApply EventMeas ScanBlocks

variable {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c L : ℝ}

def Covered (s : ScanPooled.Setup f F y h τ σ κ c L n)
    (fit : (Fin n → ℝ) → Bins) (E : Set (Fin n → ℝ))
    (x Z H d e tol lo up : ℝ) (ht : 0 < OuterGain.core L) :=
  ∀ I μ, Coupled s I μ →
    ∃ tab : Outside I → Table, Nonempty (ScanWinMeas.Params tab OuterParams.Param) ∧
    OuterPool.OnSample s I μ E (fun ω =>
      let X := readout f y h τ I ω
      let W := ScanTransfer.pair s.mesh τ ω.2
      Bridge tab ω.1 W.1 W.2 (fit X) y h τ L x Z H d (ScanMargin.delta L)
        (EventRamp.bound L) e tol lo up ht True)

variable {V x C : ℕ → ℝ} {a b c₀ : ℝ}

theorem upper (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (hc : 0 < c₀)
    (hC : Tendsto C atTop (𝓝 c₀)) (hconst : 16*cStar/c₀^2 < b) (H η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c : ℝ}
      {s : ScanPooled.Setup f F y h τ σ κ c (V i) n}
      {Z d e tol up : ℝ} {fit : (Fin n → ℝ) → Bins} {E : Set (Fin n → ℝ)}
      {ht : 0 < OuterGain.core (V i)},
      Covered s fit E (x i) Z H d e tol (C i) up ht →
      0 < d → 0 < ScanMargin.margin (V i) → Z*log (V i) ≤ (log (V i))^2 →
      tol+3*e < η → Observable fit (data f n) → MeasurableSet E →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
    let μ := data f n
    let cut := h/(V i)^6
    let bad := μ.real E + charge κ τ (V i)
    μ.real (marks fit cut y h (interior (V i) o)) ≤ b * rare (x i-η) / EventApply.shift (V i) *
      (μ.real (cuts fit cut y h (Ioo 0 τ)) + bad) + bad + 2/(V i)^6 := by
  obtain ⟨htop,hsmall⟩ := scales hL H
  filter_upwards [OuterPool.upper hL hx hs hc hC htop hsmall hconst η]
    with i hi n f F y h τ σ κ c s Z d e tol up fit E ht cover hd hb hZ he obs hE ι hι o pack
  have := s.dens.prob
  intro μ cut bad
  have hprob := hi s ht hb (ScanMargin.delta_nonneg (V i)) hd (sq_nonneg _) hZ he
    o pack.left pack.full (marks_null obs cut y h (measurable (V i) o))
    (cuts_null obs cut y h (measurableSet_Ioo (a := (0:ℝ)) (b := τ)))
    hE.nullMeasurableSet hE.nullMeasurableSet
    (H := 2*H*√(log (V i))) (A := EventRamp.bound (V i))
  have h' := hprob (by
    intro I P k
    obtain ⟨tab,hpar,hok⟩ := cover I P k
    refine ⟨tab,hpar,?_,?_⟩
    · filter_upwards [hok] with ω hω hX hm hex
      exact (hω hX hm hex).select
    filter_upwards [hok] with ω hω hX hm hex hmark
    obtain ⟨t,hmem,l,u,r,hc,hu⟩ := hmark
    obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
    refine ⟨j,(hω hX hm hex).expose _ (pack.left j)
      (pack.right j) trivial t hj l u r hc hu⟩)
  refine h'.trans ?_
  unfold bad charge EventApply.shift
  rw [← add_assoc (μ.real (cuts fit cut y h (Ioo 0 τ))) (μ.real E)]
  linarith only

theorem lower (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (hc : 0 < c₀)
    (hC : Tendsto C atTop (𝓝 c₀)) (ha : 0 ≤ a) (hconst : a < 16*cStar/c₀^2) (H η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c : ℝ}
      {s : ScanPooled.Setup f F y h τ σ κ c (V i) n}
      {Z d e tol lo : ℝ} {fit : (Fin n → ℝ) → Bins} {E : Set (Fin n → ℝ)}
      {ht : 0 < OuterGain.core (V i)},
      Covered s fit E (x i) Z H d e tol lo (C i) ht →
      0 < ScanMargin.margin (V i) → 4*ScanMargin.margin (V i) ≤ OuterGain.core (V i) →
      tol+3*e ≤ η → Observable fit (data f n) → MeasurableSet E →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
    let μ := data f n
    let cut := h/(V i)^6
    let bad := μ.real E + charge κ τ (V i)
    a * rare (x i+η) * EventApply.shift (V i) *
      (μ.real (cuts fit cut y h (interior (V i) o)) - bad - 2/(V i)^6) - bad ≤
      μ.real (marks fit cut y h (Ioo 0 τ)) := by
  obtain ⟨htop,hsmall⟩ := scales hL H
  filter_upwards [OuterPool.lower hL hx hs hc hC htop hsmall ha hconst η]
    with i hi n f F y h τ σ κ c s Z d e tol lo fit E ht cover hb hr he obs hE ι hι o pack
  have := s.dens.prob
  intro μ cut bad
  have hprob := hi s ht hb hr (sq_nonneg (log (V i))) he (fun j => start (V i) (o j))
    (fun j => add_nonneg (pack.left j) hb.le) (pack.cores hb)
    (marks_null obs cut y h (measurableSet_Ioo (a := (0:ℝ)) (b := τ)))
    (cuts_null obs cut y h (measurable (V i) o))
    hE.nullMeasurableSet hE.nullMeasurableSet
    (δ := ScanMargin.delta (V i)) (A := EventRamp.bound (V i))
  have h' := hprob (by
    intro I P k
    obtain ⟨tab,hpar,hok⟩ := cover I P k
    refine ⟨tab,hpar,?_,?_⟩
    · filter_upwards [hok] with ω hω hX hm hex hcut
      obtain ⟨t,hmem,hc⟩ := hcut
      obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
      exact ⟨j,(hω hX hm hex).inverse _ (pack.left j) (pack.right j) t hj hc⟩
    filter_upwards [hok] with ω hω hX hm hex hmark W j hdec
    refine ((hω hX hm hex).forced _ (pack.left j)
      (pack.right j) trivial hdec).resolve_left hmark)
  refine le_trans ?_ h'
  unfold bad charge EventApply.shift
  rw [← sub_sub (μ.real (cuts fit cut y h (interior (V i) o))) (μ.real E)]
  linarith only

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanPool
