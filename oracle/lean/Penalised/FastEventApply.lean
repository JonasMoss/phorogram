module
public import Penalised.FastEventJoint
public import Penalised.FastEventMeas
import Mathlib.Tactic

/-! Apply both shifts to events for the actual estimator, counting only
one exceptional set per tile in each direction. The core starts and
the number of cells may vary with the tile and sample size. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventApply
open MeasureTheory Filter Topology Set Real Function ScanCellScale ScanPooled
open EventJoint EventPoint EventMeas ScanBlocks

variable {ι : Type} {o : ι → ℝ} {τ L : ℝ}

structure Packing (τ L : ℝ) (o : ι → ℝ) : Prop where
  left : ∀ j, 0 ≤ o j
  right : ∀ j, o j + duration L ≤ τ
  disj : Pairwise (Disjoint on fun j => Ioo (o j) (o j+duration L))

def interior (L : ℝ) (o : ι → ℝ) := ⋃ j, retained L (o j)

theorem measurable [Fintype ι] (L : ℝ) (o : ι → ℝ) : MeasurableSet (interior L o) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem Packing.full (hp : Packing τ L o) :
    Pairwise (Disjoint on fun j =>
      Ioo (o j) (o j+ScanMargin.margin L+OuterGain.core L+ScanMargin.margin L)) := by
  have eq (j : ι) : o j+ScanMargin.margin L+OuterGain.core L+ScanMargin.margin L =
      o j+duration L := by linarith only [OuterGain.size L]
  simp only [eq]
  exact hp.disj

theorem Packing.cores (hp : Packing τ L o) (hb : 0 < ScanMargin.margin L) :
    Pairwise (Disjoint on fun j => Ioo (start L (o j)) (start L (o j)+OuterGain.core L)) := by
  have incl (j : ι) : Ioo (start L (o j)) (start L (o j)+OuterGain.core L) ⊆
      Ioo (o j) (o j+duration L) := by
    unfold start
    exact Ioo_subset_Ioo (le_add_of_nonneg_right hb.le)
      (by linarith only [hb,OuterGain.size L])
  exact fun i j hij => (hp.disj hij).mono (incl i) (incl j)

def charge (κ τ L : ℝ) := ScanPooled.cost κ τ L + OuterPool.extra τ L
def shift (L : ℝ) := ScanTile.penalty (ScanMargin.margin L) (-(ScanMargin.delta L))
  (EventRamp.bound L)

variable {V x C : ℕ → ℝ} {a b c₀ : ℝ}

theorem scales (hL : Tendsto V atTop atTop) (H : ℝ) :
    Tendsto (fun i => V i * ScanMargin.margin (V i)) atTop atTop ∧
    Tendsto (fun i => heightLimit (V i) H (ScanMargin.delta (V i)) /
      (V i * ScanMargin.margin (V i))) atTop (𝓝 0) := by
  have he : ∀ᶠ i in atTop, V i * ScanMargin.margin (V i) = trim (V i) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    exact mul_div_cancel₀ _ hi.ne'
  refine ⟨(trim_top hL).congr' (he.mono fun _ h => h.symm),?_⟩
  have hd : ∀ᶠ i in atTop, ScanMargin.delta (V i) ∈ Icc 0 (ScanMargin.delta (V i)) :=
    Eventually.of_forall fun i => ⟨ScanMargin.delta_nonneg _,le_rfl⟩
  apply (OuterGain.endpoint_shift hL hd H).congr'
  filter_upwards [he] with i hi
  rw [hi]
  rfl

theorem upper (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (hc : 0 < c₀)
    (hC : Tendsto C atTop (𝓝 c₀)) (hconst : 16*cStar/c₀^2 < b) (H η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c : ℝ}
      {s : ScanPooled.Setup f F y h τ σ κ c (V i) n}
      {w α Z d e tol δ up : ℝ} {fit : (Fin n → ℝ) → Bins} {E : Set (Fin n → ℝ)}
      {ht : 0 < OuterGain.core (V i)},
      Covered s fit E w α (x i) Z H d e tol δ (C i) up ht →
      0 < w → 0 < d → 0 < ScanMargin.margin (V i) → Z*log (V i) ≤ (log (V i))^2 →
      tol+3*e < η → Observable fit (data f n) → MeasurableSet E →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
    let μ := data f n
    let cut := h/(V i)^6
    let fail := failure fit cut y h (Ioo 0 τ) w δ α (ScanBlocks.threshold (V i) (x i) 0)
    let bad := μ.real E + charge κ τ (V i)
    μ.real (marks fit cut y h (interior (V i) o)) ≤ b * rare (x i-η) / shift (V i) *
      (μ.real (cuts fit cut y h (Ioo 0 τ)) + bad) + μ.real fail + bad + 2/(V i)^6 := by
  obtain ⟨htop,hsmall⟩ := scales hL H
  filter_upwards [OuterPool.upper hL hx hs hc hC htop hsmall hconst η]
    with i hi n f F y h τ σ κ c s w α Z d e tol δ up fit E ht cover hw hd hb hZ he obs hE ι hι o pack
  have := s.dens.prob
  intro μ cut fail bad
  have hfail : NullMeasurableSet fail μ := failure_null obs cut y h measurableSet_Ioo hw δ α (ScanBlocks.threshold (V i) (x i) 0)
  have hprob := hi s ht hb (ScanMargin.delta_nonneg (V i)) hd (sq_nonneg _) hZ he
    o pack.left pack.full (marks_null obs cut y h (measurable (V i) o))
    (cuts_null obs cut y h (measurableSet_Ioo (a := (0:ℝ)) (b := τ)))
    (hfail.union hE.nullMeasurableSet) hE.nullMeasurableSet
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
    refine ⟨j,(hω (fun h => hX (.inr h)) hm hex).expose _ (pack.left j)
      (pack.right j) ?_ t hj l u r hc hu⟩
    intro t ht l u r hc
    exact Classical.byContradiction fun hn => hX (.inl ⟨t,ht,l,u,r,hc,hn⟩))
  refine h'.trans ?_
  unfold bad charge shift
  rw [← add_assoc (μ.real (cuts fit cut y h (Ioo 0 τ))) (μ.real E)]
  linarith only [measureReal_union_le (μ := μ) fail E]

theorem lower (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (hc : 0 < c₀)
    (hC : Tendsto C atTop (𝓝 c₀)) (ha : 0 ≤ a) (hconst : a < 16*cStar/c₀^2) (H η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f F : ℝ → ℝ} {y h τ σ κ c : ℝ}
      {s : ScanPooled.Setup f F y h τ σ κ c (V i) n}
      {w α Z d e tol δ lo : ℝ} {fit : (Fin n → ℝ) → Bins} {E : Set (Fin n → ℝ)}
      {ht : 0 < OuterGain.core (V i)},
      Covered s fit E w α (x i) Z H d e tol δ lo (C i) ht →
      0 < w → 0 < ScanMargin.margin (V i) → 4*ScanMargin.margin (V i) ≤ OuterGain.core (V i) →
      tol+3*e ≤ η → Observable fit (data f n) → MeasurableSet E →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
    let μ := data f n
    let cut := h/(V i)^6
    let fail := failure fit cut y h (Ioo 0 τ) w δ α (ScanBlocks.threshold (V i) (x i) 0)
    let bad := μ.real E + charge κ τ (V i)
    a * rare (x i+η) * shift (V i) *
      (μ.real (cuts fit cut y h (interior (V i) o)) - bad - 2/(V i)^6) - μ.real fail - bad ≤
      μ.real (marks fit cut y h (Ioo 0 τ)) := by
  obtain ⟨htop,hsmall⟩ := scales hL H
  filter_upwards [OuterPool.lower hL hx hs hc hC htop hsmall ha hconst η]
    with i hi n f F y h τ σ κ c s w α Z d e tol δ lo fit E ht cover hw hb hr he obs hE ι hι o pack
  have := s.dens.prob
  intro μ cut fail bad
  have hfail : NullMeasurableSet fail μ := failure_null obs cut y h measurableSet_Ioo hw δ α
    (ScanBlocks.threshold (V i) (x i) 0)
  have hprob := hi s ht hb hr (sq_nonneg (log (V i))) he (fun j => start (V i) (o j))
    (fun j => add_nonneg (pack.left j) hb.le) (pack.cores hb)
    (marks_null obs cut y h (measurableSet_Ioo (a := (0:ℝ)) (b := τ)))
    (cuts_null obs cut y h (measurable (V i) o))
    (hfail.union hE.nullMeasurableSet) hE.nullMeasurableSet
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
    refine ((hω (fun h => hX (.inr h)) hm hex).forced _ (pack.left j)
      (pack.right j) ?_ hdec).resolve_left hmark
    intro t ht l u r hc
    exact Classical.byContradiction fun hn => hX (.inl ⟨t,ht,l,u,r,hc,hn⟩))
  refine le_trans ?_ h'
  unfold bad charge shift
  rw [← sub_sub (μ.real (cuts fit cut y h (interior (V i) o))) (μ.real E)]
  linarith only [measureReal_union_le (μ := μ) fail E]

end OracleCount.Penalised.Extreme.Fast.EventApply
