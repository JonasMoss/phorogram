module
public import Penalised.FastSlopeSumKeep
public import Penalised.FastSlopeSumMeshTrim
public import Penalised.FastSlopeSumSelectorTiltMean
import Mathlib.Tactic

/-! Count tests restricted to the range where a short bin can survive. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumActive
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily SlopeSumCapMean SlopeSumSelector SlopeSumKeep SlopeSumSelectorTilt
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

abbrev count (f : ℝ → ℝ) (E : Set (Fin n → ℝ)) (h L : ℝ) (F : (Fin n → ℝ) → Bins) :=
  SlopeSumMeshTrim.trimmed (ScanPooled.data f n) E h L F

def live (α U L p q c : ℝ) := p + q/U^α < L+c*log L

theorem none {F : (Fin n → ℝ) → Bins} (hm : MeasurableSet E)
    (hc : ∀ Y ∈ E, SlopeSumTerminal.Effective f Y α γ w h L x K U c)
    (hp : p ∈ Icc 0 (2*L)) (hv : |v| ≤ 1) (hq : 0 ≤ q) (ho : ¬ live α U L p q c)
    (hr : Pick (ScanPooled.data f n) f α γ w h L K p v q x 1 F) :
    SlopeSumActive.count f E h L F = 0 := by
  unfold SlopeSumActive.count SlopeSumMeshTrim.trimmed
  rw [show (∫ Y in E, number h L (F Y) ∂ScanPooled.data f n) = 0 from ?_,zero_div]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hr.near] with Y hY ht
  have hl := hc Y hY p hp q hq (le_of_not_gt ho) v hv _ ht
  have he : shorts (F Y) (h/L^6) = ∅ := by
    exact Finset.eq_empty_of_forall_notMem fun e he =>
      (hl e (Finset.mem_filter.mp he).1).not_ge (Finset.mem_filter.mp he).2
  rw [number,he,Finset.card_empty,Nat.cast_zero]
  rfl

structure Rare (f : ℝ → ℝ) (S : Bins) (α γ U : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ)
    (K v : ℝ) : Prop where
  estimates : ∃ I, ∃ T > (0:ℝ), ∃ c > (0:ℝ), ∃ M > (0:ℝ), ∃ b > (0:ℝ),
    Full f S N W V I T ∧ SlopeSumKeep.Effective f S α γ N A W V K U I c ∧
    (∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x → ∀ q ∈ Icc 0 (V i),
      live α U (V i) (Z i) q c → ∀ F,
      Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) v q x 1 F →
      SlopeSumActive.count f (I i x) (W i) (V i) F ≤
        M*exp (-b*q)*PressurePair.width γ f S Z V i/V i + M/(V i)^3) ∧
    (∀ q > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
      live α U (V i) (Z i) q c → ∀ F G,
      Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) v q x 1 F →
      Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) 0 q x 1 G →
      V i*(SlopeSumActive.count f (I i x) (W i) (V i) F -
        SlopeSumActive.count f (I i x) (W i) (V i) G) ≤ η*PressurePair.width γ f S Z V i)


def drop (I : Set (Fin n → ℝ)) (f : ℝ → ℝ) (α γ w h L K p v x : ℝ) :=
  part I f α γ w h L K p v 0 x - part I f α γ w h L K p v L x

theorem integrate (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) (hk : 0 ≤ K) (hv : |v| ≤ 1)
    (hr : Rare f S α γ U N A W V Z K v) :
    ∃ I, ∃ T > (0:ℝ), Full f S N W V I T ∧
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
      V i * (drop (I i x) f α γ (A i) (W i) (V i) K (Z i) v x -
             drop (I i x) f α γ (A i) (W i) (V i) K (Z i) 0 x) ≤
        tileWidth (W i) (V i) * (ε * PressurePair.width γ f S Z V i) := by
  have := hf.prob
  obtain ⟨I,T,hT,c,_,M,hM,b,hb,hI,hc,hu,hm⟩ := hr.estimates
  refine ⟨I,T,hT,hI,fun ε he => ?_⟩
  have hD := SlopeSumTest.width hf P hs γ Z V
  have hi := sites reg hf P ha hg hp hv
  have hq : ∀ᶠ i in atTop, Z i ∈ Icc 0 (2*V i) := by
    filter_upwards [SlopeSumCriterion.near reg.level hp,reg.level.eventually
      (eventually_ge_atTop 0)] with i hj hl
    exact ⟨by linarith [hj.1],hj.2⟩
  have hr' := SlopeSumMeshTrim.uniform (ε := ε) (ι := ℝ)
    (ok := fun i x => Interior S (W i) (V i) x) (x := fun _ x => x)
    (μ := fun i => ScanPooled.data f (N i)) (E := I)
    reg.level (Eventually.of_forall hD) hk hM hb hi
  have hp' : ∀ᶠ i in atTop, 0 < V i := reg.level.eventually (eventually_gt_atTop 0)
  have use := hr' (by
    filter_upwards [hu,hI,hc,hq,hp'] with i hi hI' hc' hq' hl x hx q hq'' F hF
    by_cases ho : live α U (V i) (Z i) q c
    · exact hi x hx q hq'' ho F hF
    rw [show SlopeSumMeshTrim.trimmed _ _ _ _ _ = 0 from
      none (hI' x hx).1 (hc' x hx) hq' hv hq''.1 ho hF]
    have := zero_lt_one.trans_le (hD i)
    positivity) (by
    intro q hq' η hη
    filter_upwards [hm q hq' η hη,hI,hc,hq] with i hi hI' hc' hz x hx F G hF hG
    by_cases ho : live α U (V i) (Z i) q c
    · exact hi x hx ho F G hF hG
    change V i*(SlopeSumActive.count _ _ _ _ _ - SlopeSumActive.count _ _ _ _ _) ≤ _
    rw [none (hI' x hx).1 (hc' x hx) hz hv hq'.le ho hF,
      none (hI' x hx).1 (hc' x hx) hz (by simp) hq'.le ho hG,sub_zero,mul_zero]
    exact mul_nonneg hη.le (zero_le_one.trans (hD i))) he
  filter_upwards [use,reg.pos,hp'] with i hi hh hl x hx
  have hx' := hi x hx
  have ht : 0 < tileWidth (W i) (V i) := by unfold tileWidth;positivity
  simp only [SlopeSumMeshTrim.pressure,← sub_div,← mul_div_assoc,div_le_iff₀ ht] at hx'
  unfold drop part
  exact hx'.trans_eq (mul_comm ..)


theorem range (hU : 0 < U) (hp : L ≤ p) (hq : 0 ≤ q) (h : live α U L p q c) :
    p < L+c*log L ∧ q < c*U^α*log L := by
  have ht := rpow_pos_of_pos hU α
  unfold live at h
  have hu : q/U^α < c*log L := by linarith
  exact ⟨by linarith only [h,div_nonneg hq ht.le],by linarith only [(div_lt_iff₀ ht).mp hu]⟩

/-- In the upper tail only the all-long comparison remains. -/
theorem high (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hk : 0 ≤ K) (v : ℝ) (hz : ∀ c > (0:ℝ), ∀ᶠ i in atTop, V i + c*log (V i) ≤ Z i) :
    Rare f S α γ U N A W V Z K v := by
  obtain ⟨c,hc,T,hT,I,hI,hi⟩ := SlopeSumKeep.prepare reg hf P hs ha hg hk
  have hU := P.pos.trans_le ((P.lower 0 ⟨le_rfl,zero_le_one⟩).trans (P.upper 0 ⟨le_rfl,zero_le_one⟩))
  have hn := (hz c hc).mono fun i h q (hq : 0 ≤ q) => (show ¬ live α U (V i) (Z i) q c from
    not_lt.mpr (h.trans (le_add_of_nonneg_right (div_nonneg hq (rpow_pos_of_pos hU α).le))))
  refine ⟨I,T,hT,c,hc,1,zero_lt_one,1,zero_lt_one,hI,hi,?_,?_⟩
  · filter_upwards [hn] with i h x hx q hq ho
    exact (h _ hq.1 ho).elim
  intro q hq η hη
  filter_upwards [hn] with i h x hx ho
  exact (h _ hq.le ho).elim

end OracleCount.Penalised.Extreme.Fast.SlopeSumActive
