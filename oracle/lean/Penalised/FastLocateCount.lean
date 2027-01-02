module
public import Penalised.FastMarkedResponse
public import Penalised.FastLossProbe
import Mathlib.Tactic

/-! Expected counts on closed intervals, including bins crossing the ends. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateCount
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate EndpointGrid
open scoped Classical

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {fit : (Fin n → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T p q h τ L w z α K : ℝ}

def touching (D : Bins) (p q : ℝ) := D.filter fun e => e.1 ≤ q ∧ p ≤ e.2
def number (D : Bins) (p q : ℝ) : ℝ := (touching D p q).card

theorem unit {D : Bins} (hd : FreePartition D) : number D 0 1 = D.card := by
  have he : touching D 0 1 = D := by
    ext e
    rw [touching,Finset.mem_filter]
    refine ⟨And.left,fun h => ?_⟩
    obtain ⟨hl,ht,hr⟩ := hd.proper e h
    exact ⟨h,ht.le.trans hr,hl.trans ht.le⟩
  rw [number,he]

theorem integrable [IsFiniteMeasure μ] (obs : EventMeas.Observable fit μ)
    (hv : ∀ᵐ X ∂μ, Valid w (fit X)) (hw : 0 < w) (p q : ℝ) :
    Integrable (fun X => number (fit X) p q) μ := by
  let G : (Fin n → ℝ) → ℝ × ℝ → ℝ := fun _ e => if e.1 ≤ q ∧ p ≤ e.2 then 1 else 0
  have hm : Measurable (Function.uncurry G) := Measurable.ite
    ((measurableSet_le measurable_snd.fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd.snd)) measurable_const measurable_const
  have hi := RawMeas.integrable_of_bound (M := 1) (RawMeas.single obs) hv hw hm
    (by intros; unfold G; split <;> simp)
  have eq (D : Bins) (X : Fin n → ℝ) : number D p q = ∑ e ∈ D, G X e := by
    simp only [G,← Finset.sum_filter,number,touching]
    simp
  have hfun : (fun X => number (fit X) p q) = fun X => ∑ e ∈ fit X, G X e :=
    funext fun X => eq (fit X) X
  rw [hfun]
  exact hi

theorem estimate [IsProbabilityMeasure μ] (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (hh : 0 < h) (ht : 0 < τ) (hb : 0 < b)
    (tiles : ShapeSparse.Tiles f (active h τ p q) (RawClip.a h τ 0 p)
      (RawClip.b h τ 0 q) h L 1 T)
    (rd : RawSparse.Ready ℤ μ f w h L α b 1 T (K/(n:ℝ)^2) (K/(h*L^6)))
    (hz : z ∈ Icc (98/100*L) (2*L)) (obs : EventMeas.Observable fit μ)
    (hd : ∀ᵐ X ∂μ, NearMax w 1 (criterion α z X) (fit X)) :
    (∫ X, number (fit X) p q ∂μ) ≤ RawSparse.bound b 1 T w L (K/(n:ℝ)^2)
      (K/(h*L^6)) 0 (1/(h*τ)+3) := by
  have hi := integrable obs (hd.mono fun _ h => h.valid) rd.width p q
  have hu := rd.distinct (F := fun _ => univ) tiles hz hd zero_le_one hi.aemeasurable
  have hsub : ∀ᵐ X ∂μ, |number (fit X) p q| ≤
      1*RawSparse.count (fit X) (RawSparse.failed (active h τ p q) (fun _ => univ) X)
        (RawClip.a h τ 0 p) (RawClip.b h τ 0 q) := by
    filter_upwards [hd] with X hx
    rw [one_mul,abs_of_nonneg (show 0 ≤ number (fit X) p q from Nat.cast_nonneg _)]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro e he
    obtain ⟨he',hl,hr⟩ := Finset.mem_filter.mp he
    have hwidth := (hx.valid.1.proper _ he').2.1.le
    obtain ⟨k,hk,hmem⟩ := covers hh ht hp hq
      (show max p e.1 ∈ Icc p q from ⟨le_max_left ..,max_le hpq hl⟩)
    exact Finset.mem_filter.mpr ⟨he',k,RawSparse.mem_failed.mpr ⟨hk,trivial⟩,
      (le_max_right ..).trans hmem.2,hmem.1.trans (max_le hr hwidth)⟩
  have he := (hu hsub).2
  simp only [probReal_univ,Finset.sum_const,nsmul_eq_mul,mul_one,one_mul] at he
  have hk : 0 < RawSparse.factor b 1 T :=
    ShapeAbsorb.K_pos (ShapeSparse.budget_ge hb zero_le_one T)
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans (he.trans ?_))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (active_card hh ht p q)
    (by positivity)) le_rfl) le_rfl

end OracleCount.Penalised.Extreme.Fast.LocateCount
