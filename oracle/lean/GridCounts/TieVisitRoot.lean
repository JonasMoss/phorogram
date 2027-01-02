module
public import GridCounts.TieVisitCurve
import Mathlib.Tactic

/-! # Visits to one root for paths with small sample excess

For oracle/notes/ratio-one-general.md, §5, Step 3a(a). The fluctuation
is taken over the fixed window, even for knots restricted to a single
dyadic root. The two random bounds can depend on the same sample.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def tieVisitFactor (m M D E R : ℝ) :=
  1 + (M + (2*D^2+2*E^2)*R^3 + 2)/m

private theorem absorb {m M D E R W U : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hR : 0 ≤ R) (hU : 0 ≤ U) :
    (1+(M*W^2+(2*D^2+2*E^2)*R^3+2)/m)*U ≤
      tieVisitFactor m M D E R*(1+U*(1+W^2)) := by
  have hw : 1 ≤ 1 + W^2 := le_add_of_nonneg_right (sq_nonneg _)
  have he : 1+(M*W^2+(2*D^2+2*E^2)*R^3+2)/m ≤ tieVisitFactor m M D E R*(1+W^2) := by
    unfold tieVisitFactor
    rw [add_mul 1 _ (1+W^2),one_mul,div_mul_eq_mul_div,
      add_mul _ _ (1+W^2),add_mul _ _ (1+W^2)]
    refine add_le_add hw (div_le_div_of_nonneg_right ?_ hm.le)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hM) (le_mul_of_one_le_right (by positivity) hw))
      (le_mul_of_one_le_right (by norm_num) hw)
  refine (mul_le_mul_of_nonneg_right he hU).trans ?_
  rw [mul_assoc,mul_comm (1+W^2)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by unfold tieVisitFactor; positivity)

theorem tie_visit_root :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n d k J : ℕ} {T G A B m M E R : ℝ},
      VisitData f n T G A B m M E R → A < B →
      visitClock f B - visitClock f A ≤ 1/2 → 1 ≤ (n:ℝ)*(visitClock f B - visitClock f A) →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+J) →
      ∃ V : (Fin n → ℝ) → ℝ, Measurable V ∧ (∀ z, 0 ≤ V z) ∧
        Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ H ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ {S : Set ℝ} {F : ℝ → ℝ → ℝ}
          {x : ℕ → ℝ} {j : ℕ} {q : ℝ → ℝ} {D : ℝ},
          BestPath S F x j → x 0 = A → x j = B → BoundedSlope A B D q →
          (n:ℝ)*(pathCost (histogramFee (observedMass n (draw n z)) q 0) x 0 j -
            histogramFee (observedMass n (draw n z)) q 0 A B) ≤ 1 →
          ((((clockKnots f x j A B).filter fun y => y ∈ Ioc (left d k) (right d k)).image
            (cellOf (d+J))).card:ℝ) ≤ tieVisitFactor m M D E R*V z*√((2:ℝ)^J) := by
  obtain ⟨C,hC,hb⟩ := visit_block
  obtain ⟨L,hL,ho⟩ := visit_oscillation_interval 32
  refine ⟨20*(1+C+L),by positivity,?_⟩
  intro f _ n d k J T G A B m M E R h hab hs ht hd hk hJ
  have hc := visitClock_strict h.cont h.pos h.lower
    ⟨h.start,h.ordered.trans h.stop⟩ ⟨h.start.trans h.ordered,h.stop⟩ hab
  obtain ⟨U,hu,hU,hi,ha,hv⟩ := hb n d k J T h.time h.cube.symm hd hk hJ
  obtain ⟨W,hw,_,hj,hl,hp⟩ := ho n T _ _ h.time h.cube.symm measureReal_nonneg hc
    measureReal_le_one hs ht
  let V := fun X => 1 + U X * (1 + W X ^ 2)
  have hV : Measurable V := by unfold V; fun_prop
  have hV₂ : Measurable (fun X => V X ^ 2) := hV.pow_const _
  obtain ⟨hVi,hVb⟩ := visit_osc_product hu hw hi hj ha hl
  have ht' := visitTransport_law f n
  refine ⟨V ∘ visitTransport f,hV.comp ht'.measurable,fun z => ?_,
    (ht'.integrable_comp hV₂.aestronglyMeasurable).mpr hVi,?_,?_⟩
  · simp only [Function.comp_apply,V]
    have := hU (visitTransport f z)
    positivity
  · have he := integral_map ht'.measurable.aemeasurable
      (hV₂.aestronglyMeasurable (μ := (iidLaw (densLaw f) n).map (visitTransport f)))
    rw [ht'.map_eq] at he
    exact he.ge.trans hVb
  filter_upwards [visitTransport_ae h.cont h.pos h.lower (hv.and hp)] with z hz
  obtain ⟨hcount,hinj,hpos,hv',hp'⟩ := hz
  intro S F x j q D hx hA hB hq he
  obtain ⟨v,hen,hh⟩ := h.tie_curve hab hcount hinj hpos (hp' _ ⟨hc.le,le_rfl⟩) hx hA hB hq he
  refine (hv' _ v _ hen (fun _ hy => (Finset.mem_filter.mp hy).2)
    (fun y hy => hh y (Finset.mem_filter.mp hy).1)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (absorb h.pos (h.pos.le.trans h.max_ge) h.size_nonneg (hU _)) (sqrt_nonneg _)

end OracleCount.GridCone
