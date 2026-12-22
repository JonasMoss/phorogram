module

public import H1Counts.Firsts
public import H1Counts.Density
public import Count.LeafBound

/-! The charge of one probability window for a general density, obtained from
the linear density by a change of the observations, and the count after
stopping. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ}

/-- Inverse of the linear distribution function. -/
def uncdf (t : ℝ) : ℝ := (√(1+8*t)-1)/2

theorem cdf_uncdf {t : ℝ} (ht : 0 ≤ t) : cdf (uncdf t) = t := by
  have := sq_sqrt (show 0 ≤ 1+8*t by positivity)
  unfold cdf uncdf; linarith

theorem uncdf_cdf {x : ℝ} (hx : 0 ≤ x) : uncdf (cdf x) = x := by
  unfold cdf uncdf
  rw [show 1+8*((x+x^2)/2) = (2*x+1)^2 by ring, sqrt_sq (by positivity)]; ring

theorem uncdf_meas : Measurable uncdf := by unfold uncdf; fun_prop

theorem uniform_uncdf : uniformTime.map uncdf = linearLaw := by
  have h : uniformTime = linearLaw.map cdf := linearLaw_map_cdf.symm
  rw [h, Measure.map_map uncdf_meas continuous_cdf.measurable]
  have h1 : uncdf ∘ cdf =ᵐ[linearLaw] id := by
    have h2 : ∀ᵐ x ∂linearLaw, x ∈ Ioc (0:ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2] with x hx using uncdf_cdf hx.1.le
  rw [Measure.map_congr h1, Measure.map_id]

def recode (f : ℝ → ℝ) (X : Fin n → ℝ) : Fin n → ℝ := fun i => uncdf (prim f (X i))

theorem Dens.recode_law (h : Dens f g) (n : ℕ) :
    MeasurePreserving (recode (n := n) f) (iidLaw (densLaw f) n) (iidLaw linearLaw n) := by
  have hm : Measurable (fun x : Fin n → ℝ => fun i => uncdf (x i)) :=
    Measurable.of_eval fun i => uncdf_meas.comp (measurable_pi_apply i)
  have hF : Measurable (fun (X : Fin n → ℝ) i => prim f (X i)) := Measurable.of_eval fun i =>
    (prim_cont h.cont).measurable.comp (measurable_pi_apply i)
  refine ⟨hm.comp hF, ?_⟩
  change (iidLaw (densLaw f) n).map ((fun x : Fin n → ℝ => fun i => uncdf (x i)) ∘
    fun X i => prim f (X i)) = _
  rw [← Measure.map_map hm hF, h.pi_map]
  have : IsProbabilityMeasure (uniformTime.map uncdf) := by rw [uniform_uncdf]; infer_instance
  rw [iidLaw, Measure.pi_map_pi (f := fun _ => uncdf) (fun _ => uncdf_meas.aemeasurable),
    uniform_uncdf]
  rfl

theorem recode_times {X : Fin n → ℝ} (hX : Reg f X) : sampleTimes n (recode f X) = times f X :=
  congrArg (draw n) (funext fun i => cdf_uncdf (hX.tmem i).1.le)

theorem Dens.positive (h : Dens f g) (n : ℕ) : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, 0 < f (X i) := by
  have := h.prob
  have h1 : ∀ᵐ x ∂densLaw f, 0 < f x := by
    rw [densLaw, ae_withDensity_iff (h.cont.measurable.ennreal_ofReal)]
    exact Eventually.of_forall fun x hx => by simpa using hx
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h1

/-- One window costs the square root of its expected count times a variable
with a universal fourth moment, for every density. -/
theorem general_charge :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 0 < n → ∀ a b : ℝ, 0 ≤ a → 0 < b →
      a+b ≤ 1 → b ≤ 1/2 → 1 ≤ (n:ℝ)*b →
      ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧
        Integrable (fun x => K x ^ 4) (iidLaw (densLaw f) n) ∧
        (∫ x, K x ^ 4 ∂iidLaw (densLaw f) n) ≤ M ∧
        ∀ᵐ x ∂iidLaw (densLaw f) n, ∀ v s l, Starts (times f x) v s l →
          ((n:ℝ)*b ≤ 2 ∨ HasEnergyOn v a (a+b) 1) →
          ((inWindow s a b).card:ℝ) ≤ √((n:ℝ)*b) * K x := by
  obtain ⟨M, hM, h⟩ := potential_charge
  refine ⟨M, hM, fun f g hD n hn a b ha hb hab hh hnb => ?_⟩
  obtain ⟨K, hK, h0, hi, h4, hc⟩ := h n hn a b ha hb hab hh hnb
  have hp := hD.recode_law n
  refine ⟨K ∘ recode f, hK.comp hp.measurable, fun x => h0 _, hp.integrable_comp_of_integrable hi, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ h4
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (hK.pow_const 4).aestronglyMeasurable]
    rfl
  · filter_upwards [hp.quasiMeasurePreserving.ae hc, hD.reg n] with X hX hr v s l hs
    rw [← recode_times hr] at hs
    exact hX v s l hs

/-- Every element is counted in one stopped cell. -/
theorem stop_count (pass : ℕ → ℕ → Prop) (d J : ℕ) {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Ioc (0:ℝ) 1) :
    (s.card:ℝ) ≤ ∑ k ∈ Finset.range (2^d),
        (if J = 0 ∨ pass d k then ((inWindow s (left d k) (width d)).card:ℝ) else 0) +
      ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
        ((if ¬ pass (d+p) q ∧ (p+1 = J ∨ pass (d+p+1) (2*q)) then
            ((inWindow s (left (d+p+1) (2*q)) (width (d+p+1))).card:ℝ) else 0) +
          (if ¬ pass (d+p) q ∧ (p+1 = J ∨ pass (d+p+1) (2*q+1)) then
            ((inWindow s (left (d+p+1) (2*q+1)) (width (d+p+1))).card:ℝ) else 0)) := by
  have hr (e k : ℕ) : left e k + width e = right e k := by
    rw [← right_sub_left e k, add_sub_cancel]
  let W (c : Prop) (e k : ℕ) : Finset ℝ := if c then inWindow s (left e k) (width e) else ∅
  have hW (c : Prop) (e k : ℕ) : ((W c e k).card:ℝ) =
      if c then ((inWindow s (left e k) (width e)).card:ℝ) else 0 := by
    unfold W; split_ifs <;> simp
  have hmem {c : Prop} {e k : ℕ} {x : ℝ} (hc : c) (hx : x ∈ s)
      (h : x ∈ Ioc (left e k) (right e k)) : x ∈ W c e k := by
    unfold W; rw [ite_eq_left hc]
    exact Finset.mem_filter.mpr ⟨hx, by rw [hr]; exact h⟩
  let C (p q i : ℕ) : Prop := ¬ pass (d+p) q ∧ (p+1 = J ∨ pass (d+p+1) i)
  have hsub : s ⊆ (Finset.range (2^d)).biUnion (fun k => W (J = 0 ∨ pass d k) d k) ∪
      (Finset.range J).biUnion fun p => (Finset.range (2^(d+p))).biUnion fun q =>
        W (C p q (2*q)) (d+p+1) (2*q) ∪ W (C p q (2*q+1)) (d+p+1) (2*q+1) := by
    intro x hx
    rcases stop_cell pass d J (hs x hx) with ⟨k, hk, h1, h2⟩ | ⟨p, hp, q, hq, hf, i, hi, h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, hmem h2 hx h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_range.mpr hp,
        Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq, ?_⟩⟩)
      rcases hi with rfl | rfl
      · exact Finset.mem_union_left _ (hmem ⟨hf, h2⟩ hx h1)
      · exact Finset.mem_union_right _ (hmem ⟨hf, h2⟩ hx h1)
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_biUnion_le (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun p _ => Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun q _ => Finset.card_union_le _ _)))))
  have hc' : (s.card:ℝ) ≤ _ := Nat.cast_le.mpr hc
  push_cast at hc'
  simp only [hW] at hc'
  convert hc'

end OracleCount
