module
public import GridCounts.VisitTransport
public import GridCounts.VisitEnergy
import Mathlib.Tactic

/-! # A single curve through the cumulative counts of an optimal path

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Control the
energy on every interval by the fluctuation between the extreme
knots and a deterministic cost depending on the slope bounds, price
bound and maximum natural length.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n j : ℕ} {a T G β β₀ R A B D E m M W : ℝ} {x : ℕ → ℝ}
  {f q : ℝ → ℝ} {z X : Fin n → ℝ}

theorem visit_prefix_eq (hn : 0 < n)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, countIn (Ioc 0 (visitClock f t)) (sampleTimes n X) =
      countIn (Ioc 0 t) (draw n z)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (n:ℝ)*visitNoise n f (draw n z) t =
      (countIn (Ioc 0 (visitClock f t)) (sampleTimes n X):ℝ) - n*visitClock f t := by
  rw [visitNoise_count hn,hc t ht]

theorem visit_scaled_chord {l r y u v : ℝ} (hn : 0 < n) (hlr : l < r)
    (ht : u ≤ v) (hM : v-u ≤ M*(r-l))
    (hw : |(n:ℝ)*y| ≤ W*√(n*(v-u))) :
    (n:ℝ)*(y^2/(r-l)) ≤ M*W^2 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs,mul_pow W,sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr ht))] at h
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hlr)]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((n:ℝ)*y)^2 := by ring
    _ ≤ W^2*(n*(v-u)) := h
    _ ≤ W^2*(n*(M*(r-l))) := by gcongr
    _ = _ := by ring

/-- A centred curve in probability time on the same sample as
the reference envelopes. The count identity is supplied almost
surely by visitTransport_counts. -/
theorem BestPath.visit_curve
    (hx : BestPath (latticeSites a (1/G))
      (histogramFee (observedMass n (draw n z)) q (samplePrice n T G β)) x j)
    (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (hu : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ M)
    (hE : BoundedSlope A B E f) (hD : BoundedSlope A B D q)
    (h₀ : 0 ≤ A) (h₁ : B ≤ 1) (hA : A ≤ x 0) (hB : x j ≤ B) (hlt : x 0 < x j)
    (ht : 0 < T) (hg : 0 < G) (hn : T^3 = (n:ℝ))
    (hgrid : 1 ≤ G/T) (hβ : |β| ≤ β₀) (hR : T*(x j-x 0) ≤ R)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, countIn (Ioc 0 (visitClock f t)) (sampleTimes n X) =
      countIn (Ioc 0 t) (draw n z))
    (hw : let u := visitClock f (x 0)
          let v := visitClock f (x j)
          |((countIn (Ioc 0 v) (sampleTimes n X):ℝ)-n*v)-
            ((countIn (Ioc 0 u) (sampleTimes n X):ℝ)-n*u)| ≤ W*√(n*(v-u))) :
    ∃ v : ℝ → ℝ,
      (∀ l r, HasEnergyOn v l r ((M*W^2+(2*D^2+2*E^2)*R^3+2*β₀*R)/m)) ∧
      ∀ i ≤ j, √(n:ℝ) * v (visitClock f (x i)) =
        (countIn (Ioc 0 (visitClock f (x i))) (sampleTimes n X):ℝ) - n*visitClock f (x i) := by
  have hn' : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (hn ▸ pow_pos ht 3)
  have hs (i : ℕ) (hi : i ≤ j) : x i ∈ Icc (0:ℝ) 1 :=
    ⟨(h₀.trans hA).trans (hx.ordered (Nat.zero_le i) hi),
      (hx.ordered hi le_rfl).trans (hB.trans h₁)⟩
  have hstart := hs 0 (Nat.zero_le j)
  have hstop := hs j le_rfl
  have hp := fun t ht => hm.le.trans (hl t ht)
  have he := hx.visit_energy (visitNoise_centred hf hp
    (inter_subset_right.trans (Icc_subset_Icc h₀ h₁)) n (draw n z))
    hE hD hA hB ht hg hn hgrid hβ hR
  have hchord := visit_scaled_chord (W := W)
    (y := visitNoise n f (draw n z) (x j) - visitNoise n f (draw n z) (x 0))
    hn' hlt ((visitClock_strict hf hm hl hstart hstop hlt).le)
    (visitClock_upper hf hp hu hstart.1 hlt.le hstop.2)
    (by rw [mul_sub,visit_prefix_eq hn' hc hstop,visit_prefix_eq hn' hc hstart]; exact hw)
  obtain ⟨v,hv,hmatch,_,_⟩ := visit_density_curve (visitNoise n f (draw n z)) hx.inc hs
    hf hm hl (Nat.cast_nonneg n)
  exact ⟨v,fun l r => (hv l r).mono le_rfl le_rfl
    (div_le_div_of_nonneg_right (he.trans (add_le_add (add_le_add hchord le_rfl) le_rfl)) hm.le),
    fun i hi => (hmatch i hi).trans (visit_prefix_eq hn' hc (hs i hi))⟩

end OracleCount.GridCone
