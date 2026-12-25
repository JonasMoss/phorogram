module

public import TameBins.ProfileLawInterface
public import TameBins.SparseDetChart
public import TameBins.FiniteSample
import Mathlib.Tactic

/-!
# Section 7 of the contents law: one window

The places between `α` and `β` are again a far region, so the lemmas for `lastIn` apply. In one
window the counts are close to the limits of the integrals.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Assembly
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {M z r₀ Y α β : ℝ} {r₁ : EReal}

/-! ## Places and regions -/

theorem between_eq (h : Frame f D n M z r₀ r₁ Y) (h0 : 0 ≤ α) (h1 : β ≤ Y) :
    between f n r₀ r₁ α β = place f n r₀ ⁻¹' Ioo α β := by
  ext x
  exact ⟨fun h => h.2, fun hx =>
    ⟨(Prob.place_mem h x).1 ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩, hx⟩⟩

/-- The integral of 1 is the length of the window. -/
theorem total_one (h : Frame f D n M z r₀ r₁ Y) (h0 : 0 ≤ α) (hab : α ≤ β) (h1 : β ≤ Y) :
    total (fun _ => 1) f n z r₀ r₁ α β = β - α := by
  have hf := h.density
  have := hf.tail
  have hs := Prob.spread h (Ioo α β) (Ioo_subset_Ioo h0 h1) measurableSet_Ioo
  have hm := (Prob.place_cont (n := n) (r₀ := r₀) hf).measurable
  rw [Measure.map_apply hm measurableSet_Ioo, Real.volume_Ioo] at hs
  have h2 := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_natCast,
    ← measureReal_def, hf.real_eq (hm measurableSet_Ioo)] at h2
  rw [total, between_eq h h0 h1]
  simp only [one_mul]
  rw [integral_const_mul]; exact h2

/-- The number of bins with `k ≥ 1` observations, or for `k = 0` of all occupied bins, from the
counts `u 1, ..., u n`. -/
def tally (n : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then ∑ j ∈ Finset.range n, u (j + 1) else u k

theorem allAt_eq (hn : 0 < n) (J : Set ℝ) (X : Fin n → ℝ) (P : Bins) :
    allAt f r₀ r₁ J X P = ∑ k ∈ Finset.range n, lastAt f r₀ r₁ J X P (k + 1) := by
  classical
  let p (e : ℝ × ℝ) : Prop := ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧
    place f n r₀ (X i) ∈ J ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i
  let m (e : ℝ × ℝ) : ℕ := (Finset.univ.filter fun i => X i ∈ Ico e.1 e.2).card
  have hm (e : ℝ × ℝ) : (n : ℝ) * sampleMass X e.1 e.2 = m e := by
    rw [OracleCount.sampleMass_card, mul_div_cancel₀ _ (by positivity)]
  have hcard (q : ℝ × ℝ → Prop) [DecidablePred q] :
      {e ∈ (P : Set (ℝ × ℝ)) | q e}.ncard = (P.filter q).card := by
    rw [← ncard_coe_finset]; congr 1; ext e; simp
  have h1 : ∀ e ∈ P.filter p, m e - 1 ∈ Finset.range n := fun e _ => by
    have : m e ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [Finset.mem_range]; omega
  rw [allAt, hcard p, Finset.card_eq_sum_card_fiberwise h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lastAt, hcard fun e => (n : ℝ) * sampleMass X e.1 e.2 = (k + 1 : ℕ) ∧ p e,
    Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  rw [hm, Nat.cast_inj]
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨i, hi, -⟩ := id h2
    have : 0 < m e := Finset.card_pos.2 ⟨i, by simpa using hi⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h3, by omega⟩

/-- **The bridge.** The places between `α` and `β` are a region of the old kind, with the same
counts. -/
theorem between_seg (h : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) (h0 : 0 < α) (hab : α < β)
    (h1 : β < Y) : ∃ a b : ℝ, between f n r₀ r₁ α β = seg a b ∧
      ∀ (X : Fin n → ℝ) P, tallyAt f r₀ r₁ (Ioo α β) X P = tally n (lastIn a b X P) := by
  have hV := Sparse.Det.chart h hM
  obtain ⟨a, ha⟩ := hV.onto α h0 (hab.trans h1)
  obtain ⟨b, hb⟩ := hV.onto β (h0.trans hab) h1
  have key : between f n r₀ r₁ α β = seg a b := by
    rw [between_eq h h0.le h1.le]
    ext x
    simp only [mem_preimage, mem_Ioo, seg, mem_ofPred_eq, EReal.coe_lt_coe_iff]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨hV.lt_of_lt (by rw [ha]; exact h2), hV.lt_of_lt (by rw [hb]; exact h3)⟩
    · rintro ⟨h2, h3⟩
      have h5 : place f n r₀ x < β := by
        rw [← hb]; exact hV.lt (by rw [hb]; linarith) (by rw [hb]; exact h1) h3
      refine ⟨?_, h5⟩
      have h6 := hV.strict a x (hV.lt_place (by rw [ha]; exact h0)).le h2 (by rw [ha]; linarith)
      rwa [ha] at h6
  have hlast (X : Fin n → ℝ) (P k) :
      lastAt f r₀ r₁ (Ioo α β) X P k = lastIn a b X P k := by
    rw [lastAt, lastIn]
    congr 1; ext e
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i =>
      and_congr_right fun _ => ?_
    rw [← key, ← and_assoc]; rfl
  refine ⟨a, b, key, fun X P => funext fun k => ?_⟩
  rw [tallyAt, tally, allAt_eq h.one_le]
  simp only [hlast]

/-! ## The law in one window -/

variable {ε : ℝ} {R : ℕ → ℝ} {R₁ : ℕ → EReal} {Z a b A : ℕ → ℝ} {ρ : ℕ → ℝ → ℝ}

theorem window_order (h : Window f D ε M z R R₁ Z a b) :
    ∀ᶠ n in atTop, Frame f D n M z (R n) (R₁ n) (Z n) ∧ 0 < a n ∧ a n < b n ∧ b n < Z n := by
  filter_upwards [h.frame, h.start, h.long.eventually_gt_atTop 0, h.room 1,
    eventually_gt_atTop 1] with n h1 h2 h3 h4 h5
  have h6 : (1 : ℝ) < n := by exact_mod_cast h5
  have h7 := Real.log_pos h6
  exact ⟨h1, lt_of_lt_of_le (by positivity) h2, by linarith, by linarith⟩

/-- **One window.** With high probability the number of bins and the first `K` counts are close to
multiples of `A n`. -/
theorem window_count (hρ : IsProfile ρ) (hε : 0 < ε) (hM : ε ≤ M)
    (h : Window f D ε M z R R₁ Z a b) (hA : Tendsto A atTop atTop) {c : ℝ} {I : ℕ → ℝ}
    (h1 : Tendsto (fun n => total (fun _ => 1) f n z (R n) (R₁ n) (a n) (b n) / A n) atTop (𝓝 c))
    (hI : ∀ k, Tendsto (fun n => total (ρ k) f n z (R n) (R₁ n) (a n) (b n) / A n) atTop (𝓝 (I k)))
    (K : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in atTop, (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      ∀ k ∈ Finset.range K, |(tallyAt f (R n) (R₁ n) (Ioo (a n) (b n)) X P k : ℝ) - I k * A n| ≤
        θ * A n} ≤ θ := by
  set η := θ / 2 / (|c| + 1) with hη
  have hη0 : 0 < η := by positivity
  let S (k n : ℕ) : Set (Fin n → ℝ) := {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
    |(tallyAt f (R n) (R₁ n) (Ioo (a n) (b n)) X P k : ℝ) -
      total (ρ k) f n z (R n) (R₁ n) (a n) (b n)| ≤ η * (b n - a n)}
  have hS : Tendsto (fun n => ∑ k ∈ Finset.range K, (samples f n).real (S k n)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range K)]
    exact tendsto_finsetSum _ fun k _ => hρ.law ε M hε hM f D z R R₁ Z a b h k η hη0
  have hI' : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K,
      |total (ρ k) f n z (R n) (R₁ n) (a n) (b n) / A n - I k| < θ / 2 := by
    refine (Finset.eventually_all _).2 fun k _ => ?_
    simpa [Real.dist_eq] using (hI k).eventually (Metric.ball_mem_nhds _ (half_pos hθ))
  filter_upwards [window_order h, hA.eventually_gt_atTop 0, h1.eventually_lt_const
    (show c < |c| + 1 by linarith [le_abs_self c]), hI', hS.eventually_le_const hθ]
    with n ⟨w1, w2, w3, w4⟩ hA0 hlen hI' hS
  have := w1.density.prob_samples n
  rw [total_one w1 w2.le w3.le w4.le, div_lt_iff₀ hA0] at hlen
  refine (measureReal_mono (s₂ := ⋃ k ∈ Finset.range K, S k n) (fun X hX => ?_)
    (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans hS)
  by_contra hno
  simp only [mem_iUnion, not_exists] at hno
  obtain ⟨τ, hτ, h2⟩ := Finite.common_tol (Finset.range K)
    (P := fun k P => |(tallyAt f (R n) (R₁ n) (Ioo (a n) (b n)) X P k : ℝ) -
      total (ρ k) f n z (R n) (R₁ n) (a n) (b n)| ≤ η * (b n - a n))
    fun k hk => not_not.1 (hno k hk)
  refine hX ⟨τ, hτ, fun P hP k hk => ?_⟩
  have h3 := h2 P hP k hk
  have h4 : |total (ρ k) f n z (R n) (R₁ n) (a n) (b n) - I k * A n| ≤ θ / 2 * A n := by
    have e : total (ρ k) f n z (R n) (R₁ n) (a n) (b n) - I k * A n =
        (total (ρ k) f n z (R n) (R₁ n) (a n) (b n) / A n - I k) * A n := by field_simp
    rw [e, abs_mul, abs_of_pos hA0]
    exact mul_le_mul_of_nonneg_right (hI' k hk).le hA0.le
  have h5 : η * (b n - a n) ≤ θ / 2 * A n := by
    refine (mul_le_mul_of_nonneg_left hlen.le hη0.le).trans_eq ?_
    rw [hη]; field_simp
  linarith [abs_sub_le (tallyAt f (R n) (R₁ n) (Ioo (a n) (b n)) X P k : ℝ)
    (total (ρ k) f n z (R n) (R₁ n) (a n) (b n)) (I k * A n)]

end TameBins.Profile.Assembly
