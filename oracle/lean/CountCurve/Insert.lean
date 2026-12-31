import CountCurve.Split
import Penalised.BoundaryLimit

/-! # Inserting cuts at the ends of the blocks, with control of the number of bins -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised

variable {n : ℕ} {X : Fin n → ℝ} {B C D : Bins} {Z : Finset ℝ} {w q : ℝ} {f : ℝ → ℝ}

theorem refines_card (hb : Valid w B) (hc : Valid w C) (h : Refines C B) :
    B.card ≤ C.card := by
  classical
  have : ∀ b ∈ B, ∃ e ∈ C, b.1 ≤ e.1 ∧ e.2 ≤ b.2 := by
    intro b hbB
    obtain ⟨p1, p2, p3⟩ := hb.1.proper b hbB
    obtain ⟨e, he, h1, h2⟩ := hc.1.covers ((b.1+b.2)/2) ⟨by linarith, by linarith⟩
    obtain ⟨d, hd, h3, h4⟩ := h e he
    rcases hb.1.sep b hbB d hd with rfl | h5 | h5
    · exact ⟨e, he, h3, h4⟩
    · linarith
    · linarith
  choose! φ hφ h1 h2 using this
  refine Finset.card_le_card_of_injOn φ hφ fun a ha b hb' e => ?_
  have a1 := h1 a ha
  have a2 := h2 a ha
  have b1 := h1 b hb'
  have b2 := h2 b hb'
  rw [e] at a1 a2
  have pe := (hc.1.proper _ (hφ b hb')).2.1
  rcases hb.1.sep a ha b hb' with h | h | h
  · exact h
  · linarith
  · linarith

theorem repair_count (hw : 0 < w) (hb : Valid w B) (hs : SeparatedCuts w Z)
    (hf : ∀ z ∈ Z, FineAt w z B) {v L : ℝ → ℝ} (hl : ∀ z ∈ Z, LocalHeights X w z (v z) (L z)) :
    ∃ D, Valid w D ∧ HasCuts Z D ∧ ChangedOnly w Z B D ∧ ChangedOnly w Z D B ∧
      D.card ≤ B.card + 2*Z.card ∧ B.card ≤ D.card + 3*Z.card ∧
      energy X B - energy X D ≤ 6*w*∑ z ∈ Z, L z ^ 2 ∧
      fitDistSq X B D ≤ 24*w*∑ z ∈ Z, L z ^ 2 := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨B,hb,by simp [HasCuts],by simp [ChangedOnly],by simp [ChangedOnly],
      by simp,by simp,by simp,by simp [fitDistSq]⟩
  | @insert z Z hz ih =>
    have mem (y) (hy : y ∈ Z) : y ∈ insert z Z := Finset.mem_insert_of_mem hy
    have hz' := Finset.mem_insert_self z Z
    have sep (y) (hy : y ∈ Z) : 6*w ≤ |z-y| :=
      hs.2 z hz' y (mem y hy) (by rintro rfl; contradiction)
    obtain ⟨C,hc,hcut,hbc,hcb,hk1,hk2,hen,hdi⟩ := ih
      ⟨fun y hy => hs.1 y (mem y hy),
        fun y hy u hu => hs.2 y (mem y hy) u (mem u hu)⟩
      (fun y hy => hf y (mem y hy)) (fun y hy => hl y (mem y hy))
    obtain ⟨D,hd,hzD,hk',hk,hD,hC⟩ := boundary_repair hw (hs.1 z hz').1 (hs.1 z hz').2 hc
      (hcb.preserves hw sep (hf z hz'))
    have hcd : ChangedOnly w {z} C D := fun e he hn => ⟨z,by simp,hC e he hn⟩
    have hdc : ChangedOnly w {z} D C := fun e he hn => ⟨z,by simp,hD e he hn⟩
    obtain ⟨he,hdist⟩ := boundary_cost hc hd hw hC hD (hl z hz')
    have c1 := Finset.card_sdiff_add_card_inter C D
    have c2 := Finset.card_sdiff_add_card_inter D C
    rw [Finset.inter_comm] at c2
    refine ⟨D,hd,?_,?_,hdc.chain hcb,?_,?_,?_,?_⟩
    · intro y hy e hem
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hzD e hem
      by_cases h : e ∈ C
      · exact hcut y hy e h
      obtain ⟨h1,h2⟩ := hD e hem h
      rcases le_abs.mp (sep y hy) with h'|h'
      · right; linarith
      · left; linarith
    · intro e hem hn
      by_cases h : e ∈ C
      · exact ⟨z,hz',hC e h hn⟩
      obtain ⟨y,hy,ht⟩ := hbc e hem h
      exact ⟨y,mem y hy,ht⟩
    · rw [Finset.card_insert_of_notMem hz]; omega
    · rw [Finset.card_insert_of_notMem hz]; omega
    · rw [Finset.sum_insert hz]
      linarith
    · rw [Finset.sum_insert hz,fitDistSq_add hbc hcd sep hb.1 hc.1 hd.1]
      change fitDistSq X C D ≤ _ at hdist
      linarith

/-- For every partition there is one with cuts at Z, about the same number of bins, and a score
that is smaller by at most ε after the distance of the fits is paid. -/
def InsertCount (X : Fin n → ℝ) (w : ℝ) (Z : Finset ℝ) (ε : ℝ) : Prop :=
  ∀ B, Valid w B → ∃ D, Valid w D ∧ HasCuts Z D ∧
    D.card ≤ B.card + 7*Z.card ∧ B.card ≤ D.card + 7*Z.card ∧
    w * (lsScore X 0 B - lsScore X 0 D + (n:ℝ)/2 * fitDistSq X D B) ≤ ε

theorem insert_count (hf : H1Density f) (hw : 0 < w) (hs : SeparatedCuts w Z) {U : ℝ → ℝ}
    (hu : ∀ z ∈ Z, BoundaryNoise X f w z (U z)) {ε : ℝ}
    (hε : 360*n*w^3*(∑ z ∈ Z, boundaryEnergy f w z) + 60*n*(∑ z ∈ Z, U z ^ 2) ≤ ε) :
    InsertCount X w Z ε := by
  intro B hb
  let L := fun z => √(6*w*boundaryEnergy f w z) + U z / w
  obtain ⟨C,hc,hcb,hk,hf'⟩ := refine_at_cuts hb hw Z
  obtain ⟨D,hd,ht,_,_,k1,k2,hen,hdi⟩ := repair_count (v := f) (L := L) hw hc hs hf'
    (fun z hz => boundary_heights hf hw (hs.mem hw hz) (hu z hz))
  have k3 := refines_card hb hc hcb
  refine ⟨D,hd,ht,by omega,by omega,le_trans ?_ hε⟩
  have href : fitDistSq X C B = energy X C - energy X B := refinement_distance hcb hc.1 hb.1 X
  have hdist := fitDistSq_tri hb.1 hc.1 hd.1 X
  rw [href] at hdist
  have hn : 0 ≤ (n:ℝ) := by positivity
  have h1 : lsScore X 0 B - lsScore X 0 D + (n:ℝ)/2 * fitDistSq X D B ≤
      30*n*w*(∑ z ∈ Z, L z ^ 2) := by
    unfold lsScore
    linarith only [mul_le_mul_of_nonneg_left hen hn,
      mul_le_mul_of_nonneg_left hdi hn,mul_le_mul_of_nonneg_left hdist hn]
  refine (mul_le_mul_of_nonneg_left h1 hw.le).trans ?_
  have hsum := Finset.sum_le_sum (s := Z) fun z hz =>
    boundary_height_sq f n hw (hs.mem hw hz) (U z)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hh := mul_le_mul_of_nonneg_left hsum hw.le
  rw [mul_add,← mul_assoc w (2*n/w),mul_div_cancel₀ _ hw.ne'] at hh
  unfold L
  linarith only [hh]

theorem insert_likely {c ε η : ℝ} {w : ℕ → ℝ} (hf : H1Density f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0 < ε) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ Z : Finset ℝ, SeparatedCuts (w n) Z →
      w n * Z.card ≤ ρ →
      (iidLaw (densLaw f) n).real {X | ¬InsertCount X (w n) Z ε} ≤ η := by
  obtain ⟨K,hK,hrand⟩ := boundary_random hf
  obtain ⟨δ,hδ,hsmall⟩ := Penalised.boundary_small hf
    (by positivity : 0 < ε/2/(360*(2*c)^3))
  let b := ε/120
  have hb : 0 < b := by unfold b; positivity
  let ρ := min δ (η*b/K)
  refine ⟨ρ,by unfold ρ; positivity,?_⟩
  filter_upwards [width_window hc zero_lt_one hw,
    hw.eventually_lt_const (by linarith : c < 2*c)] with n hn hu Z hs hsize
  have hw' := hn.2.1
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn.1
  have hcub : (n:ℝ)*(w n)^3 ≤ (2*c)^3 := by
    have h := pow_le_pow_left₀ (by positivity) hu.le 3
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact h
  obtain ⟨hδ',hprob⟩ := le_min_iff.mp hsize
  have h2 : 360*n*(w n)^3*(∑ z ∈ Z, boundaryEnergy f (w n) z) ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 360*(2*c)^3)).mp
      (hsmall _ hw' Z hs hδ')
    have hne : 0 ≤ ∑ z ∈ Z, boundaryEnergy f (w n) z :=
      Finset.sum_nonneg fun z hz => boundaryEnergy_nonneg f hw' (hs.mem hw' hz)
    unfold boundaryEnergy at *
    linarith only [h,mul_le_mul_of_nonneg_right hcub hne]
  have ht := boundary_tail (w := w n) (K := K) (Z := Z) hf hn' hb (fun z hz =>
    hrand n (w n) z hw' hn.2.2.2.1 (hs.mem hw' hz))
  have ht' : K*(w n*Z.card)/b ≤ η := by
    rw [div_le_iff₀ hb,mul_comm K]
    exact (le_div_iff₀ hK).mp hprob
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine le_trans ?_ (ht.trans ht')
  refine measureReal_mono ?_
  intro X hx
  by_contra hU
  simp only [mem_ofPred_eq,not_not] at hU
  obtain ⟨U,hU,h3⟩ := hU
  refine hx (insert_count hf hw' hs hU ?_)
  unfold b at h3
  linarith only [h2,h3]

/-- The loss of the new partition, with a small weight of either sign. -/
theorem insert_tilt (hf : ContinuousOn f (Icc 0 1)) (hq : |q| ≤ 1/4) (hb : Valid w B)
    (hd : Valid w D) (hw : 0 < w) {ε : ℝ}
    (h : w * (lsScore X 0 B - lsScore X 0 D + (n:ℝ)/2 * fitDistSq X D B) ≤ ε) :
    -lsScore X 0 D + q*n*histLoss f X D ≤
      -lsScore X 0 B + q*n*histLoss f X B + 4*q^2*n*histLoss f X B + ε/w := by
  classical
  have h1 : lsScore X 0 B - lsScore X 0 D + (n:ℝ)/2 *
      (∫ t in (0:ℝ)..1, (histogram X D t - histogram X B t)^2) ≤ ε/w := by
    rw [le_div_iff₀ hw, mul_comm]; exact h
  have hfit : ∀ {C : Bins}, Valid w C →
      IntervalIntegrable (fun t => (histogram X C t - f t)^2) volume 0 1 := by
    intro C hC
    have hm : MemLp (histogram X C) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
      (memLp_two_iff_integrable_sq (hC.1.histogram_integrable X).1.aestronglyMeasurable).mpr
        (hC.1.integrate X (fun c _ => c^2) (fun _ => continuous_const)).1.1
    have hn : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
      have hc : ContinuousOn f (uIcc 0 1) := by rw [uIcc_of_le zero_le_one]; exact hf
      exact (memLp_two_iff_integrable_sq hc.intervalIntegrable.1.aestronglyMeasurable).mpr
        (hc.pow 2).intervalIntegrable.1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hm.sub hn).integrable_sq
  have hj := boundary_dist_int hd.1 hb.1 X
  have bound := intervalIntegral.integral_mono_on zero_le_one
    (((hfit hd).sub (hfit hb)).const_mul q)
    ((hj.const_mul (1/2:ℝ)).add ((hfit hb).const_mul (4*q^2)))
    (fun t _ => show q*((histogram X D t - f t)^2 - (histogram X B t - f t)^2) ≤
        (1/2:ℝ)*(histogram X D t - histogram X B t)^2 + 4*q^2*(histogram X B t - f t)^2 by
      linarith [mul_le_mul_of_nonneg_right (abs_le.mp hq).2
          (sq_nonneg (histogram X D t - histogram X B t)),
        sq_nonneg ((histogram X D t - histogram X B t)/2 - 2*q*(histogram X B t - f t))])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hfit hd) (hfit hb),
    intervalIntegral.integral_add (hj.const_mul _) ((hfit hb).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at bound
  simp only [histLoss]
  linarith only [h1,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n)]

end OracleCount.CountCurve
