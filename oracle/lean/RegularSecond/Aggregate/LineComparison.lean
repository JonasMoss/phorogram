module

public import RegularSecond.Aggregate.LineRandom

public import RegularSecond.Aggregate.LineMoment
public import RegularSecond.Aggregate.Line

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

namespace Anchored
open LineSpline
open Spline (menu_ord ord_small)
variable {v : ℝ → ℝ} {C c η : ℝ} {U Ω : Set ℝ} {k : ℕ → ℝ → ℝ → ℝ}


def Controls (f v : ℝ → ℝ) (Q : Score) (η : ℝ) : Prop :=
  ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
    ∀ m ∈ menu n, ∀ j ∈ menu n, Q n m X ≤ Q n j X →
      lossAt f m X ≤ lossAt f j X +
        η * (gap (LineSpline.pr v) n m + gap (LineSpline.pr v) n j) + Y ⟨n,X⟩

theorem spline_control (D : LineSpline.Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) (he : 0 < η) :
    Controls f v (fun n => lineCrit (k n)) η := by
  obtain ⟨Y,hy,hY⟩ := slope_remainder D P hc K
  obtain ⟨Z,hz,hZ⟩ := rho_remainder D P hc K
  have he' : 0 < η/2 := by positivity
  obtain ⟨A,ha,hW⟩ := wave_gap D hc he'
  obtain ⟨B,hb,hB⟩ := diagonal_gap D hc he'
  let L := 2 + 1/(2*(η/2))
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨_, ((hy.scale (show 0 ≤ L+A+B by positivity)).add
    (hz.scale (by norm_num : (0:ℝ) ≤ 2))).scale (by norm_num : (0:ℝ) ≤ 2),?_⟩
  filter_upwards [hY,hZ,hW,hB,drift_gap D hc he',nums D hc] with n h1 h2 hw hb' hd O
  filter_upwards [h2] with X hx
  obtain ⟨d,E,R,hr,hu,hd'⟩ := h1 X
  have hs := (mul_le_mul_of_nonneg_right (show 1 ≤ R^2 by nlinarith)
    (by positivity : 0 ≤ (n:ℝ)^(-(5/6):ℝ))).trans hu
  rw [one_mul] at hs
  let g := linePilot (k n) X
  let r := fun m : ℕ => rho f (1/m) (fun x => g x - f x) X
  let e := fun m => exc f v d c (fun x => g x - f x) r n m
  let t := base f g X + sig v d (gap4 c n)/(6 * bestCount (LineSpline.pr v) n ^ 2)
  have eq (m) (hm : m ∈ menu n) : lineCrit (k n) m X = lossAt f m X + t + e m := by
    have hm0 := (O.menu m hm).1
    have hg : MemLp g 2 volume := (pilot_spl (K n O.one) X).sq
    change (∫ x, (hist (1/m) 0 X x - g x)^2) = _
    rw [crit_eq (by positivity) D.h1.sq hg,lossAt]
    unfold t e exc r
    ring
  have bound (m) (hm : m ∈ menu n) : |e m| ≤
      η * gap (LineSpline.pr v) n m + ((L+A+B)*Y ⟨n,X⟩ + 2*Z ⟨n,X⟩) := by
    have h3 := hd m hm R _ hr hd'
    dsimp only at h3
    apply (exc_le D E O.pos O.le (O.menu m hm).1 O.Mpos r).trans
    unfold r g L at *
    linarith only [h3,hw m hm,hx m hm,hb' m hm,mul_le_mul_of_nonneg_left hs ha,
      mul_le_mul_of_nonneg_left hs hb,mul_le_mul_of_nonneg_left hu hl]
  intro m hm j hj h
  rw [eq m hm,eq j hj] at h
  linarith only [h,(abs_le.mp (bound m hm)).1,(abs_le.mp (bound j hj)).2]

variable {ι : Type} {s : Finset ι}

/-- The weights can depend on the whole sample. If an ensemble prefers m to
j, at least one positive-weight member weakly prefers m to j. -/
theorem controls_mix (hne : s.Nonempty) (Q : ι → Score) (w : Weight ι)
    (hw : ∀ n X i, 0 < w n X i)
    (h : ∀ i ∈ s, Controls f v (Q i) η) : Controls f v (mix s Q w) η := by
  classical
  choose! Y hY hy using h
  have hs (t : Finset ι) (ht : t ⊆ s) : Remainder f (fun d => ∑ i ∈ t, Y i d) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Remainder.zero (f := f))
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hY i (ht (Finset.mem_insert_self _ _))).add
        (ih ((Finset.subset_insert _ _).trans ht))
  refine ⟨_,hs s (Finset.Subset.refl _),?_⟩
  filter_upwards [(eventually_all_finset s).mpr hy] with n hn
  filter_upwards [(eventually_all_finset s).mpr hn] with X hx m hm j hj hle
  have hex : ∃ i ∈ s, Q i n m X ≤ Q i n j X := by
    by_contra! hbad
    exact hle.not_gt (Finset.sum_lt_sum_of_nonempty hne fun i hi =>
      mul_lt_mul_of_pos_left (hbad i hi) (hw n X i))
  obtain ⟨i,hi,hij⟩ := hex
  exact (hx i hi m hm j hj hij).trans (add_le_add le_rfl (Finset.single_le_sum
    (f := fun a => Y a ⟨n,X⟩) (fun a ha => (hY a ha).1 _) hi))

end Anchored
end OracleCount.RegularSecond.Aggregate
