import Greedy.StuckSample
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stopped means stopped

Theorem 3 of oracle/entries/greedy.md. If f is monotone on a bin and no single cut of the bin
lowers the loss, then no finite set of cuts does. If f is linear on the bin, a set of cuts gains at
most twice as much as the best one of them alone. The sample is any list of points.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ}

/-- The primitive of a function that is monotone inside a bin is convex on the bin. -/
theorem primitive_convex {u v : ℝ} (hf : MonotoneOn f (Ioo u v))
    (h1 : IntervalIntegrable f volume u v) :
    ConvexOn ℝ (Icc u v) (fun x => ∫ y in u..x, f y) := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc u v) ?_
  intro x y z hx hz hxy hyz
  have huv : u ≤ v := hx.1.trans hx.2
  have sub {a b : ℝ} (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
      IntervalIntegrable f volume a b := h1.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le huv]; exact Icc_subset_Icc ha hb)
  have hy : y ∈ Ioo u v := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
  have i1 := sub hx.1 hxy.le hy.2.le
  have i2 := sub hy.1.le hyz.le hz.2
  have e1 := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hx.1 hx.2) i1
  have e2 := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hy.1.le hy.2.le) i2
  have b1 : ∫ w in x..y, f w ≤ ∫ _ in x..y, f y :=
    intervalIntegral.integral_mono_on_of_le_Ioo hxy.le i1 intervalIntegrable_const
      fun w hw => hf ⟨hx.1.trans_lt hw.1, hw.2.trans hy.2⟩ hy hw.2.le
  have b2 : ∫ _ in y..z, f y ≤ ∫ w in y..z, f w :=
    intervalIntegral.integral_mono_on_of_le_Ioo hyz.le intervalIntegrable_const i2
      fun w hw => hf hy ⟨hy.1.trans hw.1, hw.2.trans_le hz.2⟩ hw.1.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
  have p1 := sub_pos.mpr hxy
  have p2 := sub_pos.mpr hyz
  refine le_trans (b := f y) ?_ ?_
  · rw [div_le_iff₀ p1]; linarith
  · rw [le_div_iff₀ p2]; linarith

theorem line_affine (A w u v : ℝ) : ConcaveOn ℝ (Icc u v) (fun x => A * (x - w)) ∧
    ConvexOn ℝ (Icc u v) (fun x => A * (x - w)) := by
  constructor <;> refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul]
  · linear_combination (-A * w) * hab
  · linear_combination (A * w) * hab

/-- The ends of the bin and all cuts inside it. -/
def InBin (l r c : Cut X) : Prop := c = l ∨ c = r ∨ (l.x < c.x ∧ c.x < r.x)

theorem InBin.mem {l r c : Cut X} (hlr : l.x < r.x) (h : InBin l r c) : c.x ∈ Icc l.x r.x := by
  rcases h with rfl | rfl | h
  exacts [⟨le_rfl, hlr.le⟩, ⟨hlr.le, le_rfl⟩, ⟨h.1.le, h.2.le⟩]

/-- The step from concavity to the theorem. Here g is plus or minus the detrended primitive. -/
theorem concave_energy {l r : Cut X} {g : ℝ → ℝ} {R : Cut X → ℝ} (hg : ConcaveOn ℝ (Icc l.x r.x) g)
    (hl : g l.x = 0) (hr : g r.x = 0) (hR : R l = 0 ∧ R r = 0)
    {cs : List (Cut X)} (hcs : Cuts l cs r)
    (h : ∀ c ∈ cs, energy Cut.x (fun c => g c.x) R l [c] r ≤ 0) :
    energy Cut.x (fun c => g c.x) R l cs r ≤ 0 := by
  have hlr : l.x < r.x := hcs.lt
  have ml : l.x ∈ Icc l.x r.x := ⟨le_rfl, hlr.le⟩
  have mr : r.x ∈ Icc l.x r.x := ⟨hlr.le, le_rfl⟩
  have h0 : ∀ x ∈ Icc l.x r.x, 0 ≤ g x := fun x hx => by
    simpa [hl, hr] using hg.min_le_of_mem_Icc ml mr hx
  have hin : ∀ c ∈ cs, InBin l r c := fun c hc => .inr (.inr (hcs.mem c hc))
  by_cases hz : ∃ z ∈ Ioo l.x r.x, g z = 0
  · -- a concave function that is zero at the ends and at an interior point vanishes
    obtain ⟨z, hz, hgz⟩ := hz
    have hall : ∀ x ∈ Icc l.x r.x, g x = 0 := by
      intro x hx
      refine le_antisymm ?_ (h0 x hx)
      rcases lt_trichotomy x z with hxz | rfl | hxz
      · have := hg.slope_anti_adjacent hx mr hxz hz.2
        rw [hr, hgz, div_le_div_iff₀ (sub_pos.mpr hz.2) (sub_pos.mpr hxz)] at this
        nlinarith [sub_pos.mpr hz.2]
      · exact hgz.le
      · have := hg.slope_anti_adjacent ml hx hz.1 hxz
        rw [hl, hgz, div_le_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hz.1)] at this
        nlinarith [sub_pos.mpr hz.1]
    exact energy_nonpos (S := InBin l r) (fun c hc => hall _ (hc.mem hlr)) (.inr (.inl rfl)) cs l
      (.inl rfl) hin hcs
  · push Not at hz
    have hpos : ∀ c : Cut X, l.x < c.x ∧ c.x < r.x → 0 < g c.x := fun c hc =>
      lt_of_le_of_ne (h0 _ ⟨hc.1.le, hc.2.le⟩) (hz _ hc).symm
    have := energy_le (t := Cut.x) (q := fun c => g c.x) (R := R) (S := InBin l r) (M := 0) (τ := 0)
      (fun c hc => h0 _ (hc.mem hlr))
      (by
        rintro c (rfl | rfl | hc) h'
        exacts [hR.1, hR.2, absurd h' (hpos c hc).ne'])
      (fun a b c ha _ hc hab hbc => hg.slope_anti_adjacent (ha.mem hlr) (hc.mem hlr) hab hbc)
      (by simp) (r := r) (.inr (.inl rfl)) (by simp [psi, hr, hR.2]) cs l 0 (.inl rfl)
      (fun c hc => by
        refine ⟨hin c hc, ?_⟩
        have hc' := hcs.mem c hc
        have h2 := h c hc
        rw [energy_single hc'.1 hc'.2 ⟨hl, hr⟩ hR] at h2
        have hw : 0 < (r.x - l.x) / ((c.x - l.x) * (r.x - c.x)) :=
          div_pos (sub_pos.mpr hlr) (mul_pos (sub_pos.mpr hc'.1) (sub_pos.mpr hc'.2))
        have h3 : g c.x ^ 2 - R c ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h2 hw
        rw [psi, sub_nonpos, le_div_iff₀ (hpos c hc')]
        nlinarith) hcs
      (by simp [psi, hl, hR.1])
    simpa using this

/-- Version with integrability as a hypothesis: f need only be monotone inside the bin, and
only the cuts in the set itself have to be useless alone. So it holds for every menu of cuts. -/
theorem stuck_general {l r : Cut X} {cs : List (Cut X)} (hcs : Cuts l cs r)
    (hf : MonotoneOn f (Ioo l.x r.x) ∨ AntitoneOn f (Ioo l.x r.x))
    (h1 : IntervalIntegrable f volume l.x r.x)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume l.x r.x)
    (h : ∀ c ∈ cs, loss f l [] r ≤ loss f l [c] r) :
    loss f l [] r ≤ loss f l cs r := by
  have hlr : l.x < r.x := hcs.lt
  have hs : ∀ c ∈ cs, energy Cut.x (target f l r) (noise f l r) l [c] r ≤ 0 := fun c hc => by
    have hc' := hcs.mem c hc
    rw [← gain_eq (increasing_cons.mpr ⟨hc'.1, increasing_nil.mpr hc'.2⟩) h1 h2]
    linarith [h c hc]
  rw [← sub_nonpos, gain_eq hcs h1 h2]
  let A := (∫ x in l.x..r.x, f x) / (r.x - l.x)
  have hw := (sub_pos.mpr hlr).ne'
  have ht : target f l r = fun c => (∫ x in l.x..c.x, f x) - A * (c.x - l.x) := by
    ext c; unfold target A; ring
  rcases hf with hf | hf
  · have hc : ConcaveOn ℝ (Icc l.x r.x) (fun x => A * (x - l.x) - ∫ y in l.x..x, f y) := by
      exact (line_affine A l.x _ _).1.sub (primitive_convex hf h1)
    have e : (fun c : Cut X => -target f l r c) =
        fun c => (fun x => A * (x - l.x) - ∫ y in l.x..x, f y) c.x := by
      ext c; rw [ht]; ring
    rw [← energy_neg, e]
    refine concave_energy hc (by simp) ?_ (noise_ends hlr) hcs fun c hc => ?_
    · unfold A; field_simp; ring
    · rw [← e, energy_neg]; exact hs c hc
  · have hc : ConcaveOn ℝ (Icc l.x r.x) (fun x => (∫ y in l.x..x, f y) - A * (x - l.x)) := by
      have h3 := (primitive_convex hf.neg h1.neg).neg
      have h4 : (-fun x => ∫ y in l.x..x, -f y) = fun x => ∫ y in l.x..x, f y := by
        ext x; simp
      have h5 : ConcaveOn ℝ (Icc l.x r.x) (fun x => ∫ y in l.x..x, f y) := h4 ▸ h3
      exact h5.sub (line_affine A l.x _ _).2
    rw [ht] at hs ⊢
    refine concave_energy hc (by simp) ?_ (noise_ends hlr) hcs hs
    unfold A; field_simp; ring

/-- **Theorem 3, part 1.** Let f be monotone on the bin from l to r. If no single cut of
the bin lowers the loss, then no finite set of cuts does. -/
theorem stuck_of_monotone {l r : Cut X}
    (hf : MonotoneOn f (Icc l.x r.x) ∨ AntitoneOn f (Icc l.x r.x))
    (h : ∀ c : Cut X, l.x < c.x → c.x < r.x → loss f l [] r ≤ loss f l [c] r)
    {cs : List (Cut X)} (hcs : Cuts l cs r) : loss f l [] r ≤ loss f l cs r := by
  have hlr : l.x < r.x := hcs.lt
  have hL : MemLp f 2 (volume.restrict (Icc l.x r.x)) := by
    rcases hf with hf | hf
    · exact hf.memLp_isCompact isCompact_Icc
    · exact hf.memLp_isCompact isCompact_Icc
  have ii {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Icc l.x r.x))) :
      IntervalIntegrable g volume l.x r.x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr.le).mpr hg
  exact stuck_general hcs (hf.imp (·.mono Ioo_subset_Icc_self) (·.mono Ioo_subset_Icc_self))
    (ii (hL.integrable (by norm_num))) (ii hL.integrable_sq)
    fun c hc => h c (hcs.mem c hc).1 (hcs.mem c hc).2

end GreedyStuck
