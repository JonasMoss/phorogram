module

public import TameBins.ProfileStablePoints
import Mathlib.Tactic

/-!
# The points in consecutive stretches are independent

The points in `(0, L]` of a sequence of gaps `w`, continued after `L` by the gaps `u`, and the gaps
of `w` as seen from `L` on, are two independent sequences of exponential gaps, if `w` and `u` are.
So a sequence `w` and `m` auxiliary sequences give `m` independent sequences, and the points in
`(0, L]` of number `i` are the points of `w` in the stretch number `i`. The map preserves the law,
so an inequality between outer measures follows for each property of the points.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
namespace Stretch
open Greedy Gaps

variable {L s T : ℝ} {n : ℕ} {w u : ℕ → ℝ}

/-- The gaps as seen from `T` on, with a start at `s`, if there are `n` points up to `T`. -/
def restart (s T : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℕ → ℝ := push (s + time w (n + 1) - T) (drop (n + 1) w)

theorem measurable_restart (s T : ℝ) (n : ℕ) : Measurable (restart s T n) :=
  (((measurable_time _).const_add _).sub_const _).push (measurable_drop _)

theorem restart_join (n : ℕ) : ∀ (s : ℝ) (x : Fin n → ℝ) (w : ℕ → ℝ),
    restart s T n (Greedy.join n s T x w) = w := by
  induction n with
  | zero =>
    intro s x w
    simp only [restart, Greedy.join, time_push, time_zero, drop_push, drop_zero]
    convert push_drop w using 2
    ring
  | succ n ih =>
    intro s x w
    refine Eq.trans ?_ (ih (x 0) (fun i => x i.succ) w)
    simp only [restart, Greedy.join, time_push, drop_push]
    congr 1; ring

theorem head_join (hw : ∀ n, 0 < w n) (hL : 0 ≤ L) {x : Fin n → ℝ} (hx : x ∈ Ord 0 L n) :
    head n (Greedy.join n 0 L x w) = x := funext fun i => by
  have := (join_facts hw n 0 hL x hx).2.1 i
  rwa [zero_add] at this

theorem head_mem (hw : ∀ n, 0 < w n) (hc : Greedy.Chain 0 L n w) : head n w ∈ Ord 0 L n := by
  have hm := time_strictMono hw
  refine ⟨fun i j hij => hm (by have : (i : ℕ) < j := hij; omega), fun i => ⟨?_, ?_⟩⟩
  · rw [← time_zero w]; exact hm (Nat.succ_pos _)
  · have := hc.1 i i.2
    rwa [zero_add] at this

theorem join_restart (hc : Greedy.Chain 0 L n w) (hw : ∀ n, 0 < w n) :
    points w ∩ Ioi L = (L + ·) '' points (restart 0 L n w) := by
  have hm := time_strictMono hw
  have ht : ∀ i, L + time (restart 0 L n w) (i + 1) = time w (n + i + 1) := fun i => by
    have h1 : time w (n + 1 + i) = time w (n + 1) + time (drop (n + 1) w) i := by
      simp only [time, drop, Finset.sum_range_add]
    rw [restart, time_push, Nat.add_right_comm, h1]; ring
  obtain ⟨h1, h2⟩ := hc
  simp only [zero_add] at h1 h2
  ext y
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have hni : n ≤ i := by
      by_contra H
      exact absurd (h1 i (by omega)) (not_le.2 hi)
    refine ⟨_, ⟨i - n, rfl⟩, ?_⟩
    simp only [ht]
    congr 1; omega
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    simp only [ht]
    exact ⟨⟨_, rfl⟩, h2.trans_le (hm.monotone (by omega))⟩

theorem chain_unique {m : ℕ} (h : Greedy.Chain s T n w) (h' : Greedy.Chain s T m w) : n = m := by
  rcases Nat.lt_trichotomy n m with H | H | H
  · exact absurd (h'.1 n H) (not_le.2 h.2)
  · exact H
  · exact absurd (h.1 m H) (not_le.2 h'.2)

/-- Split an integral by the number of points in `(0, L]`. -/
theorem lintegral_split (L : ℝ) (f : (ℕ → ℝ) → ℝ≥0∞) :
    ∫⁻ w, f w ∂gapLaw = ∑' n, ∫⁻ w, {w | Greedy.Chain 0 L n w}.indicator f w ∂gapLaw := by
  have h1 : (⋃ n, {w | Greedy.Chain 0 L n w}) =ᵐ[gapLaw] univ := by
    refine eventuallyEqSet_univ.2 ?_
    filter_upwards [ae_good] with w hw
    exact mem_iUnion.2 (exists_chain hw L)
  rw [← setLIntegral_univ, ← setLIntegral_congr h1, lintegral_iUnion
    (fun n => measurableSet_chain 0 L n) fun i j hij => disjoint_left.2 fun w h h' =>
      hij (chain_unique h h')]
  exact tsum_congr fun n => (lintegral_indicator (measurableSet_chain 0 L n) f).symm

/-- The first stretch, continued by fresh gaps, and the rest. -/
theorem exists_cut (hL : 0 ≤ L) : ∃ F : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) × (ℕ → ℝ),
    MeasurePreserving F (gapLaw.prod gapLaw) (gapLaw.prod gapLaw) ∧
    ∀ᵐ z ∂gapLaw.prod gapLaw, points (F z).1 ∩ Ioc 0 L = points z.1 ∩ Ioc 0 L ∧
      points z.1 ∩ Ioi L = (L + ·) '' points (F z).2 := by
  let C (n : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) := Prod.fst ⁻¹' {w | Greedy.Chain 0 L n w}
  let G (n : ℕ) (z : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
    (Greedy.join n 0 L (head n z.1) z.2, restart 0 L n z.1)
  have hC : ∀ n, MeasurableSet (C n) := fun n => measurable_fst (measurableSet_chain 0 L n)
  have hG : ∀ n, Measurable (G n) := fun n => by
    refine Measurable.prodMk ?_ ((measurable_restart 0 L n).comp measurable_fst)
    exact (measurable_join L n).comp (measurable_const.prodMk
      (((measurable_head n).comp measurable_fst).prodMk measurable_snd))
  obtain ⟨F, hF, hFG⟩ := exists_measurable_piecewise C hC G hG fun i j hij z hz =>
    absurd (chain_unique hz.1 hz.2) hij
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · ext A hA
    set h : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞ := A.indicator 1
    have hh : Measurable h := (measurable_const (a := (1 : ℝ≥0∞))).indicator hA
    rw [← lintegral_indicator_one hA, lintegral_map hh hF,
      lintegral_prod (fun z => h (F z)) (hh.comp hF).aemeasurable,
      ← lintegral_indicator_one hA, lintegral_prod _ hh.aemeasurable, lintegral_split L,
      lintegral_split L]
    refine tsum_congr fun n => ?_
    have m1 : Measurable fun w => ∫⁻ u, h (G n (w, u)) ∂gapLaw :=
      (hh.comp (hG n)).lintegral_prod_right'
    have m2 : Measurable fun w => ∫⁻ u, h (w, u) ∂gapLaw := hh.lintegral_prod_right'
    have e1 : ∀ w, {w | Greedy.Chain 0 L n w}.indicator (fun w => ∫⁻ u, h (F (w, u)) ∂gapLaw) w =
        {w | Greedy.Chain 0 L n w}.indicator (fun w => ∫⁻ u, h (G n (w, u)) ∂gapLaw) w := by
      intro w
      by_cases hw : Greedy.Chain 0 L n w
      · rw [indicator_of_mem (show w ∈ {w | Greedy.Chain 0 L n w} from hw),
          indicator_of_mem (show w ∈ {w | Greedy.Chain 0 L n w} from hw)]
        exact lintegral_congr fun u => by rw [hFG n (show (w, u) ∈ C n from hw)]
      · rw [indicator_of_notMem (show w ∉ {w | Greedy.Chain 0 L n w} from hw),
          indicator_of_notMem (show w ∉ {w | Greedy.Chain 0 L n w} from hw)]
    refine (lintegral_congr e1).trans ?_
    rw [lintegral_chain L n 0 hL _ m1, lintegral_chain L n 0 hL _ m2]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ord 0 L n
    · rw [indicator_of_mem hx, indicator_of_mem hx, fresh, fresh]
      have m3 : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => h (Greedy.join n 0 L x p.2, p.1) :=
        hh.comp (Measurable.prodMk ((measurable_join L n).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_snd))) measurable_fst)
      refine Eq.trans (lintegral_congr_ae ?_) (lintegral_lintegral_swap
        (f := fun w u => h (Greedy.join n 0 L x u, w)) m3.aemeasurable)
      filter_upwards [ae_pos_gapLaw] with w hw
      refine lintegral_congr fun u => ?_
      simp only [G]
      rw [head_join hw hL hx, restart_join]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_good,
      Measure.quasiMeasurePreserving_snd.ae ae_pos_gapLaw] with z h1 h2
    obtain ⟨n, hn⟩ := exists_chain h1 L
    rw [hFG n (show z ∈ C n from hn)]
    refine ⟨?_, join_restart hn h1.1⟩
    have h3 := head_mem h1.1 hn
    rw [points_join h2 hL h3]
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, rfl⟩, h3.2 i⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      have h5 := hn.2
      rw [zero_add] at h5
      have := (time_strictMono h1.1).lt_iff_lt.1 (hi.2.trans_lt h5)
      exact ⟨⟨i, by omega⟩, rfl⟩

/-- The points of the later stretches, seen from `L` on. -/
theorem shift_stretch {X Y : Set ℝ} (hL : 0 ≤ L) (h : X ∩ Ioi L = (L + ·) '' Y) (i : ℕ) :
    (· - ((i + 1 : ℕ) : ℝ) * L) '' (X ∩ Ioc (((i + 1 : ℕ) : ℝ) * L) ((((i + 1 : ℕ) : ℝ) + 1) * L)) =
      (· - (i : ℝ) * L) '' (Y ∩ Ioc (i * L) ((i + 1) * L)) := by
  have hi : 0 ≤ (i : ℝ) * L := by positivity
  push_cast
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.subset ⟨hx, show L < x by linarith⟩
    exact ⟨y, ⟨hy, by dsimp only at h1; linarith, by dsimp only at h2; linarith⟩, by ring⟩
  · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩
    exact ⟨L + y, ⟨(h.superset ⟨y, hy, rfl⟩).1, by linarith, by linarith⟩, by ring⟩

theorem cons_zero {m : ℕ} (a : ℕ → ℝ) (b : Fin m → ℕ → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ → ℝ) 0).symm (a, b) 0 = a := by
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem cons_succ {m : ℕ} (a : ℕ → ℝ) (b : Fin m → ℕ → ℝ) (i : Fin m) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ → ℝ) 0).symm (a, b) i.succ = b i := by
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- All stretches at once. -/
theorem exists_stretches (hL : 0 ≤ L) (m : ℕ) :
    ∃ K : (Fin m → ℕ → ℝ) × (ℕ → ℝ) → Fin m → ℕ → ℝ,
    MeasurePreserving K ((Measure.pi fun _ => gapLaw).prod gapLaw) (Measure.pi fun _ => gapLaw) ∧
    ∀ᵐ z ∂(Measure.pi fun _ : Fin m => gapLaw).prod gapLaw, ∀ i : Fin m,
      points (K z i) ∩ Ioc 0 L =
        (· - (i : ℝ) * L) '' (points z.2 ∩ Ioc (i * L) ((i + 1) * L)) := by
  induction m with
  | zero => exact ⟨Prod.fst, measurePreserving_fst, Eventually.of_forall fun z i => i.elim0⟩
  | succ m ih =>
    obtain ⟨K, hK, hK'⟩ := ih
    obtain ⟨F, hF, hF'⟩ := exists_cut hL
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gapLaw) 0
    have g1 := (Measure.measurePreserving_swap (μ := gapLaw.prod
      (Measure.pi fun _ : Fin m => gapLaw)) (ν := gapLaw)).comp (e.prod (.id gapLaw))
    have g2 := ((measurePreserving_prodAssoc gapLaw gapLaw
      (Measure.pi fun _ : Fin m => gapLaw)).symm _).comp g1
    have g3 := (measurePreserving_prodAssoc gapLaw gapLaw (Measure.pi fun _ : Fin m => gapLaw)).comp
      ((hF.prod (.id (Measure.pi fun _ : Fin m => gapLaw))).comp g2)
    have g4 := ((MeasurePreserving.id gapLaw).prod
      (hK.comp Measure.measurePreserving_swap)).comp g3
    refine ⟨_, (e.symm _).comp g4, ?_⟩
    have a1 := (Measure.quasiMeasurePreserving_fst.comp g2.quasiMeasurePreserving).ae hF'
    have a2 := ((Measure.measurePreserving_swap.quasiMeasurePreserving.comp
      Measure.quasiMeasurePreserving_snd).comp g3.quasiMeasurePreserving).ae hK'
    filter_upwards [a1, a2] with z h1 h2 i
    induction i using Fin.cases with
    | zero =>
      refine (congrArg (fun v => points v ∩ Ioc 0 L) (cons_zero _ _)).trans (h1.1.trans ?_)
      simp; rfl
    | succ i =>
      exact (congrArg (fun v => points v ∩ Ioc 0 L) (cons_succ _ _ i)).trans
        ((h2 i).trans (shift_stretch hL h1.2 i).symm)

end Stretch

/-- **Stretches.** -/
theorem stretch_goal : StretchGoal := by
  intro L hL m p
  obtain ⟨K, hK, hK'⟩ := Stretch.exists_stretches hL.le m
  set S := {w | p fun i : Fin m =>
    (· - (i : ℝ) * L) '' (Greedy.points w ∩ Ioc (i * L) ((i + 1) * L))}
  calc Greedy.gapLaw S
      = (Measure.pi fun _ : Fin m => Greedy.gapLaw).prod Greedy.gapLaw (univ ×ˢ S) := by
        rw [Measure.prod_prod, measure_univ, one_mul]
    _ ≤ (Measure.pi fun _ : Fin m => Greedy.gapLaw).prod Greedy.gapLaw
          (K ⁻¹' {v | p fun i => Greedy.points (v i) ∩ Ioc 0 L}) := by
        refine measure_mono_ae ?_
        filter_upwards [hK'] with z hz hS
        change p fun i => Greedy.points (K z i) ∩ Ioc 0 L
        rw [funext hz]; exact hS.2
    _ ≤ _ := Measure.le_map_apply hK.aemeasurable _
    _ = _ := by rw [hK.map_eq]

end TameBins.Profile
