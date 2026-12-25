module

public import TameBins.NormalGrid
import CountClt.PiecesCutter
import CountClt.DefectVar
import CountClt.Envelope
import CountClt.PiecesNormal
import Mathlib.Tactic

/-!
# The normal limit in a window of the unit interval

The window is [0,b) with b < 1. The count of the window is close to a sum of centred counts of
blocks, uniformly in the length of the blocks (`exists_blocks`). With `outside_limit` and the
normal limit for the blocks this gives the normal limit for the window, also after multiplication
with a function of the number of data outside of the window (`unit_limit`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Normal
open OracleCount OracleCount.CLT OracleCount.AlmostSure GeneralPilot

variable {f : ℝ → ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {v b L : ℝ} {n K : ℕ} {p : ℕ → ℝ}
  {r : ℕ → ℕ} {r₀ : ℕ}

/-- The fourth moments of the counts. -/
theorem exists_fourth (hr : Regular f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
    ∀ x z, 0 ≤ x → z ≤ 1 → 1*(n:ℝ)^(-(1/3):ℝ) ≤ z-x →
      ∫ w, win f n x z w ^ 4 ∂poissonSample (densLaw f) n ≤ M*((n:ℝ)^(2/3:ℝ)*(z-x))^4 := by
  obtain ⟨M, hM⟩ := envelope hr.cont hr.h1 hr.pos hr.lip one_pos
  refine ⟨|M 4|, abs_nonneg _, ?_⟩
  filter_upwards [hM, eventually_gt_atTop 0] with n hM hn win hw x z h0 h1 hxz
  obtain ⟨V, hV, hle⟩ := hM x z h0 h1 hxz
  have hxz' : x < z := by
    have : 0 < 1*(n:ℝ)^(-(1/3):ℝ) := by positivity
    linarith
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) (hV.int 4) ?_).trans
    ((hV.le 4).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  filter_upwards [hle] with w hle
  exact pow_le_pow_left₀ (hw.range hr.cont hn hxz' w).1 (hle x z le_rfl le_rfl hxz win hw) 4

/-- The blocks satisfy the hypotheses of the normal limit. -/
theorem grid_share (hr : Regular f) (hw : IsWin win) (hL : 1 ≤ L) :
    ∃ M c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ K p r, IsGrid n L 2 (row b) K p r → ∀ ϑ,
      |covP (densLaw f) n (blocks win f n p (r 1) K)| ≤ ϑ →
        Share (densLaw f) M c (b/(2*L)) (∫ x in (0:ℝ)..b, f x) ϑ n (HalfGrid.region p K)
          (blocks win f n p (r 1) K) (inner (r 1) K) := by
  have := hr.h1.prob
  obtain ⟨lo, hi, Λ, hbd⟩ := exists_bounds hr.cont hr.pos hr.lip
  have hlo := hbd.lo_pos
  have hhi : 0 < hi := hlo.trans_le ((hbd.low 0 (by simp)).trans (hbd.high 0 (by simp)))
  have hL0 : 0 < L := by linarith
  obtain ⟨M, hM0, hM⟩ := exists_fourth hr
  refine ⟨16*(M*(2*L)^4), gridConst lo hi L,
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_⟩
  filter_upwards [hM, eventually_gt_atTop 0] with n hM hn K p r g ϑ hϑ
  have G := inGrid g hL0
  have W := g.windows (Z := ∅) (ϑ := 0) (by simp [row]) (by simp [row]) hbd hhi hr.cont hr.h1 hn hL
    hM0 hw (hM win hw)
  have e (a : Fin K) (ha : a.1 < r 1) : blocks win f n p (r 1) K a =
      offCen win f n ∅ 0 p K a := by
    have h1 : offPart win f n ∅ 0 p a = win f n (p a) (p (a+1)) := by
      funext w
      exact ite_eq_left fun x _ z hz => absurd hz (Finset.notMem_empty z)
    funext w
    simp only [blocks, ite_eq_left ha, offCen, h1, HalfGrid.centred]
  have e' (a : Fin K) (ha : ¬a.1 < r 1) : blocks win f n p (r 1) K a = fun _ => 0 := by
    funext w; simp only [blocks, ite_eq_right ha]
  refine ⟨⟨W.low, W.high, W.meas, W.disj, W.cover, W.mass, fun a => ?_, fun a => ?_, fun a => ?_⟩,
    fun a ha => e' a fun h => ha (by simp [inner, h]), ?_, G.mass hr.h1 hr.cont, hϑ⟩
  · by_cases ha : a.1 < r 1
    · rw [e a ha]; exact W.own a
    · rw [e' a ha]; exact @measurable_const _ _ _ (countField _) _
  · by_cases ha : a.1 < r 1
    · rw [e a ha]; exact W.mean a
    · rw [e' a ha]; simp
  · by_cases ha : a.1 < r 1
    · rw [e a ha]; exact W.four a
    · rw [e' a ha]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
  · have h1 : ((inner (r 1) K).card : ℝ) = r 1 := by
      have := sum_inner G.le fun _ => (1:ℝ)
      simpa using this
    rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [G.many]

/-- The count of the window is close to the sum over the blocks, in the Poisson model. -/
theorem grid_rest (hr : Regular f) (hK : HasCutter f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₂ : ℝ, 1 ≤ L₂ ∧ ∀ L, L₂ ≤ L → ∀ᶠ n : ℕ in atTop, ∀ K p R, InGrid n L b K p R →
      ∀ win, IsWin win → Var[fun w => win f n 0 b w -
        ∑ j ∈ Finset.range R, win f n (p j) (p (j+1)) w; poissonSample (densLaw f) n] ≤ δ*n := by
  obtain ⟨b₀, C, hb0, hv⟩ := defect_variance hr hK
  have hq : 0 ≤ |C|/δ := by positivity
  refine ⟨1 + b₀ + |C|/δ, by linarith, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hCL : |C| ≤ δ*L := by rw [← div_le_iff₀' hδ]; linarith
  filter_upwards [hv, eventually_gt_atTop 0] with n hv hn K p R g win hw
  have h1 := hv.1 R p (by rw [g.zero]) (g.cuts.mem g.le).2 (fun a ha =>
    (unit_length hn).mpr ((by linarith : b₀ ≤ L).trans (g.block a (ha.trans_le g.le)).2.2.1)) win hw
  rw [g.zero, g.eq] at h1
  refine h1.trans ?_
  obtain ⟨-, e3, -⟩ := units hn
  have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  rw [e2]
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  nth_rw 2 [e3]
  set T := (n:ℝ)^(1/3:ℝ)
  calc C*R*T^2 ≤ |C| * R*T^2 := by gcongr; exact le_abs_self C
    _ ≤ δ*L*R*T^2 := by gcongr
    _ = δ*(L*R)*T^2 := by ring
    _ ≤ δ*T*T^2 := by gcongr; exact g.few
    _ = _ := by ring

theorem InGrid.memLp (g : InGrid n L b K p r₀) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hn : 0 < n) (hw : IsWin win) (hb : 0 < b) :
    Measurable[countField (Ico 0 b)] (fun w => win f n 0 b w -
        ∑ j ∈ Finset.range r₀, win f n (p j) (p (j+1)) w) ∧
      MemLp (win f n 0 b) 4 (poissonSample (densLaw f) n) ∧
      MemLp (fun w => ∑ j ∈ Finset.range r₀, win f n (p j) (p (j+1)) w) 4
        (poissonSample (densLaw f) n) := by
  have lt (j) (hj : j < r₀) := g.cuts.lt j (hj.trans_le g.le)
  refine ⟨?_, hw.four hf hn hb, memLp_finsetSum _ fun j hj =>
    hw.four hf hn (lt j (Finset.mem_range.mp hj))⟩
  refine (hw.measurable hf hn hb).sub (Finset.measurable_sum _ fun j hj => ?_)
  have hj := Finset.mem_range.mp hj
  refine (hw.measurable hf hn (lt j hj)).mono (countField_mono fun x hx => ⟨?_, ?_⟩) le_rfl
  · exact (g.cuts.mem (hj.le.trans g.le)).1.trans hx.1
  · rw [← g.eq]; exact hx.2.trans_le (g.cuts.mono hj g.le)

/-- What the blocks give for a fixed size of the sample. S is the union of the regions of the
blocks. It is the window together with a set of probability zero. -/
structure Close (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (b v M c c' ϑ ε : ℝ) (n : ℕ)
    {K : ℕ} (A : Fin K → Set ℝ) (Y : Fin K → Batch → ℝ) (s : Finset (Fin K)) : Prop where
  share : Share (densLaw f) M c c' (∫ x in (0:ℝ)..b, f x) ϑ n A Y s
  var : |varP (densLaw f) n Y - v*∫ x in (0:ℝ)..b, f x| ≤ ϑ
  sub : Ico 0 b ⊆ ⋃ a ∈ s, A a
  null : densLaw f ((⋃ a ∈ s, A a) \ Ico 0 b) = 0
  mem : MemLp (fun X => total Y (draw n X)) 2 (iidLaw (densLaw f) n)
  near : Var[fun X => win f n 0 b (draw n X) - total Y (draw n X); iidLaw (densLaw f) n] ≤ ε^2*n

theorem InGrid.union (g : InGrid n L b K p r₀) (hb : b ∈ Ioo (0:ℝ) 1) :
    (⋃ a ∈ inner r₀ K, HalfGrid.region p K a) = Ico 0 b ∪ (Ico 0 1)ᶜ := by
  ext x
  simp only [mem_iUnion, inner, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
    HalfGrid.region]
  have hR : 0 < r₀ := Nat.pos_of_ne_zero fun h => by
    have := g.eq; rw [h, g.zero] at this; exact hb.1.ne this
  constructor
  · rintro ⟨a, ha, hx | hx⟩
    · refine Or.inl ⟨(g.cuts.mem (ha.le.trans g.le)).1.trans hx.1, ?_⟩
      rw [← g.eq]; exact hx.2.trans_le (g.cuts.mono ha g.le)
    · split_ifs at hx
      · exact Or.inr hx
      · exact absurd hx (notMem_empty x)
  · rintro (hx | hx)
    · obtain ⟨j, hj, h1⟩ := HalfGrid.cell (p := p) (x := x) (by rw [g.zero]; exact hx.1) r₀
        (by rw [g.eq]; exact hx.2)
      exact ⟨⟨j, hj.trans_le g.le⟩, hj, Or.inl h1⟩
    · exact ⟨⟨0, hR.trans_le g.le⟩, hR, Or.inr (by simpa using hx)⟩

/-- **Blocks for the window**, with any precision. -/
theorem exists_blocks (hr : Regular f) (hK : HasCutter f) (hw : IsWin win)
    (h : LongClose f win v 0 1) (hb : b ∈ Ioo (0:ℝ) 1) {ϑ ε : ℝ} (hϑ : 0 < ϑ) (hε : 0 < ε) :
    ∃ (M c c' : ℝ) (K : ℕ → ℕ) (A : ∀ n, Fin (K n) → Set ℝ) (Y : ∀ n, Fin (K n) → Batch → ℝ)
      (s : ∀ n, Finset (Fin (K n))), 0 < c ∧ 0 < c' ∧
      ∀ᶠ n in atTop, Close win f b v M c c' ϑ ε n (A n) (Y n) (s n) := by
  have := hr.h1.prob
  have hf := hr.cont
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hq : 0 < 1 - (densLaw f).real (Ico 0 b) := by
    rw [densLaw_mass hr.h1 le_rfl hb.1.le hb.2.le, ← hr.h1.mass,
      ← intervalIntegral.integral_add_adjacent_intervals (hI 0 b) (hI b 1), add_sub_cancel_left]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hI b 1)
      (fun x hx => hr.pos x ⟨hb.1.le.trans hx.1.le, hx.2.le⟩) hb.2
  obtain ⟨C, hC, htr⟩ := transfer_window hq
  obtain ⟨L₁, hL1, h1⟩ := grid_sums (b := b) hr hw h hϑ
  obtain ⟨L₂, hL2, h2⟩ := grid_rest (b := b) hr hK (δ := ε^2/(C+1)) (by positivity)
  set L := max L₁ L₂
  have hL : 1 ≤ L := hL1.trans (le_max_left _ _)
  have hL0 : 0 < L := by linarith
  obtain ⟨M, c, hc, h3⟩ := grid_share (b := b) hr hw hL
  have hgrid : ∀ n : ℕ, ∃ e : ℕ × (ℕ → ℝ) × (ℕ → ℕ), (∃ K p r, IsGrid n L 2 (row b) K p r) →
      IsGrid n L 2 (row b) e.1 e.2.1 e.2.2 := fun n => by
    by_cases h3 : ∃ K p r, IsGrid n L 2 (row b) K p r
    · obtain ⟨K, p, r, g⟩ := h3; exact ⟨(K, p, r), fun _ => g⟩
    · exact ⟨(0, fun _ => 0, fun _ => 0), fun h' => absurd h' h3⟩
  choose e he using hgrid
  refine ⟨M, c, b/(2*L), fun n => (e n).1, fun n => HalfGrid.region (e n).2.1 (e n).1,
    fun n => blocks win f n (e n).2.1 ((e n).2.2 1) (e n).1, fun n => inner ((e n).2.2 1) (e n).1,
    hc, div_pos hb.1 (by positivity), ?_⟩
  filter_upwards [exists_inGrid hb hL0, h1 L (le_max_left _ _), h2 L (le_max_right _ _), h3, htr,
    eventually_gt_atTop 0] with n hg h1 h2 h3 htr hn
  have g := he n hg
  set K := (e n).1
  set p := (e n).2.1
  set r := (e n).2.2
  have G := inGrid g hL0
  obtain ⟨k1, k2⟩ := h1 K p (r 1) G
  obtain ⟨m1, m2, m3⟩ := G.memLp hf hn hw hb.1
  have hS := h3 K p r g ϑ k2
  have hu := G.union hb
  have etot : total (blocks win f n p (r 1) K) = fun w =>
      ∑ j ∈ Finset.range (r 1), win f n (p j) (p (j+1)) w -
        ∑ j ∈ Finset.range (r 1), ∫ v, win f n (p j) (p (j+1)) v ∂poissonSample (densLaw f) n :=
    funext fun w => total_blocks G.le w
  have m4 : MemLp (total (blocks win f n p (r 1) K)) 4 (poissonSample (densLaw f) n) := by
    rw [etot]; exact m3.sub (memLp_const _)
  refine ⟨hS, k1, by rw [hu]; exact subset_union_left, ?_, four_two (memLp_iid m4 hS.win.total_meas),
    ?_⟩
  · refine measure_mono_null (t := (Ico (0:ℝ) 1)ᶜ) ?_ ?_
    · rw [hu]; rintro x ⟨hx | hx, hx'⟩
      · exact absurd hx hx'
      · exact hx
    · have h1 : (densLaw f).real (Ico 0 1) = 1 := by
        rw [densLaw_mass hr.h1 le_rfl zero_le_one le_rfl]; exact hr.h1.mass
      have h2 := probReal_compl_eq_one_sub (μ := densLaw f) (measurableSet_Ico (a := (0:ℝ)) (b := 1))
      rw [h1, sub_self, measureReal_eq_zero_iff] at h2
      exact h2
  · set D := fun w => win f n 0 b w - ∑ j ∈ Finset.range (r 1), win f n (p j) (p (j+1)) w with hD
    have mD : MemLp D 2 (poissonSample (densLaw f) n) := four_two (m2.sub m3)
    have mDm : Measurable D := m1.mono (countField_le _) le_rfl
    set m := ∫ w, D w ∂poissonSample (densLaw f) n
    have h5 := htr (densLaw f) (Ico 0 b) measurableSet_Ico le_rfl (fun w => (D w - m)^2)
      ((m1.sub_const m).pow_const 2) (fun w => sq_nonneg _) (mD.sub (memLp_const m)).integrable_sq
    rw [← variance_eq_integral mDm.aemeasurable] at h5
    have h6 := h2 K p (r 1) G win hw
    have h7 : Var[fun X => win f n 0 b (draw n X) - total (blocks win f n p (r 1) K) (draw n X);
        iidLaw (densLaw f) n] = Var[fun X => D (draw n X) - m; iidLaw (densLaw f) n] := by
      have hmm := (mDm.comp (measurable_draw n)).aestronglyMeasurable (μ := iidLaw (densLaw f) n)
      have e1 := variance_sub_const hmm m
      have e2 := variance_add_const hmm (∑ j ∈ Finset.range (r 1),
        ∫ v, win f n (p j) (p (j+1)) v ∂poissonSample (densLaw f) n)
      simp only [Function.comp_apply] at e1 e2
      rw [e1, ← e2, etot]
      congr 1
      funext X; simp only [hD]; ring
    rw [h7]
    refine (variance_le_expectation_sq
      ((mDm.comp (measurable_draw n)).sub_const m).aestronglyMeasurable).trans (h5.trans ?_)
    calc _ ≤ C*(ε^2/(C+1)*n) := by gcongr
      _ = C/(C+1)*(ε^2*n) := by ring
      _ ≤ 1*(ε^2*n) := by
        gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
      _ = _ := one_mul _

/-- Data in a set of probability zero do not occur. -/
theorem count_null {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} (h : μ S = 0) (n : ℕ) :
    ∀ᵐ X ∂iidLaw μ n, countIn S (draw n X) = 0 := by
  have h1 : ∀ᵐ X ∂iidLaw μ n, ∀ i, X i ∉ S := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae
      (measure_eq_zero_iff_ae_notMem.mp h)
  filter_upwards [h1] with X hX
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (hX i)

/-- One n: the error of the normal limit is bounded with the blocks. -/
theorem Close.char {M c c' ϑ ε η t : ℝ} {A : Fin K → Set ℝ} {Y : Fin K → Batch → ℝ}
    {s : Finset (Fin K)} [IsProbabilityMeasure (densLaw f)]
    (h : Close win f b v M c c' ϑ ε n A Y s) (hn : 0 < n)
    (hX : MemLp (fun X => win f n 0 b (draw n X)) 2 (iidLaw (densLaw f) n)) (hε : 0 ≤ ε)
    (hv : 0 ≤ v * ∫ x in (0:ℝ)..b, f x)
    (h1 : |(∫ X, total Y (draw n X) ∂iidLaw (densLaw f) n)/√n| ≤ η)
    (h2 : ∀ Φ : Batch → ℂ, Measurable[countField (⋃ a ∈ s, A a)ᶜ] Φ → (∀ w, ‖Φ w‖ ≤ 1) →
      ‖∫ X, (Complex.exp (Complex.I * (t*(total Y (draw n X)/√n) : ℝ)) -
        Complex.exp (-(varP (densLaw f) n Y*t^2/2) : ℝ)) * Φ (draw n X) ∂iidLaw (densLaw f) n‖ ≤ η)
    {B : ℕ → ℂ} (hB : ∀ k, ‖B k‖ ≤ 1) :
    ‖∫ X, (Complex.exp (Complex.I * (t*((win f n 0 b (draw n X) -
        ∫ Z, win f n 0 b (draw n Z) ∂iidLaw (densLaw f) n)/√n) : ℝ)) -
      Complex.exp (-(v*(∫ x in (0:ℝ)..b, f x)*t^2/2) : ℝ)) * B (countIn (Ico 0 b)ᶜ (draw n X))
        ∂iidLaw (densLaw f) n‖ ≤ |t| * (ε + η) + ϑ*t^2/2 + η := by
  set P := iidLaw (densLaw f) n
  set q := ∫ x in (0:ℝ)..b, f x
  have hn' : (0:ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  set S := ⋃ a ∈ s, A a
  have hSm : MeasurableSet S := Finset.measurableSet_biUnion _ fun a _ => h.share.win.meas a
  let Φ (w : Batch) : ℂ := B (countIn Sᶜ w)
  have hΦ : Measurable[countField Sᶜ] Φ :=
    (measurable_of_countable B).comp (countIn_field hSm.compl subset_rfl)
  have hΦm : Measurable fun X => Φ (draw n X) :=
    (hΦ.mono (countField_le _) le_rfl).comp (measurable_draw n)
  have hae : ∀ᵐ X ∂P, B (countIn (Ico 0 b)ᶜ (draw n X)) = Φ (draw n X) := by
    filter_upwards [count_null h.null n] with X hX
    have e : (Ico 0 b)ᶜ = Sᶜ ∪ S \ Ico 0 b := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · have h1 : x ∉ Ico 0 b := fun h' => hx (h.sub h')
        exact iff_of_true h1 (Or.inl hx)
    have hd : Disjoint Sᶜ (S \ Ico 0 b) := disjoint_compl_left.mono_right sdiff_subset
    simp only [Φ]
    rw [e, countIn_union hd, hX, add_zero]
  let T (X : Fin n → ℝ) : ℝ := win f n 0 b (draw n X)
  let U (X : Fin n → ℝ) : ℝ := total Y (draw n X)
  have hT : MemLp T 2 P := hX
  have hU : MemLp U 2 P := h.mem
  set m := ∫ Z, T Z ∂P
  set m' := ∫ Z, U Z ∂P
  let E₁ (X : Fin n → ℝ) : ℂ := Complex.exp (Complex.I * (t*((T X - m)/√n) : ℝ))
  let E₂ (X : Fin n → ℝ) : ℂ := Complex.exp (Complex.I * (t*(U X/√n) : ℝ))
  let a : ℂ := Complex.exp (-(v*q*t^2/2) : ℝ)
  let a' : ℂ := Complex.exp (-(varP (densLaw f) n Y*t^2/2) : ℝ)
  have aT : AEMeasurable T P := hT.aestronglyMeasurable.aemeasurable
  have aU : AEMeasurable U P := hU.aestronglyMeasurable.aemeasurable
  have i1 : Integrable E₁ P := int_phase (Z := fun X => t*((T X - m)/√n))
    (((aT.sub_const m).div_const _).const_mul t).aestronglyMeasurable
  have i2 : Integrable E₂ P := int_phase (Z := fun X => t*(U X/√n))
    ((aU.div_const _).const_mul t).aestronglyMeasurable
  have hbd : ∀ᵐ X ∂P, ‖Φ (draw n X)‖ ≤ 1 := ae_of_all _ fun X => hB _
  have j1 : Integrable (fun X => (E₁ X - E₂ X) * Φ (draw n X)) P :=
    (i1.sub i2).mul_bdd hΦm.aestronglyMeasurable hbd
  have j2 : Integrable (fun X => (E₂ X - a') * Φ (draw n X)) P :=
    (i2.sub (integrable_const _)).mul_bdd hΦm.aestronglyMeasurable hbd
  have j3 : Integrable (fun X => (a' - a) * Φ (draw n X)) P :=
    (integrable_const (a'-a)).mul_bdd hΦm.aestronglyMeasurable hbd
  have e : ∫ X, (E₁ X - a) * B (countIn (Ico 0 b)ᶜ (draw n X)) ∂P =
      ∫ X, (E₁ X - E₂ X) * Φ (draw n X) ∂P + ∫ X, (a' - a) * Φ (draw n X) ∂P +
        ∫ X, (E₂ X - a') * Φ (draw n X) ∂P := by
    rw [← integral_add j1 j3, ← integral_add (j1.fun_add j3) j2]
    refine integral_congr_ae ?_
    filter_upwards [hae] with X hX
    simp only [hX]; ring
  change ‖∫ X, (E₁ X - a) * B (countIn (Ico 0 b)ᶜ (draw n X)) ∂P‖ ≤ _
  rw [e]
  refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ (h2 Φ hΦ fun w => hB _))
  · -- the count and the sum over the blocks
    have hTU : MemLp (fun X => T X - U X) 2 P := hT.sub hU
    have k1 := abs_dev_le hTU
    have k0 : ∫ X, T X - U X ∂P = m - m' :=
      integral_sub (hT.integrable one_le_two) (hU.integrable one_le_two)
    rw [k0] at k1
    have k2 : √Var[fun X => T X - U X; P] ≤ ε*√n := by
      refine (Real.sqrt_le_sqrt h.near).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
    have i3 : Integrable (fun X => |T X - U X - (m - m')|) P :=
      ((hTU.integrable one_le_two).sub (integrable_const _)).abs
    refine (norm_integral_le_of_norm_le (g := fun X =>
      |t| * (|T X - U X - (m - m')|/√n + |m'/√n|))
      (((i3.div_const _).add (integrable_const _)).const_mul _) (ae_of_all _ fun X => ?_)).trans ?_
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hB _)).trans ((phase_sub _ _).trans ?_)
      have e : t*((T X - m)/√n) - t*(U X/√n) = t*((T X - U X - (m - m'))/√n - m'/√n) := by ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg t)
      rw [abs_div, abs_of_pos hn']
    · rw [integral_const_mul, integral_add (i3.div_const _) (integrable_const _), integral_div]
      simp only [integral_const, probReal_univ, one_smul]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ h1) (abs_nonneg t)
      rw [div_le_iff₀ hn']
      exact k1.trans k2
  · -- the two variances
    have k1 : ‖a' - a‖ ≤ ϑ*t^2/2 := by
      simp only [a, a']
      rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have := var_nonneg (μ := densLaw f) (n := n) Y
      refine (gauss_sub (by positivity) (by positivity)).trans ?_
      rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_two]
      gcongr
      exact h.var
    refine (norm_integral_le_of_norm_le_const (C := ϑ*t^2/2) (ae_of_all _ fun X => ?_)).trans ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hB _)).trans k1
    · simp

/-- **The normal limit in a window of the unit interval**, with a factor that depends on the number
of data outside of the window, and the limit of the variance. -/
theorem unit_limit (hr : Regular f) (hK : HasCutter f) (hw : IsWin win) {σ : ℝ}
    (h : LongClose f win (σ^2) 0 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    (∀ t η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ B : ℕ → ℂ, (∀ k, ‖B k‖ ≤ 1) →
      ‖∫ X, (Complex.exp (Complex.I * (t*((win f n 0 b (draw n X) -
          ∫ Z, win f n 0 b (draw n Z) ∂iidLaw (densLaw f) n)/√n) : ℝ)) -
        Complex.exp (-(σ^2*(∫ x in (0:ℝ)..b, f x)*t^2/2) : ℝ)) * B (countIn (Ico 0 b)ᶜ (draw n X))
          ∂iidLaw (densLaw f) n‖ ≤ η) ∧
    Tendsto (fun n : ℕ => Var[fun X => win f n 0 b (draw n X); iidLaw (densLaw f) n]/n) atTop
      (𝓝 (σ^2*∫ x in (0:ℝ)..b, f x)) := by
  have := hr.h1.prob
  have hf := hr.cont
  set q := ∫ x in (0:ℝ)..b, f x
  have hq : 0 < q := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hf.intervalIntegrable _ _) (fun x hx => hr.pos x ⟨hx.1.le, hx.2.le.trans hb.2.le⟩) hb.1
  have mX (n : ℕ) (hn : 0 < n) :
      MemLp (fun X => win f n 0 b (draw n X)) 2 (iidLaw (densLaw f) n) :=
    four_two (memLp_iid (hw.four hf hn hb.1) (hw.meas hf hn hb.1))
  constructor
  · intro t η hη
    set η' := η/(4*(1+|t|)) with hη'
    have hη0 : 0 < η' := by positivity
    obtain ⟨ϑ₁, h1, h2⟩ := outside_limit t hq hη0
    set ϑ := min ϑ₁ (η/(2*(1+t^2)))
    have hϑ : 0 < ϑ := by positivity
    obtain ⟨M, c, c', K, A, Y, s, hc, hc', hC⟩ := exists_blocks hr hK hw h hb hϑ hη0
    have hS : ∀ᶠ n in atTop, Share (densLaw f) M c c' q ϑ₁ n (A n) (Y n) (s n) := by
      filter_upwards [hC] with n hn
      exact ⟨hn.share.win, hn.share.zero, hn.share.many, hn.share.mass,
        hn.share.cov.trans (min_le_left _ _)⟩
    obtain ⟨-, c2, -⟩ := Windows.clt hc (hS.mono fun n h => h.win)
    filter_upwards [hC, h2 hc hc' hS, c2.abs.eventually_le_const (by simpa using hη0),
      eventually_gt_atTop 0] with n h3 h4 h5 hn B hB
    refine (h3.char hn (mX n hn) hη0.le (by positivity) h5 h4 hB).trans ?_
    have k1 : ϑ*t^2/2 ≤ η/4 := by
      have : ϑ ≤ η/(2*(1+t^2)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [sq_nonneg t]
    have k2 : η'*(1+|t|) = η/4 := by rw [hη']; field_simp
    have := abs_nonneg t
    nlinarith [mul_nonneg hη0.le this]
  · -- the variance
    let Z (n : ℕ) (X : Fin n → ℝ) : ℝ := if 0 < n then win f n 0 b (draw n X) else 0
    have mZ (n : ℕ) : MemLp (Z n) 2 (iidLaw (densLaw f) n) := by
      by_cases hn : 0 < n
      · simpa only [Z, hn, ite_true] using mX n hn
      · simp only [Z, hn, ite_false]; exact memLp_const 0
    have key : Tendsto (dev (fun n => iidLaw (densLaw f) n) Z) atTop (𝓝 √(σ^2*q)) := by
      rw [Metric.tendsto_nhds]
      intro e he
      obtain ⟨ε, hε, hε1, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 3*ε < e :=
        ⟨min 1 (e/4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (e/4)]⟩
      obtain ⟨M, c, c', K, A, Y, s, hc, hc', hC⟩ :=
        exists_blocks hr hK hw h hb (ϑ := ε^2) (by positivity) hε
      have hsig : ∀ᶠ n in atTop, |sigP (densLaw f) n (Y n) - σ^2*q| ≤ 2*ε^2 := by
        filter_upwards [hC] with n h1
        have b1 := h1.var
        have b2 : covP (densLaw f) n (Y n)^2 ≤ ε^2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) (h1.share.cov.trans ?_) 2
          nlinarith
        have b3 := sq_nonneg (covP (densLaw f) n (Y n))
        obtain ⟨b4, b5⟩ := abs_le.mp b1
        rw [sigP]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hW := hC.mono fun n h => h.share.win
      obtain ⟨c1, c2, c3⟩ := Windows.clt hc hW
      have ha : Approx (fun n => iidLaw (densLaw f) n) Z
          (fun n X => total (Y n) (draw n X)) (fun n => sigP (densLaw f) n (Y n)) ε := by
        refine ⟨hC.mono fun n h => h.mem, fun t => ?_, c2, c3, ?_, ?_⟩
        · simpa only [Complex.ofReal_neg] using c1 t
        · filter_upwards [hC, eventually_gt_atTop 0] with n h1 hn
          simpa only [Z, hn, ite_true] using h1.near
        · filter_upwards [hW, eventually_gt_atTop 0] with n h1 hn
          exact (h1.var_bounds hc hn).1
      have h3 := ha.dev_near mZ hε (by positivity : 0 ≤ σ^2*q) (by nlinarith) hsig
      filter_upwards [h3] with n h7
      rw [Real.dist_eq]
      exact h7.trans_lt hεe
    have h4 := key.pow 2
    rw [Real.sq_sqrt (by positivity)] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [dev_sq]
    simp only [Z, hn, ite_true]

end TameBins.Normal
