module

public import CountClt.PiecesFrame
public import CountClt.PiecesLower
public import CountClt.Normal
import CountClt.DefectBlocks
import CountClt.LimitZoom
import CountClt.RunProb
import CountClt.WaveOuter
import CountClt.Covariance
import Mathlib.Tactic

/-! # Windows outside of the zones

For Lemma 9 of `oracle/notes/clt-class-lean.md`, for one sample size n. The grid p has all points
s i of a row among its points (`IsGrid`, `exists_isGrid`). `offPart` is the count of a window, or 0
if the window is in a zone. The centred parts satisfy the hypotheses of the normal limit over
windows (`IsGrid.windows`). The count of [s i, s j) minus the sum of the parts is small if the rest
of each gap and the defects at the points s l are small (`IsGrid.run_sd`). The rest of a gap away
from the critical points is the one of a density with kinks (`IsGrid.gap_var`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f G : ℝ → ℝ} {Z : Finset ℝ} {ϑ L D lo hi Λ : ℝ} {n N K : ℕ} {s p : ℕ → ℝ} {r : ℕ → ℕ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### The grid -/

/-- The points p 0 < … < p K are the ends of windows with lengths between L/n^{1/3} and 2L/n^{1/3},
and s i is the point with number r i. -/
structure IsGrid (n : ℕ) (L : ℝ) (N : ℕ) (s : ℕ → ℝ) (K : ℕ) (p : ℕ → ℝ) (r : ℕ → ℕ) : Prop where
  block : ∀ j < K, IsBlock n L (p j) (p (j+1))
  zero : r 0 = 0
  one : r N = K
  lt : ∀ i < N, r i < r (i+1)
  eq : ∀ i ≤ N, p (r i) = s i

/-- One grid through all points of a row, for large n. -/
theorem exists_isGrid (hL : 0 < L) (h0 : s 0 = 0) (h1 : s N = 1) (hs : ∀ i < N, s i < s (i+1)) :
    ∀ᶠ n : ℕ in atTop, ∃ K p r, IsGrid n L N s K p r := by
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_le (Finset.range N) (g := fun i => s (i+1) - s i)
    fun i hi => sub_pos.mpr (hs i (Finset.mem_range.mp hi))
  filter_upwards [scale_tendsto.eventually_ge_atTop (L/δ), eventually_gt_atTop 0] with n hn hn0
  obtain ⟨K, p, r, a1, a2, a3, a4, a5⟩ := exists_blocks hn0 hL N s h0.ge h1.le fun i hi => by
    calc L = L/δ*δ := by field_simp
      _ ≤ (n:ℝ)^(1/3:ℝ)*(s (i+1) - s i) := by
        gcongr; exact hδs i (Finset.mem_range.mpr hi)
  exact ⟨K, p, r, a1, a2, a3, a4, a5⟩

/-- One grid through finitely many given points. The windows have a length between L/n^{1/3} and
2L/n^{1/3}. -/
theorem exists_grid_through (A : Finset ℝ) (hA : ∀ a ∈ A, a ∈ Icc (0:ℝ) 1) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ (K : ℕ) (p : ℕ → ℝ), p 0 = 0 ∧ p K = 1 ∧
      (∀ j < K, IsBlock n L (p j) (p (j+1))) ∧ ∀ a ∈ A, ∃ j ≤ K, p j = a := by
  classical
  obtain ⟨N, s, -, s0, s1, slt, -, ex, -⟩ := exists_sorted (C := insert 0 (insert 1 A)) (by simp)
    (by simp) fun c hc => by
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp
      · exact hA c hc
  filter_upwards [exists_isGrid hL s0 s1 fun i hi => slt i (i+1) i.lt_succ_self hi]
    with n ⟨K, p, r, g⟩
  refine ⟨K, p, ?_, ?_, g.block, fun a ha => ?_⟩
  · rw [← g.zero, g.eq 0 N.zero_le, s0]
  · rw [← g.one, g.eq N le_rfl, s1]
  · obtain ⟨i, hi, h1⟩ := ex a (by simp [ha])
    exact ⟨r i, g.one ▸ steps_mono g.lt hi le_rfl, (g.eq i hi).trans h1⟩

theorem IsGrid.mono (g : IsGrid n L N s K p r) {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) : r i ≤ r j :=
  steps_mono g.lt h hj

theorem IsGrid.le (g : IsGrid n L N s K p r) {i : ℕ} (hi : i ≤ N) : r i ≤ K :=
  g.one ▸ g.mono hi le_rfl

theorem IsGrid.cuts (g : IsGrid n L N s K p r) (hL : 0 < L) (h0 : s 0 = 0) (h1 : s N = 1) :
    Cuts p K where
  zero := by rw [← g.zero, g.eq 0 N.zero_le, h0]
  one := by rw [← g.one, g.eq N le_rfl, h1]
  lt := fun j hj => (g.block j hj).lt hL

/-- The number of windows. -/
theorem IsGrid.count (g : IsGrid n L N s K p r) (hL : 0 < L) (h0 : s 0 = 0) (h1 : s N = 1) :
    L*K ≤ (n:ℝ)^(1/3:ℝ) ∧ (n:ℝ)^(1/3:ℝ) ≤ 2*L*K := by
  have h := row_length g.block (Nat.zero_le K) le_rfl
  rw [(g.cuts hL h0 h1).zero, (g.cuts hL h0 h1).one] at h
  simpa using h

/-! ### The parts -/

open Classical in
/-- The count of window a if the window has distance at least ϑ from Z, and 0 if not. -/
def offPart (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (Z : Finset ℝ) (ϑ : ℝ)
    (p : ℕ → ℝ) (a : ℕ) (w : Batch) : ℝ :=
  if Icc (p a) (p (a+1)) ⊆ off Z ϑ then win f n (p a) (p (a+1)) w else 0

/-- The centred part. -/
def offCen (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (Z : Finset ℝ) (ϑ : ℝ)
    (p : ℕ → ℝ) (K : ℕ) (a : Fin K) (w : Batch) : ℝ :=
  offPart win f n Z ϑ p a w - ∫ v, offPart win f n Z ϑ p a v ∂poissonSample (densLaw f) n

theorem offPart_cases (a : ℕ) : offPart win f n Z ϑ p a = win f n (p a) (p (a+1)) ∨
    offPart win f n Z ϑ p a = fun _ => 0 := by
  by_cases h : Icc (p a) (p (a+1)) ⊆ off Z ϑ
  · exact .inl (funext fun w => ite_eq_left h)
  · exact .inr (funext fun w => ite_eq_right h)

theorem offPart_meas (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) {a : ℕ}
    (ha : p a < p (a+1)) :
    Measurable[countField (Ico (p a) (p (a+1)))] (offPart win f n Z ϑ p a) := by
  rcases offPart_cases a (win := win) (f := f) (n := n) (Z := Z) (ϑ := ϑ) (p := p)
    with h | h <;> rw [h]
  · exact hw.measurable hf hn ha
  · exact @measurable_const _ _ _ (countField _) _

theorem offPart_four (hw : IsWin win) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hn : 0 < n) {a : ℕ} (ha : p a < p (a+1)) :
    MemLp (offPart win f n Z ϑ p a) 4 (poissonSample (densLaw f) n) := by
  rcases offPart_cases a (win := win) (f := f) (n := n) (Z := Z) (ϑ := ϑ) (p := p)
    with h | h <;> rw [h]
  · exact hw.four hf hn ha
  · exact memLp_const 0

theorem total_offCen (w : Batch) : total (offCen win f n Z ϑ p K) w =
    ∑ a ∈ Finset.range K, offPart win f n Z ϑ p a w -
      ∑ a ∈ Finset.range K, ∫ v, offPart win f n Z ϑ p a v ∂poissonSample (densLaw f) n := by
  rw [total, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range fun a =>
    offPart win f n Z ϑ p a w - ∫ v, offPart win f n Z ϑ p a v ∂poissonSample (densLaw f) n]
  rfl

theorem offCen_memLp (g : Cuts p K) (hw : IsWin win) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] (hn : 0 < n) :
    MemLp (total (offCen win f n Z ϑ p K)) 4 (poissonSample (densLaw f) n) :=
  memLp_finsetSum _ fun a _ => (offPart_four hw hf hn (g.lt a a.2)).sub (memLp_const _)

theorem offCen_meas (g : Cuts p K) (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) :
    Measurable (total (offCen win f n Z ϑ p K)) :=
  Finset.measurable_sum _ fun a _ =>
    ((offPart_meas hw hf hn (g.lt a a.2)).mono (countField_le _) le_rfl).sub_const _

/-- The constant in `Windows`. -/
def gridConst (lo hi L : ℝ) : ℝ := min (lo/2) (min (1/(2*hi)) (1/(2*L)))

/-- The centred parts satisfy all hypotheses of the normal limit. -/
theorem IsGrid.windows (g : IsGrid n L N s K p r) (h0 : s 0 = 0) (h1 : s N = 1)
    (h : Bounds f lo hi Λ) (hhi : 0 < hi) (hf : Continuous f) (hd : H1Density f)
    [IsProbabilityMeasure (densLaw f)] {M₄ : ℝ} (hn : 0 < n) (hL : 1 ≤ L) (hM : 0 ≤ M₄)
    (hw : IsWin win)
    (he : ∀ x z, 0 ≤ x → z ≤ 1 → 1*(n:ℝ)^(-(1/3):ℝ) ≤ z-x →
      ∫ w, win f n x z w ^ 4 ∂poissonSample (densLaw f) n ≤ M₄*((n:ℝ)^(2/3:ℝ)*(z-x))^4) :
    Windows (densLaw f) (16*(M₄*(2*L)^4)) (gridConst lo hi L) n (HalfGrid.region p K)
      (offCen win f n Z ϑ p K) := by
  have hL0 : 0 < L := by linarith
  have c := g.cuts hL0 h0 h1
  obtain ⟨k1, k2⟩ := g.count hL0 h0 h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := by positivity
  have hlo := h.lo_pos
  have hK' : (0:ℝ) < K := by
    by_contra! hc
    have : 2*L*K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hK : 0 < K := by exact_mod_cast hK'
  have e2 : (n:ℝ)^(2/3:ℝ) = T^2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e4 : (n:ℝ)^(4/3:ℝ) = T^4 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  set c₀ := gridConst lo hi L
  have hc0 : 0 < c₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have c1 : c₀ ≤ lo/2 := min_le_left _ _
  have c2 : c₀*(2*hi) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have c3 : c₀*(2*L) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have mL (a : Fin K) := offPart_four (Z := Z) (ϑ := ϑ) hw hf hn (c.lt a a.2)
  refine ⟨?_, ?_, region_measurable _ _, c.region_disj, c.region_cover hK, fun a => ?_, fun a => ?_,
    fun a => ?_, fun a => ?_⟩
  · calc c₀*T ≤ c₀*(2*L*K) := by gcongr
      _ = c₀*(2*L)*K := by ring
      _ ≤ 1*K := by gcongr
      _ = K := one_mul _
  · rw [le_div_iff₀ hc0]
    have : c₀ ≤ L := by nlinarith
    calc (K:ℝ)*c₀ ≤ K*L := by gcongr
      _ = L*K := mul_comm _ _
      _ ≤ T := k1
  · rw [c.region_mass hd]
    obtain ⟨-, -, b1, b2⟩ := g.block a a.2
    obtain ⟨m1, m2⟩ := h.mass hf (c.mem a.2.le).1 (c.lt a a.2).le (c.mem a.2).2
    have g0 := sub_pos.mpr (c.lt a a.2)
    set ℓ := p (a+1) - p a
    constructor
    · refine le_trans ?_ m1
      rw [div_le_iff₀ hK']
      have a1 : 1 ≤ 2*K*ℓ := by
        have : T*1 ≤ T*(2*K*ℓ) := by
          calc T*1 ≤ 2*L*K := by linarith
            _ ≤ 2*(T*ℓ)*K := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_left this hT0
      nlinarith
    · refine m2.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have a1 : K*ℓ ≤ 2 := by
        have : T*(K*ℓ) ≤ T*2 := by
          calc T*(K*ℓ) = K*(T*ℓ) := by ring
            _ ≤ K*(2*L) := by gcongr
            _ = 2*(L*K) := by ring
            _ ≤ _ := by linarith
        exact le_of_mul_le_mul_left this hT0
      calc hi*ℓ*(c₀*K) = c₀*hi*(K*ℓ) := by ring
        _ ≤ c₀*hi*2 := by gcongr
        _ ≤ 1 := by linarith
  · exact (Measurable.sub_const (offPart_meas hw hf hn (c.lt a a.2)) _).mono
      (countField_mono subset_union_left) le_rfl
  · unfold offCen
    rw [integral_sub ((mL a).integrable (by norm_num)) (integrable_const _)]
    simp
  · have m1 := (mL a).sub
      (memLp_const (∫ v, offPart win f n Z ϑ p a v ∂poissonSample (densLaw f) n))
    refine ⟨(memLp_four_iff m1.aestronglyMeasurable).mp m1, (centred_four (mL a)).trans ?_⟩
    rw [mul_assoc 16]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [e4]
    rcases offPart_cases a (win := win) (f := f) (n := n) (Z := Z) (ϑ := ϑ) (p := p)
      with h2 | h2 <;> rw [h2]
    swap
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
    obtain ⟨b0, b0', b1, b2⟩ := g.block a a.2
    refine (he _ _ b0 b0' ((unit_length hn).mpr (hL.trans b1))).trans ?_
    have g0 := sub_pos.mpr (c.lt a a.2)
    rw [e2]
    set ℓ := p (a+1) - p a
    calc M₄*(T^2*ℓ)^4 = M₄*((T*ℓ)^4*T^4) := by ring
      _ ≤ M₄*((2*L)^4*T^4) := by gcongr
      _ = _ := by ring

/-! ### The rest -/

/-- The sum of the parts over the gaps i, …, j-1. -/
def offSum (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (Z : Finset ℝ) (ϑ : ℝ)
    (p : ℕ → ℝ) (r : ℕ → ℕ) (i j : ℕ) (w : Batch) : ℝ :=
  ∑ a ∈ Finset.Ico (r i) (r j), offPart win f n Z ϑ p a w

theorem offSum_memLp (g : IsGrid n L N s K p r) (hL : 0 < L) (hw : IsWin win) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] (hn : 0 < n) (i : ℕ) {j : ℕ} (hj : j ≤ N) :
    MemLp (offSum win f n Z ϑ p r i j) 2 (poissonSample (densLaw f) n) :=
  memLp_finsetSum _ fun a ha => four_two (offPart_four hw hf hn
    ((g.block a ((Finset.mem_Ico.mp ha).2.trans_le (g.le hj))).lt hL))

theorem offSum_meas (g : IsGrid n L N s K p r) (hL : 0 < L) (hw : IsWin win) (hf : Continuous f)
    (hn : 0 < n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    Measurable[countField (Ico (s i) (s j))] (offSum win f n Z ϑ p r i j) := by
  let _ : MeasurableSpace Batch := countField (Ico (s i) (s j))
  refine Finset.measurable_sum _ fun a ha => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ha
  have h3 := g.le hj
  refine (offPart_meas hw hf hn ((g.block a (h2.trans_le h3)).lt hL)).mono
    (countField_mono (Ico_subset_Ico ?_ ?_)) le_rfl
  · rw [← g.eq i (hij.trans hj)]; exact row_mono g.block hL h1 (by omega)
  · rw [← g.eq j hj]; exact row_mono g.block hL h2 h3

theorem offSum_add (g : IsGrid n L N s K p r) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ N)
    (w : Batch) : offSum win f n Z ϑ p r i j w + offSum win f n Z ϑ p r j l w =
      offSum win f n Z ϑ p r i l w :=
  Finset.sum_Ico_consecutive _ (g.mono hij (hjl.trans hl)) (g.mono hjl hl)

/-- The rest of a run of gaps: the rests of the gaps and the defects between them. -/
theorem IsGrid.run_sd (g : IsGrid n L N s K p r) (hL : 0 < L) (hs : ∀ i < N, s i < s (i+1))
    (hw : IsWin win) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)] (hn : 0 < n)
    (h1 : ∀ i < N, √Var[fun w => win f n (s i) (s (i+1)) w - offSum win f n Z ϑ p r i (i+1) w;
      poissonSample (densLaw f) n] ≤ D)
    (h2 : ∀ i l, i < l → l < N →
      √Var[cutDefect win f n (s i) (s l) (s (l+1)); poissonSample (densLaw f) n] ≤ D)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    √Var[fun w => win f n (s i) (s j) w - offSum win f n Z ϑ p r i j w;
      poissonSample (densLaw f) n] ≤ 2*(j - i)*D := by
  have mono {a b : ℕ} (hab : a < b) (hb : b ≤ N) : s a < s b := by
    induction b, hab using Nat.le_induction with
    | base => exact hs a (by omega)
    | succ b hab ih => exact (ih (by omega)).trans (hs b (by omega))
  have rest {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
      MemLp (fun w => win f n (s a) (s b) w - offSum win f n Z ϑ p r a b w) 2
        (poissonSample (densLaw f) n) :=
    (four_two (hw.four hf hn (mono hab hb))).sub (offSum_memLp g hL hw hf hn a hb)
  induction j, hij using Nat.le_induction with
  | base =>
    have h3 := h1 i (by omega)
    have h4 := (Real.sqrt_nonneg _).trans h3
    push_cast
    calc _ ≤ D := h3
      _ ≤ _ := by linarith
  | succ j hij ih =>
    have hij' : i < j := hij
    have e : (fun w => win f n (s i) (s (j+1)) w - offSum win f n Z ϑ p r i (j+1) w) = fun w =>
        (cutDefect win f n (s i) (s j) (s (j+1)) w +
          (win f n (s i) (s j) w - offSum win f n Z ϑ p r i j w)) +
          (win f n (s j) (s (j+1)) w - offSum win f n Z ϑ p r j (j+1) w) := by
      funext w
      rw [← offSum_add g hij'.le j.le_succ hj, cutDefect, seg_pos (mono (by omega) hj),
        seg_pos (mono hij' (by omega)), seg_pos (hs j hj)]
      ring
    have m1 : MemLp (cutDefect win f n (s i) (s j) (s (j+1))) 2 (poissonSample (densLaw f) n) :=
      cutDefect_memLp hw hf hn
    rw [e]
    refine (sd_add (m1.add (rest hij' (by omega))) (rest j.lt_succ_self hj)).trans ?_
    have a1 := sd_add m1 (rest hij' (by omega))
    have a2 := h2 i j hij' hj
    have a3 := ih (by omega)
    have a4 := h1 j hj
    push_cast
    refine (add_le_add (a1.trans (add_le_add a2 a3)) a4).trans (le_of_eq (by ring))

/-- No part in a zone. -/
theorem offSum_zone (g : IsGrid n L N s K p r) (hL : 0 < L) {i : ℕ} (hi : i < N) {z : ℝ}
    (hz : z ∈ Z) (e1 : s i = zl z ϑ) (e2 : s (i+1) = zr z ϑ) (w : Batch) :
    offSum win f n Z ϑ p r i (i+1) w = 0 := by
  refine Finset.sum_eq_zero fun a ha => ite_eq_right fun hoff => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ha
  have h3 := g.le (i := i+1) hi
  have h4 : s i ≤ p a := by rw [← g.eq i hi.le]; exact row_mono g.block hL h1 (by omega)
  have h5 : p (a+1) ≤ s (i+1) := by rw [← g.eq (i+1) hi]; exact row_mono g.block hL h2 h3
  have h6 := (g.block a (by omega)).lt hL
  have h7 : z - ϑ ≤ s i := e1 ▸ le_max_right _ _
  have h8 : s (i+1) ≤ z + ϑ := e2 ▸ min_le_right _ _
  have h9 := hoff (show (p a + p (a+1))/2 ∈ Icc (p a) (p (a+1)) from
    ⟨by linarith, by linarith⟩) z hz
  exact h9.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- All parts away from the zones. -/
theorem offSum_off (g : IsGrid n L N s K p r) (hL : 0 < L) {i : ℕ} (hi : i < N)
    (h : Icc (s i) (s (i+1)) ⊆ off Z ϑ) (w : Batch) : offSum win f n Z ϑ p r i (i+1) w =
      ∑ a ∈ Finset.range (r (i+1) - r i), win f n (p (r i + a)) (p (r i + (a+1))) w := by
  rw [offSum, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun a ha => ite_eq_left (subset_trans (Icc_subset_Icc ?_ ?_) h)
  · rw [← g.eq i hi.le]
    exact row_mono g.block hL (by omega) (by have := g.le (i := i+1) hi; simp at ha; omega)
  · rw [← g.eq (i+1) hi]
    exact row_mono g.block hL (by simp at ha; omega) (g.le hi)

/-- The rest of a decomposition depends on the density on the interval only. -/
theorem rest_congr (hf : H1Density f) (hG : H1Density G) (hGc : Continuous G)
    (hw : IsWin win) (hn : 0 < n) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (h : ∀ x ∈ Icc u v, G x = f x) {m : ℕ} {y : ℕ → ℝ}
    (hy : ∀ a < m, u ≤ y a ∧ y a < y (a+1) ∧ y (a+1) ≤ v) :
    Var[fun w => win f n u v w - ∑ a ∈ Finset.range m, win f n (y a) (y (a+1)) w;
      poissonSample (densLaw f) n] =
    Var[fun w => win G n u v w - ∑ a ∈ Finset.range m, win G n (y a) (y (a+1)) w;
      poissonSample (densLaw G) n] := by
  have hz : Zoomed f G n n 0 1 u v := ⟨hn, hn, one_pos, hu, hv, by linarith, by linarith,
    fun x hx => by rw [zero_add, one_mul, mul_one, h x hx]⟩
  let Φ : Batch → ℝ := fun w =>
    win G n u v w - ∑ a ∈ Finset.range m, win G n (y a) (y (a+1)) w
  have hΦ : Measurable[countField (Ico u v)] Φ := by
    let _ : MeasurableSpace Batch := countField (Ico u v)
    refine Measurable.sub (hw.measurable hGc hn huv) (Finset.measurable_sum _ fun a ha => ?_)
    obtain ⟨h1, h2, h3⟩ := hy a (Finset.mem_range.mp ha)
    exact (hw.measurable hGc hn h2).mono (countField_mono (Ico_subset_Ico h1 h3)) le_rfl
  have hlaw := hz.law hf hG (Φ := Φ) (by
    rw [zero_add, zero_add, one_mul, one_mul]; exact hΦ)
  have hm : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  have hwe {a b : ℝ} (h1 : u ≤ a) (h2 : a < b) (h3 : b ≤ v) (w : Batch) :
      win f n a b w = win G n a b (zoom 0 1 w) := by
    have := congrFun (hz.win_eq hw h1 h2 h3) w
    simpa only [zero_add, one_mul, Function.comp] using this
  have e : (fun w => win f n u v w - ∑ a ∈ Finset.range m, win f n (y a) (y (a+1)) w) =
      Φ ∘ zoom 0 1 := by
    funext w
    simp only [Φ, Function.comp]
    rw [hwe le_rfl huv le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h1, h2, h3⟩ := hy a (Finset.mem_range.mp ha)
    exact hwe h1 h2 h3 w
  have e1 := variance_map (X := id) (Y := Φ ∘ zoom 0 1) (μ := poissonSample (densLaw f) n)
    aemeasurable_id (hm.comp (zoom_meas 0 1)).aemeasurable
  have e2 := variance_map (X := id) (Y := Φ) (μ := poissonSample (densLaw G) n) aemeasurable_id
    hm.aemeasurable
  rw [hlaw] at e1
  rw [e]
  exact e1.symm.trans e2

/-- The rest of a gap away from the critical points, where f = G. -/
theorem IsGrid.gap_var (g : IsGrid n L N s K p r) (h0 : s 0 = 0) (h1 : s N = 1) (hf : H1Density f)
    (hG : H1Density G) (hGc : Continuous G) (hw : IsWin win) (hn : 0 < n)
    {b C δ : ℝ} (hL : 0 < L) (hb : b ≤ L) (hC : |C| ≤ δ*L) {i : ℕ} (hi : i < N)
    (hoff : Icc (s i) (s (i+1)) ⊆ off Z ϑ) (hGf : ∀ x ∈ Icc (0:ℝ) 1, x ∈ off Z ϑ → G x = f x)
    (hv : ∀ (K : ℕ) (z : ℕ → ℝ), 0 ≤ z 0 → z K ≤ 1 →
      (∀ a < K, b*(n:ℝ)^(-(1/3):ℝ) ≤ z (a+1) - z a) → ∀ win, IsWin win →
      Var[fun w => win G n (z 0) (z K) w - ∑ a ∈ Finset.range K, win G n (z a) (z (a+1)) w;
        poissonSample (densLaw G) n] ≤ C * K * (n:ℝ)^(2/3:ℝ)) :
    Var[fun w => win f n (s i) (s (i+1)) w - offSum win f n Z ϑ p r i (i+1) w;
      poissonSample (densLaw f) n] ≤ δ*n := by
  have c := g.cuts hL h0 h1
  have hr := g.lt i hi
  have hrK := g.le (i := i+1) hi
  have q0 : p (r i + 0) = s i := g.eq i hi.le
  have q1 : p (r i + (r (i+1) - r i)) = s (i+1) := by
    rw [Nat.add_sub_cancel' hr.le]; exact g.eq (i+1) hi
  have hlt : s i < s (i+1) := by
    rw [← g.eq i hi.le, ← g.eq (i+1) hi]
    exact (c.lt _ (by omega)).trans_le (c.mono hr hrK)
  have hu : 0 ≤ s i := by rw [← g.eq i hi.le]; exact (c.mem (by omega)).1
  have hv1 : s (i+1) ≤ 1 := by rw [← g.eq (i+1) hi]; exact (c.mem hrK).2
  simp only [offSum_off g hL hi hoff]
  rw [rest_congr hf hG hGc hw hn hu hlt hv1
    (fun x hx => hGf x ⟨hu.trans hx.1, hx.2.trans hv1⟩ (hoff hx)) (y := fun a => p (r i + a))
    (fun a ha => ⟨by rw [← q0]; exact c.mono (by omega) (by omega), c.lt _ (by omega),
      by rw [← q1]; exact c.mono (by omega) (by omega)⟩)]
  have h2 := hv (r (i+1) - r i) (fun a => p (r i + a)) (by simp only [q0]; exact hu)
    (by simp only [q1]; exact hv1)
    (fun a ha => (unit_length hn).mpr (hb.trans (g.block (r i + a) (by omega)).2.2.1)) win hw
  simp only [q0, q1] at h2
  refine h2.trans ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have k1 := (g.count hL h0 h1).1
  have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  obtain ⟨-, u2, -⟩ := units hn
  have k2 : ((r (i+1) - r i : ℕ):ℝ) ≤ K := by exact_mod_cast (by omega : r (i+1) - r i ≤ K)
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg C).trans hC) hL
  rw [e2]
  set T := (n:ℝ)^(1/3:ℝ)
  calc C * ((r (i+1) - r i : ℕ):ℝ) * T^2 ≤ (δ*L) * K * T^2 := by
        gcongr; exact (le_abs_self C).trans hC
    _ = δ*(L*K)*T^2 := by ring
    _ ≤ δ*T*T^2 := by gcongr
    _ = δ*T^3 := by ring
    _ = _ := by rw [← u2]

/-- The lower bound for the variance of a sum over windows, from the one of the count. -/
theorem total_low (hf : Continuous f) [IsProbabilityMeasure (densLaw f)] (hn : 0 < n)
    (hw : IsWin win) {Y : Fin K → Batch → ℝ} (mS : MemLp (total Y) 2 (poissonSample (densLaw f) n))
    {ε c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ β : ℝ, c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n])
    (h2 : √Var[fun w => win f n 0 1 w - total Y w; poissonSample (densLaw f) n] ≤ ε*√n) :
    √c - ε ≤ √(sigP (densLaw f) n Y) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  set P := poissonSample (densLaw f) n
  obtain ⟨s1, -, s2⟩ := size_facts (μ := densLaw f) (n := n)
  have mN := four_two s1
  have mm := four_two (hw.four (μ := densLaw f) hf hn zero_lt_one)
  set β := covP (densLaw f) n Y with hβ
  have e1 : cov[total Y, fun w => (w.1:ℝ); P] = β*n := by
    rw [hβ, covP, div_mul_cancel₀ _ hn'.ne']
  have e2 : Var[fun w => total Y w - β*(w.1:ℝ); P] = sigP (densLaw f) n Y * n := by
    have h3 : Var[fun w => total Y w - β*(w.1:ℝ); P] = _ := variance_sub mS (mN.const_mul β)
    rw [h3, variance_const_mul, covariance_const_mul_right, e1, s2, sigP, ← hβ, varP, sub_mul,
      div_mul_cancel₀ _ hn'.ne']
    ring
  have h3 := sd_sub (mm.sub (mN.const_mul β)) (mS.sub (mN.const_mul β))
  have e3 : (fun w => ((win f n 0 1 - fun w : Batch => β*(w.1:ℝ)) w) -
      (total Y - fun w : Batch => β*(w.1:ℝ)) w) = fun w => win f n 0 1 w - total Y w := by
    funext w; simp only [Pi.sub_apply]; ring
  rw [e3] at h3
  change √Var[fun w => win f n 0 1 w - β*(w.1:ℝ); P] ≤
    √Var[fun w => total Y w - β*(w.1:ℝ); P] + _ at h3
  have h4 := (Real.sqrt_le_sqrt (h1 β)).trans (h3.trans (add_le_add le_rfl h2))
  rw [e2, Real.sqrt_mul hc, Real.sqrt_mul' _ hn'.le, ← add_mul] at h4
  linarith [le_of_mul_le_mul_right h4 hs]

end OracleCount.CLT
