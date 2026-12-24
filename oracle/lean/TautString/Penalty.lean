module

public import TautString.PenaltyLower
public import TautString.Hist

/-! # The string is the total variation penalized least squares fit

`string_minimizes`: the string minimizes J(g) = ½ ∫ g² - ∫ g dF_n + ε TV(g), with a quadratic gap.
`string_unique`: so there is only one string. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n m : ℕ} {X : Fin n → ℝ} {B C : Bins} {v u : ℝ × ℝ → ℝ} {ε x : ℝ} {t w : ℕ → ℝ}
  {g : ℝ → ℝ}

/-- **The criterion** ½ ∫ g² - n⁻¹ ∑ g(X_i) + ε TV(g), where g(X_i) is the larger of the two
one-sided limits. TV is the variation on the open interval (0,1). -/
def penalized (X : Fin n → ℝ) (ε : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1/2) * (∫ x in (0:ℝ)..1, g x ^ 2) - (∑ i, peak g (X i)) / n +
    ε * (eVariationOn g (Ioo 0 1)).toReal

/-! ### The value at the string -/

theorem stepFn_leftLim (h : FreePartition B) (v : ℝ × ℝ → ℝ) {e : ℝ × ℝ} (he : e ∈ B)
    (hx : x ∈ Ioc e.1 e.2) : (stepFn B v).leftLim x = v e := by
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact (stepFn_eq h v he ⟨hy.1.le, hy.2.trans_le hx.2⟩).symm

theorem stepFn_rightLim (h : FreePartition B) (v : ℝ × ℝ → ℝ) {e : ℝ × ℝ} (he : e ∈ B)
    (hx : x ∈ Ico e.1 e.2) : (stepFn B v).rightLim x = v e := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  exact (stepFn_eq h v he ⟨hx.1.trans hy.1.le, hy.2⟩).symm

/-- At an observation the larger limit is the height of the bin that counts it. -/
theorem sum_peak (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    (∑ i, peak (stepFn B v) (X i)) / n = ∑ e ∈ B, v e * tallMass X B v e := by
  classical
  have key (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : peak (stepFn B v) x =
      ∑ e ∈ B, v e * if x ∈ Icc e.1 e.2 ∧ ∀ e' ∈ B, x ∈ Icc e'.1 e'.2 → v e' ≤ v e then 1 else 0 := by
    obtain ⟨d, hd, hxd⟩ := h.part.covers x ⟨hx.1.le, hx.2⟩
    have hr := stepFn_rightLim h.part v hd hxd
    have hdp := h.part.proper d hd
    rcases hxd.1.eq_or_lt with h1 | h1
    · -- x is a vertex
      obtain ⟨c, hc, hcx⟩ : ∃ c ∈ B, c.2 = x := by
        obtain ⟨m, t, h2, h3, h4, h5, h6, h7, h8⟩ := exists_knots h.part
        obtain ⟨i, hi, rfl⟩ := h8 d hd
        rcases Nat.eq_zero_or_pos i with rfl | h9
        · simp only [h5] at h1; linarith [hx.1]
        · refine ⟨_, h7 (i-1) (by omega), ?_⟩
          simp only [Nat.sub_add_cancel h9]; exact h1
      have hcp := h.part.proper c hc
      have hl := stepFn_leftLim h.part v hc (x := x) ⟨hcx ▸ hcp.2.1, hcx.ge⟩
      have hcd : c ≠ d := fun h2 => by rw [h2] at hcx; exact absurd hcx hxd.2.ne'
      have hall (e) (he : e ∈ B) (hxe : x ∈ Icc e.1 e.2) : e = c ∨ e = d := by
        by_contra! h2
        rcases (h.part.sep e he d hd).resolve_left h2.2 with h3 | h3
        · rcases (h.part.sep e he c hc).resolve_left h2.1 with h4 | h4
          · linarith [hxe.2, hcp.2.1]
          · linarith [(h.part.proper e he).2.1]
        · linarith [hxe.1, hxd.2]
      have hxc : x ∈ Icc c.1 c.2 := ⟨hcx ▸ hcp.2.1.le, hcx.ge⟩
      have hxd' : x ∈ Icc d.1 d.2 := ⟨hxd.1, hxd.2.le⟩
      have hiff (e) (hxe : x ∈ Icc e.1 e.2) : (x ∈ Icc e.1 e.2 ∧
          ∀ e' ∈ B, x ∈ Icc e'.1 e'.2 → v e' ≤ v e) ↔ v c ≤ v e ∧ v d ≤ v e :=
        ⟨fun h2 => ⟨h2.2 c hc hxc, h2.2 d hd hxd'⟩, fun h2 => ⟨hxe, fun e' he' h3 => by
          rcases hall e' he' h3 with rfl | rfl
          · exact h2.1
          · exact h2.2⟩⟩
      rw [← Finset.sum_subset (s₁ := {c, d}) (by simp [Finset.insert_subset_iff, hc, hd])
        fun e he h2 => ?_, Finset.sum_pair hcd, peak, hl, hr]
      · simp only [hiff c hxc, hiff d hxd']
        have h3 := h.turn c hc d hd (hcx.trans h1.symm)
        rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
        · simp [h3.le, h3.not_ge]
        · simp [h3.le, h3.not_ge]
      · rw [ite_eq_right fun h3 => ?_, mul_zero]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        exact h2 (hall e he h3.1)
    · have hl := stepFn_leftLim h.part v hd (x := x) ⟨h1, hxd.2.le⟩
      have hall (e) (he : e ∈ B) (hxe : x ∈ Icc e.1 e.2) : e = d := by
        by_contra h2
        rcases (h.part.sep e he d hd).resolve_left h2 with h3 | h3
        · linarith [hxe.2]
        · linarith [hxe.1, hxd.2]
      rw [Finset.sum_eq_single_of_mem d hd fun e he h2 => ?_, peak, hl, hr, max_self,
        ite_eq_left ⟨⟨hxd.1, hxd.2.le⟩, fun e he h2 => by rw [hall e he h2]⟩, mul_one]
      rw [ite_eq_right fun h3 => h2 (hall e he h3.1), mul_zero]
  simp_rw [key _ (hX _), tallMass]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Summation by parts. -/
theorem sum_tops (w : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), w i * (topR w (k+1) i + topL w i) =
      ∑ i ∈ Finset.range k, |w (i+1) - w i| - ∑ i ∈ Finset.range k,
        (if w (i+1) = w i then w i + w (i+1) else 0) := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ' (fun i => w i * topL w i)]
  have h1 : topR w (k+1) k = 0 := by simp [topR]
  have h2 : topL w 0 = 0 := by simp [topL]
  rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h3 : i ≠ k := (Finset.mem_range.mp hi).ne
  simp only [topR, topL, add_left_inj, h3, ite_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rcases lt_trichotomy (w i) (w (i+1)) with h4 | h4 | h4
  · simp only [h4, h4.not_gt, h4.ne', ite_true, ite_false, abs_of_pos (sub_pos.mpr h4)]; ring
  · simp only [h4, lt_self_iff_false, ite_true, ite_false, sub_self, abs_zero]; ring
  · simp only [h4, h4.not_gt, h4.ne, ite_true, ite_false, abs_of_neg (sub_neg.mpr h4)]; ring

/-- The variation of the slope is at most the sum of its jumps. -/
theorem stepFn_variation (h : FreePartition B) (v : ℝ × ℝ → ℝ) {k : ℕ} (hm : Monotone t)
    (hlt : ∀ i < k+1, t i < t (i+1)) (h0 : t 0 = 0) (h1 : t (k+1) = 1)
    (hB : ∀ i < k+1, (t i, t (i+1)) ∈ B) : eVariationOn (stepFn B v) (Ioo 0 1) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range k, |v (t (i+1), t (i+1+1)) - v (t i, t (i+1))|) := by
  have hval (i) (hi : i < k+1) {x} (hx : x ∈ Ico (t i) (t (i+1))) :
      stepFn B v x = v (t i, t (i+1)) := stepFn_eq h v (hB i hi) hx
  have hbin (i) (hi : i < k) : eVariationOn (stepFn B v) (Icc (t i) (t (i+1))) ≤
      ENNReal.ofReal |v (t (i+1), t (i+1+1)) - v (t i, t (i+1))| := by
    have hr : stepFn B v (t (i+1)) = v (t (i+1), t (i+1+1)) :=
      hval (i+1) (by omega) ⟨le_rfl, hlt (i+1) (by omega)⟩
    have hl : stepFn B v (t i) = v (t i, t (i+1)) := hval i (by omega) ⟨le_rfl, hlt i (by omega)⟩
    have hle := hlt i (by omega)
    have hmem1 : t i ∈ Icc (t i) (t (i+1)) := ⟨le_rfl, hle.le⟩
    have hmem2 : t (i+1) ∈ Icc (t i) (t (i+1)) := ⟨hle.le, le_rfl⟩
    have hv {x} (hx : x ∈ Icc (t i) (t (i+1))) : stepFn B v x = v (t i, t (i+1)) ∨ x = t (i+1) :=
      hx.2.eq_or_lt.symm.imp (fun h2 => hval i (by omega) ⟨hx.1, h2⟩) id
    rcases le_total (v (t i, t (i+1))) (v (t (i+1), t (i+1+1))) with h2 | h2
    · have hmo : MonotoneOn (stepFn B v) (Icc (t i) (t (i+1))) := fun x hx y hy hxy => by
        rcases hv hx with h3 | h3 <;> rcases hv hy with h4 | h4
        · rw [h3, h4]
        · rw [h3, h4, hr]; exact h2
        · have : y = t (i+1) := le_antisymm hy.2 (h3 ▸ hxy)
          rw [h3, this]
        · rw [h3, h4]
      have h5 := (hmo.eVariationOn_eq hmem1 hmem2).le
      rw [inter_self, hr, hl] at h5
      exact h5.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    · have hmo : AntitoneOn (stepFn B v) (Icc (t i) (t (i+1))) := fun x hx y hy hxy => by
        rcases hv hx with h3 | h3 <;> rcases hv hy with h4 | h4
        · rw [h3, h4]
        · rw [h3, h4, hr]; exact h2
        · have : y = t (i+1) := le_antisymm hy.2 (h3 ▸ hxy)
          rw [h3, this]
        · rw [h3, h4]
      have h5 := ((show MonotoneOn (fun x => -stepFn B v x) _ from hmo.neg).eVariationOn_eq
        hmem1 hmem2).le
      rw [inter_self, hr, hl] at h5
      have h6 : eVariationOn (fun x => -stepFn B v x) (Icc (t i) (t (i+1))) =
          eVariationOn (stepFn B v) (Icc (t i) (t (i+1))) := by
        unfold eVariationOn; simp only [edist_neg_neg]
      rw [h6] at h5
      exact h5.trans (ENNReal.ofReal_le_ofReal (by 
        rw [abs_sub_comm]; exact (le_of_eq (by ring)).trans (le_abs_self _)))
  have hlast : eVariationOn (stepFn B v) (Ico (t k) 1) = 0 := by
    refine eVariationOn.constant_on fun a ha b hb => ?_
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    rw [hval k (by omega) ⟨hx.1, by rw [h1]; exact hx.2⟩,
      hval k (by omega) ⟨hy.1, by rw [h1]; exact hy.2⟩]
  have htk : 0 ≤ t k := h0 ▸ hm (Nat.zero_le k)
  have htk1 : t k < 1 := h1 ▸ hlt k (by omega)
  calc eVariationOn (stepFn B v) (Ioo 0 1)
      ≤ eVariationOn (stepFn B v) (Icc 0 (t k) ∪ Ico (t k) 1) := by
        refine eVariationOn.mono _ fun x hx => ?_
        rcases le_total x (t k) with h2 | h2
        · exact .inl ⟨hx.1.le, h2⟩
        · exact .inr ⟨h2, hx.2⟩
    _ = eVariationOn (stepFn B v) (Icc 0 (t k)) + eVariationOn (stepFn B v) (Ico (t k) 1) :=
        eVariationOn.union _ (x := t k) ⟨⟨htk, le_rfl⟩, fun x hx => hx.2⟩
          ⟨⟨le_rfl, htk1⟩, fun x hx => hx.1⟩
    _ = ∑ i ∈ Finset.range k, eVariationOn (stepFn B v) (Icc (t i) (t (i+1))) := by
        rw [hlast, add_zero, ← h0, eVariationOn.sum' _ hm]
    _ ≤ _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
        exact Finset.sum_le_sum fun i hi => hbin i (Finset.mem_range.mp hi)

/-- ∫ s² - ∫ s dF_n ≤ -ε TV(s) for the string. -/
theorem IsString.upper (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) : (∫ x in (0:ℝ)..1, stepFn B v x * stepFn B v x) -
      (∑ i, peak (stepFn B v) (X i)) / n + ε * (eVariationOn (stepFn B v) (Ioo 0 1)).toReal ≤ 0 := by
  classical
  obtain ⟨m, t, ht, hB, hB'⟩ := h.taut hX hn hε
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, (Nat.sub_add_cancel ht.pos).symm⟩
  have hsum := ht.sum_bins hB hB'
  have hTV := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (stepFn_variation h.part v ht.mono ht.lt ht.zero ht.one hB)
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => abs_nonneg _)] at hTV
  rw [integral_stepFn_sq h.part, sum_peak h hX, hsum, hsum, ← Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Finset.range (k+1), (v (t i, t (i+1)) * (path B v (t (i+1)) - path B v (t i)) -
      v (t i, t (i+1)) * tallMass X B v (t i, t (i+1))) =
      -ε * ∑ i ∈ Finset.range (k+1), v (t i, t (i+1)) * (topR (fun i => v (t i, t (i+1))) (k+1) i +
        topL (fun i => v (t i, t (i+1))) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [tallMass_eq ht hX hB hB' (Finset.mem_range.mp hi)]; ring
  have h2 := sum_tops (fun i => v (t i, t (i+1))) k
  have h3 : ∑ i ∈ Finset.range k, (if v (t (i+1), t (i+1+1)) = v (t i, t (i+1)) then
      v (t i, t (i+1)) + v (t (i+1), t (i+1+1)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h4 => ?_
    rcases ht.turn i (by have := Finset.mem_range.mp hi; omega) with h5 | h5
    · exact absurd h4 h5.1.ne'
    · exact absurd h4 h5.1.ne
  rw [h3, sub_zero] at h2
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left hTV hε]

/-! ### The minimum -/

/-- g with constant continuation from [0,1]. -/
def cont (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max 0 (min 1 x))

theorem cont_eq (hx : x ∈ Icc (0:ℝ) 1) : cont g x = g x := by
  rw [cont, min_eq_right hx.2, max_eq_right hx.1]

theorem cont_bv (hg : BoundedVariationOn g (Icc 0 1)) : BoundedVariationOn (cont g) univ :=
  ne_top_of_le_ne_top hg (eVariationOn.comp_le_of_monotoneOn g (fun x => max 0 (min 1 x))
    (fun x _ y _ hxy => by dsimp only; gcongr) fun x _ =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)

theorem cont_peak (hg : BoundedVariationOn g (Icc 0 1)) (hx : x ∈ Ioo (0:ℝ) 1) :
    peak (cont g) x = peak g x := by
  have h1 := (cont_bv hg).tendsto_leftLim x
  have h2 := (cont_bv hg).tendsto_rightLim x
  have h3 : g.leftLim x = (cont g).leftLim x :=
    leftLim_eq_of_tendsto (h1.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
      exact cont_eq ⟨hy.1.le, hy.2.le.trans hx.2.le⟩))
  have h4 : g.rightLim x = (cont g).rightLim x :=
    rightLim_eq_of_tendsto (h2.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      exact cont_eq ⟨hx.1.le.trans hy.1.le, hy.2.le⟩))
  rw [peak, peak, h3, h4]

theorem bv_memLp (hg : BoundedVariationOn g univ) : MemLp g 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
  hg.memLp

theorem stepFn_memLp (B : Bins) (v : ℝ × ℝ → ℝ) : MemLp (stepFn B v) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
  memLp_finsetSum _ fun e _ => (memLp_const (v e)).indicator measurableSet_Ico.nullMeasurableSet

/-- **The string is the total variation penalized least squares fit.** For every g of bounded
variation J(g) ≥ J(s) + ½ ∫ (g-s)². -/
theorem string_minimizes (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) (hg : BoundedVariationOn g (Icc 0 1)) :
    penalized X ε (stepFn B v) + (1/2) * ∫ x in (0:ℝ)..1, (g x - stepFn B v x) ^ 2 ≤
      penalized X ε g := by
  have hc := cont_bv hg
  have hon (φ : ℝ → ℝ → ℝ) : ∫ x in (0:ℝ)..1, φ x (g x) = ∫ x in (0:ℝ)..1, φ x (cont g x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; simp only [cont_eq hx]
  have hvar : eVariationOn (cont g) (Ioo 0 1) = eVariationOn g (Ioo 0 1) :=
    eVariationOn.congr fun x hx => cont_eq ⟨hx.1.le, hx.2.le⟩
  have h1 := penalty_lower hc h.part h.last h.low h.high hX hn hε
  simp_rw [fun i => cont_peak hg (hX i)] at h1
  rw [hvar] at h1
  have h2 := h.upper hX hn hε
  have h3 : ∫ x in (0:ℝ)..1, (cont g x - stepFn B v x) ^ 2 = (∫ x in (0:ℝ)..1, cont g x ^ 2) -
      2 * (∫ x in (0:ℝ)..1, cont g x * stepFn B v x) + ∫ x in (0:ℝ)..1, stepFn B v x * stepFn B v x := by
    have a1 := bv_memLp hc
    have a2 := stepFn_memLp B v
    simp only [intervalIntegral.integral_of_le zero_le_one]
    have b1 := a1.integrable_sq
    have b2 : Integrable (fun x => 2 * (cont g x * stepFn B v x)) (volume.restrict (Ioc (0:ℝ) 1)) :=
      (a1.integrable_mul a2).const_mul 2
    have b3 : Integrable (fun x => stepFn B v x * stepFn B v x) (volume.restrict (Ioc (0:ℝ) 1)) :=
      a2.integrable_mul a2
    have b4 : Integrable (fun x => cont g x ^ 2 - 2 * (cont g x * stepFn B v x))
        (volume.restrict (Ioc (0:ℝ) 1)) := b1.sub b2
    rw [← integral_const_mul, ← integral_sub b1 b2, ← integral_add b4 b3]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  unfold penalized
  rw [hon fun x y => (y - stepFn B v x)^2, hon fun _ y => y^2, h3]
  simp_rw [fun x => sq (stepFn B v x)]
  linarith

theorem bv_add {p q : ℝ → ℝ} {s : Set ℝ} (hp : BoundedVariationOn p s) (hq : BoundedVariationOn q s) :
    BoundedVariationOn (fun x => p x + q x) s := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp, hq⟩) (iSup_le fun ⟨n, u, hu, us⟩ => ?_)
  calc _ ≤ ∑ i ∈ Finset.range n, (edist (p (u (i+1))) (p (u i)) + edist (q (u (i+1))) (q (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (eVariationOn.sum_le (f := p) (n := n) hu us)
          (eVariationOn.sum_le (f := q) (n := n) hu us)

theorem stepFn_bv (B : Bins) (v : ℝ × ℝ → ℝ) (s : Set ℝ) : BoundedVariationOn (stepFn B v) s := by
  classical
  have h1 (a : ℝ) : BoundedVariationOn ((Ici a).indicator fun _ => (1:ℝ)) s := by
    refine MonotoneOn.boundedVariationOn (C := 1) (fun x _ y _ hxy => ?_) fun x _ => ?_
    · simp only [indicator, mem_Ici]; split_ifs <;> grind
    · simp only [indicator, mem_Ici]; split_ifs <;> simp
  have h2 (e : ℝ × ℝ) : BoundedVariationOn ((Ico e.1 e.2).indicator fun _ => v e) s := by
    rcases le_total e.1 e.2 with h4 | h4
    · have h5 (c a : ℝ) : BoundedVariationOn (fun x => c * (Ici a).indicator (fun _ => (1:ℝ)) x) s :=
        (MonotoneOn.boundedVariationOn (f := fun _ => c) (C := |c|) (fun _ _ _ _ _ => le_rfl)
          fun _ _ => le_rfl).mul (h1 a)
      convert bv_add (h5 (v e) e.1) (h5 (-v e) e.2) using 1
      funext x
      simp only [indicator, mem_Ici, mem_Ico]
      split_ifs <;> grind
    · rw [Ico_eq_empty (not_lt.mpr h4)]; simp [BoundedVariationOn, eVariationOn]
  unfold stepFn
  induction B using Finset.induction_on with
  | empty => simp [BoundedVariationOn, eVariationOn]
  | insert e B he ih => simp_rw [Finset.sum_insert he]; exact bv_add (h2 e) ih

/-! ### Uniqueness -/

/-- A vertex of one string is a vertex of the other. -/
theorem vertex_transfer (h : IsString X ε B v) (h' : FreePartition C)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, path B v x = path C u x) {e : ℝ × ℝ} (he : e ∈ B) :
    ∃ d ∈ C, d.1 = e.1 := by
  have h0 := h.part.proper e he
  obtain ⟨d, hd, hx⟩ := h'.covers e.1 ⟨h0.1, h0.2.1.trans_le h0.2.2⟩
  have hd0 := h'.proper d hd
  rcases hx.1.eq_or_lt with h1 | h1
  · exact ⟨d, hd, h1⟩
  exfalso
  obtain ⟨c, hc, hce⟩ : ∃ c ∈ B, c.2 = e.1 := by
    obtain ⟨m, t, -, -, -, h5, -, h7, h8⟩ := exists_knots h.part
    obtain ⟨i, hi, rfl⟩ := h8 e he
    rcases Nat.eq_zero_or_pos i with rfl | h9
    · simp only [h5] at h1; linarith [hd0.1]
    · exact ⟨_, h7 (i-1) (by omega), by simp only [Nat.sub_add_cancel h9]⟩
  have hc0 := h.part.proper c hc
  -- compare the slopes on both sides
  have h2 : v e = u d := by
    let z := min e.2 d.2
    have hz : e.1 < z := lt_min h0.2.1 hx.2
    have a1 := path_bin h.part v he (x := z) ⟨hz.le, min_le_left _ _⟩
    have a2 := path_bin h' u hd (x := z) ⟨hx.1.trans hz.le, min_le_right _ _⟩
    have a3 := path_bin h' u hd (x := e.1) ⟨hx.1, hx.2.le⟩
    have a4 := hp z ⟨h0.1.trans hz.le, (min_le_left _ _).trans h0.2.2⟩
    have a5 := hp e.1 ⟨h0.1, h0.2.1.le.trans h0.2.2⟩
    refine mul_right_cancel₀ (sub_pos.mpr hz).ne' ?_
    linarith
  have h3 : v c = u d := by
    let y := max c.1 d.1
    have hy : y < e.1 := max_lt (hce ▸ hc0.2.1) h1
    have a1 := path_bin h.part v hc (x := y) ⟨le_max_left _ _, by rw [hce]; exact hy.le⟩
    have a2 := path_bin h' u hd (x := y) ⟨le_max_right _ _, hy.le.trans hx.2.le⟩
    have a3 := path_bin h' u hd (x := e.1) ⟨hx.1, hx.2.le⟩
    have a6 := path_bin h.part v hc (x := e.1) ⟨hce ▸ hc0.2.1.le, hce.ge⟩
    have a4 := hp y ⟨hc0.1.trans (le_max_left _ _), hy.le.trans (h0.2.1.le.trans h0.2.2)⟩
    have a5 := hp e.1 ⟨h0.1, h0.2.1.le.trans h0.2.2⟩
    refine mul_right_cancel₀ (sub_pos.mpr hy).ne' ?_
    linarith
  rcases h.turn c hc e he hce with h4 | h4 <;> linarith [h4.1]

theorem bins_subset (h : IsString X ε B v) (h' : IsString X ε C u)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, path B v x = path C u x) {e : ℝ × ℝ} (he : e ∈ B) :
    e ∈ C ∧ v e = u e := by
  have h0 := h.part.proper e he
  obtain ⟨d, hd, hde⟩ := vertex_transfer h h'.part hp he
  have hd0 := h'.part.proper d hd
  have h2 : d.2 = e.2 := by
    rcases lt_trichotomy d.2 e.2 with h1 | h1 | h1
    · obtain ⟨g, hg, hgd⟩ := h'.part.next hd (h1.trans_le h0.2.2)
      obtain ⟨c, hc, hcg⟩ := vertex_transfer h' h.part (fun x hx => (hp x hx).symm) hg
      have := (h.part.proper c hc).2.1
      rcases h.part.sep c hc e he with rfl | h3 | h3 <;> linarith [hd0.2.1]
    · exact h1
    · obtain ⟨g, hg, hge⟩ := h.part.next he (h1.trans_le hd0.2.2)
      obtain ⟨c, hc, hcg⟩ := vertex_transfer h h'.part hp hg
      have := (h'.part.proper c hc).2.1
      rcases h'.part.sep c hc d hd with rfl | h3 | h3 <;> linarith [h0.2.1]
  have hed : d = e := Prod.ext hde h2
  subst hed
  refine ⟨hd, ?_⟩
  have a1 := path_bin h.part v he (x := d.2) ⟨h0.2.1.le, le_rfl⟩
  have a2 := path_bin h'.part u hd (x := d.2) ⟨h0.2.1.le, le_rfl⟩
  have a4 := hp d.1 ⟨h0.1, h0.2.1.le.trans h0.2.2⟩
  have a5 := hp d.2 ⟨h0.1.trans h0.2.1.le, h0.2.2⟩
  refine mul_right_cancel₀ (sub_pos.mpr h0.2.1).ne' ?_
  linarith

/-- **There is only one string**: the bins and the slopes are determined by the sample. -/
theorem string_unique (h : IsString X ε B v) (h' : IsString X ε C u)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hε : 0 ≤ ε) :
    path B v = path C u ∧ B = C ∧ ∀ e ∈ B, v e = u e := by
  have h1 := string_minimizes h hX hn hε (stepFn_bv C u _)
  have h2 := string_minimizes h' hX hn hε (stepFn_bv B v _)
  have h3 : ∫ x in (0:ℝ)..1, (stepFn C u x - stepFn B v x) ^ 2 =
      ∫ x in (0:ℝ)..1, (stepFn B v x - stepFn C u x) ^ 2 := by
    congr 1; funext x; ring
  have h4 : ∫ x in Ioc (0:ℝ) 1, (stepFn B v x - stepFn C u x) ^ 2 = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine le_antisymm (by linarith) (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (show Integrable (fun x => (stepFn B v x - stepFn C u x) ^ 2) (volume.restrict (Ioc (0:ℝ) 1))
      from ((stepFn_memLp B v).sub (stepFn_memLp C u)).integrable_sq)] at h4
  have hp : ∀ x ∈ Icc (0:ℝ) 1, path B v x = path C u x := fun x hx => by
    unfold path
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h4] with y hy hy1
    have := hy ⟨hy1.1, hy1.2.trans hx.2⟩
    simp only [Pi.zero_apply] at this
    linarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]
  have h5 : B = C := Finset.Subset.antisymm (fun e he => (bins_subset h h' hp he).1)
    fun e he => (bins_subset h' h (fun x hx => (hp x hx).symm) he).1
  have h6 : ∀ e ∈ B, v e = u e := fun e he => (bins_subset h h' hp he).2
  refine ⟨?_, h5, h6⟩
  subst h5
  have : stepFn B v = stepFn B u := by
    funext x; exact Finset.sum_congr rfl fun e he => by rw [h6 e he]
  funext x; rw [path, path, this]

end OracleCount.TautString
