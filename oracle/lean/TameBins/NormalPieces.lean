module

public import TameBins.NormalInterface
public import TameBins.LinksExist
public import CountClt.IntervalMeas
import CountClt.EnvelopeCurve
import Mathlib.Tactic

/-!
# Windows and flat intervals

The counts of the problems on windows and on flat intervals are measurable functions of the data
there, between zero and the size of the sample (`IsWindow.facts`, `IsFlat.facts`). A flat interval
is a bounded open interval, and the problem on it is that for a constant. Windows and flat intervals
are disjoint (`IsWindow.disjoint_flat`), and the windows lie in the set `f' ≠ 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount (Batch Bins draw)
open OracleCount.CLT
open OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {D J J' : Set ℝ} {a b u w c : ℝ} {n : ℕ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The problem on [a,b) depends on f in (a,b) only, up to a null set. -/
theorem winCounts_congr (h : ∀ᵐ x, x ∈ Ioo a b → f x = g x) (n : ℕ) (b' : Batch) :
    winCounts f n a b b' = winCounts g n a b b' := by
  have h1 {P : Bins} (hP : PartOn a b P) :
      winCost f n b' P = winCost g n b' P := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h1, h2, h3⟩ := hP.proper e he
    unfold binCost
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h4 : ∀ᵐ x : ℝ, x ≠ e.2 := by simp [ae_iff, measure_singleton]
    filter_upwards [h, h4] with x hx hne hxe
    rw [uIoc_of_le h2.le] at hxe
    rw [hx ⟨h1.trans_lt hxe.1, (lt_of_le_of_ne hxe.2 hne).trans_le h3⟩]
  ext m
  refine forall₂_congr fun ε _ => exists_congr fun P => and_congr_right fun hP =>
    and_congr_left fun _ => forall₂_congr fun Q hQ => ?_
  rw [h1 hP, h1 hQ]

theorem win_congr (hw : IsWin win) (h : ∀ᵐ x, x ∈ Ioo a b → f x = g x) (n : ℕ) :
    win f n a b = win g n a b := by
  funext b'
  rcases hw with rfl | rfl <;> simp only [winLo, winHi, winCounts_congr h n b']

/-- What is used of a count: it is a function of the data in `S`, between zero and their number. -/
structure Local (T : ℕ → Batch → ℝ) (S : Set ℝ) : Prop where
  meas : ∀ n, 0 < n → Measurable[countField S] (T n)
  nonneg : ∀ n, 0 < n → ∀ b', 0 ≤ T n b'
  le : ∀ n, 0 < n → ∀ b', T n b' ≤ b'.1

theorem win_local (hw : IsWin win) (hab : a < b) (hg : Continuous g)
    (h : ∀ᵐ x, x ∈ Ioo a b → f x = g x) : Local (fun n => win f n a b) (Ico a b) := by
  simp only [win_congr hw h]
  exact ⟨fun n hn => hw.measurable hg hn hab, fun n hn b' => (hw.range hg hn hab b').1,
    fun n hn b' => (hw.range hg hn hab b').2.trans (by exact_mod_cast countIn_le _ b')⟩

/-! ### Windows -/

theorem IsWindow.sub (h : IsWindow f u w) : ∃ ρ : ℝ, 0 < ρ ∧ Icc u w ⊆ Ioo (u-ρ) (w+ρ) ∧
    ContDiffOn ℝ 2 f (Ioo (u-ρ) (w+ρ)) ∧ ∀ x ∈ Ioo (u-ρ) (w+ρ), 0 < f x ∧ deriv f x ≠ 0 := by
  obtain ⟨ρ, h1, h2, h3⟩ := h.room
  exact ⟨ρ, h1, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, h2, h3⟩

theorem IsWindow.exists_cont (h : IsWindow f u w) :
    ∃ g, Continuous g ∧ ∀ x ∈ Icc u w, f x = g x := by
  obtain ⟨ρ, -, h1, h2, -⟩ := h.sub
  have h3 : ContinuousOn f (Icc u w) := h2.continuousOn.mono h1
  refine ⟨IccExtend h.lt.le (domRestrict (Icc u w) f), ?_, fun x hx => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp h3).Icc_extend'
  · rw [IccExtend_of_mem h.lt.le _ hx]; rfl

/-- The count of a window. -/
theorem IsWindow.facts (h : IsWindow f u w) (hw : IsWin win) :
    Local (fun n => win f n u w) (Ico u w) := by
  obtain ⟨g, hg, h1⟩ := h.exists_cont
  exact win_local hw h.lt hg (ae_of_all _ fun x hx => h1 x ⟨hx.1.le, hx.2.le⟩)

theorem IsWindow.slope (h : IsWindow f u w) : Ico u w ⊆ {x | deriv f x ≠ 0} := by
  obtain ⟨ρ, -, h1, -, h3⟩ := h.sub
  exact fun x hx => (h3 x (h1 (Ico_subset_Icc_self hx))).2

/-- Disjoint windows carry at most the probability of `f' ≠ 0`. -/
theorem windows_mass (hf : Density f) {M : ℕ} {u w : Fin M → ℝ} (h : ∀ i, IsWindow f (u i) (w i))
    (hd : Pairwise (fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j)))) :
    ∑ i, (law f).real (Ico (u i) (w i)) ≤ slopeMass f := by
  have := hf.prob
  rw [← measureReal_biUnion_finset (fun i _ j _ hij => hd hij) fun i _ => measurableSet_Ico]
  exact measureReal_mono (iUnion₂_subset fun i _ => (h i).slope)

/-! ### Flat intervals -/

/-- A flat interval is a bounded open interval on which f is a constant. -/
theorem IsFlat.shape (hf : Density f) (h : IsFlat f J) : ∃ c : ℝ, 0 < c ∧ sInf J < sSup J ∧
    J = Ioo (sInf J) (sSup J) ∧ ∀ᵐ x, x ∈ J → f x = c := by
  obtain ⟨c, hc, h1⟩ := h.const
  have hae : ∀ᵐ x, x ∈ J → f x = c := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (h1.measure_zero volume)
    simpa using hx
  have hb {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) : y - x ≤ 1/c := by
    have h2 : ∫ z in x..y, f z = c*(y-x) := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
      · simp [mul_comm]
      · filter_upwards [hae] with z hz hzx
        rw [uIoc_of_le hxy] at hzx
        exact hz (h.interval.out hx hy ⟨hzx.1.le, hzx.2⟩)
    have h3 : ∫ z in x..y, f z ≤ 1 := by
      rw [intervalIntegral.integral_of_le hxy, ← hf.total]
      exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    rw [le_div_iff₀ hc]; linarith
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  have hlo : BddBelow J := ⟨x₀ - 1/c, fun y hy => by
    rcases le_total y x₀ with h2 | h2
    · linarith [hb hy hx₀ h2]
    · have : 0 < 1/c := by positivity
      linarith⟩
  have hhi : BddAbove J := ⟨x₀ + 1/c, fun y hy => by
    rcases le_total x₀ y with h2 | h2
    · linarith [hb hx₀ hy h2]
    · have : 0 < 1/c := by positivity
      linarith⟩
  have hJ : J = Ioo (sInf J) (sSup J) := by
    refine Subset.antisymm (fun x hx => ?_)
      (IsConnected.Ioo_csInf_csSup_subset ⟨h.nonempty, h.interval.isPreconnected⟩ hlo hhi)
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.mp h.isOpen x hx
    have h3 : x - δ/2 ∈ J := h2 (by rw [Metric.mem_ball, Real.dist_eq]; ring_nf
                                    rw [abs_of_neg (by linarith)]; linarith)
    have h4 : x + δ/2 ∈ J := h2 (by rw [Metric.mem_ball, Real.dist_eq]; ring_nf
                                    rw [abs_of_pos (by linarith)]; linarith)
    exact ⟨by linarith [csInf_le hlo h3], by linarith [le_csSup hhi h4]⟩
  rw [hJ] at hx₀
  exact ⟨c, hc, hx₀.1.trans hx₀.2, hJ, hae⟩

/-- The count of a flat interval. -/
theorem IsFlat.facts (hf : Density f) (h : IsFlat f J) (hw : IsWin win) :
    Local (onFlat win f J) (Ico (sInf J) (sSup J)) := by
  obtain ⟨c, -, h1, h2, h3⟩ := h.shape hf
  exact win_local hw h1 (continuous_const (y := c)) (by rwa [← h2])

/-- **For a constant, one bin is best**, so the least count is at most 1. -/
theorem winLo_const (hn : 0 < n) (hab : a < b) (c : ℝ) (b' : Batch) :
    winLo (fun _ => c) n a b b' ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hP := PartOn.single hab
  have key (Q : Bins) (hQ : PartOn a b Q) :
      winCost (fun _ => c) n b' {(a,b)} ≤ winCost (fun _ => c) n b' Q := by
    have h0 := sub_pos.mpr hab
    set y : ℝ := c - cnt b' a b/(n*(b-a)) with hy
    have h1 : ∑ e ∈ Q, ((cnt b' a e.2 : ℝ) - cnt b' a e.1) = cnt b' a b - cnt b' a a :=
      partOn_telescope (fun t => (cnt b' a t : ℝ)) hQ hab.le
    have h2 : ∑ e ∈ Q, (e.2 - e.1) = b - a := partOn_telescope (fun t => t) hQ hab.le
    have h3 : cnt b' a a = 0 := by simp [cnt, OracleCount.countIn]
    have h4 : winCost (fun _ => c) n b' {(a,b)} = n*(2*y*(c*(b-a) - cnt b' a b/n) - y^2*(b-a)) := by
      have e : (cnt b' a b : ℝ)/n = (c-y)*(b-a) := by rw [hy]; field_simp; ring
      simp only [winCost, Finset.sum_singleton, binCost, intervalIntegral.integral_const,
        smul_eq_mul, ← hy, e]
      ring
    rw [h4]
    have h5 : ∑ e ∈ Q, n*(2*y*(c*(e.2-e.1) - ((cnt b' a e.2 : ℝ) - cnt b' a e.1)/n) -
        y^2*(e.2-e.1)) = n*(2*y*(c*(b-a) - cnt b' a b/n) - y^2*(b-a)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, h1, h2, h3]
      simp
    rw [← h5]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨g1, g2, -⟩ := hQ.proper e he
    have g3 := sub_pos.mpr g2
    have g4 : (cnt b' a e.2 : ℝ) = cnt b' a e.1 + cnt b' e.1 e.2 := by
      exact_mod_cast cnt_add g1 g2.le
    simp only [binCost, intervalIntegral.integral_const, smul_eq_mul, g4, add_sub_cancel_left]
    refine mul_le_mul_of_nonneg_left ?_ hn'.le
    set z : ℝ := c - cnt b' e.1 e.2/(n*(e.2-e.1)) with hz
    have e' : (cnt b' e.1 e.2 : ℝ)/n = (c-z)*(e.2-e.1) := by rw [hz]; field_simp; ring
    rw [e']
    nlinarith [mul_nonneg g3.le (sq_nonneg (z-y))]
  have h : (occ b' {(a,b)}).card ∈ winCounts (fun _ => c) n a b b' := fun ε hε =>
    ⟨_, hP, fun Q hQ => (key Q hQ).trans (by linarith), rfl⟩
  have h1 : (occ b' {(a,b)}).card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
  rw [winLo]; exact_mod_cast (Nat.sInf_le h).trans h1

/-- The least count of a flat interval is at most 1. -/
theorem IsFlat.least (hf : Density f) (h : IsFlat f J) (hn : 0 < n) (b' : Batch) :
    onFlat winLo f J n b' ≤ 1 := by
  obtain ⟨c, -, h1, h2, h3⟩ := h.shape hf
  rw [onFlat, win_congr (g := fun _ => c) (Or.inl rfl) (by rwa [← h2])]
  exact winLo_const hn h1 c b'

theorem flats_disjoint {K : ℕ} {J : Fin K → Set ℝ} (h : Flats f J) :
    Pairwise fun i j => Disjoint (J i) (J j) := by
  intro i j hij
  by_contra hd
  obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp hd
  obtain ⟨c, hc, h1⟩ := (h.flat i).const
  have hS : IsFlat f (J i ∩ J j) := ⟨(h.flat i).isOpen.inter (h.flat j).isOpen, ⟨x, hx⟩,
    (h.flat i).interval.inter (h.flat j).interval, c, hc,
    h1.subset fun y hy => ⟨hy.1.1, hy.2⟩⟩
  obtain ⟨k, -, hk⟩ := h.all _ hS
  exact hij ((hk i inter_subset_left).trans (hk j inter_subset_right).symm)

/-- A window does not meet the closure of a flat interval. -/
theorem IsWindow.disjoint_flat (h : IsWindow f u w) (hf : Density f) (hJ : IsFlat f J) :
    Disjoint (Ico u w) (Ico (sInf J) (sSup J)) := by
  obtain ⟨c, -, h1, h2, -⟩ := hJ.shape hf
  obtain ⟨c', -, h3⟩ := hJ.const
  obtain ⟨ρ, hρ, h4, -, h5⟩ := h.sub
  rw [disjoint_left]
  intro x hx hx'
  have hx4 := h4 (Ico_subset_Icc_self hx)
  -- an open interval in both
  let p := x
  let q := min (w+ρ) (sSup J)
  have hpq : p < q := lt_min hx4.2 hx'.2
  have hsub : Ioo p q ⊆ Ioo (u-ρ) (w+ρ) ∩ J := fun y hy => by
    refine ⟨⟨hx4.1.trans hy.1, hy.2.trans_le (min_le_left _ _)⟩, ?_⟩
    rw [h2]
    exact ⟨hx'.1.trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩
  obtain ⟨y, hy, hyn⟩ := (Ioo_infinite hpq).exists_notMem_finite h3
  have h6 : ∀ᶠ z in 𝓝 y, f z = c' := by
    have h7 : (Ioo p q \ {x ∈ J | f x ≠ c'}) ∈ 𝓝 y :=
      (isOpen_Ioo.sdiff h3.isClosed).mem_nhds ⟨hy, hyn⟩
    filter_upwards [h7] with z hz
    by_contra hne
    exact hz.2 ⟨(hsub hz.1).2, hne⟩
  refine (h5 y (hsub hy).1).2 ?_
  have h8 : f =ᶠ[𝓝 y] fun _ => c' := h6
  rw [h8.deriv_eq]; simp

end TameBins
