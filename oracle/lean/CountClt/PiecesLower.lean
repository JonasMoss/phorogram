module

public import CountClt.PiecesCrit
public import CountClt.PiecesNormal
public import CountClt.VarianceLower
import CountClt.PiecesCutter
import CountClt.PiecesDefect
import CountClt.PiecesFill
import CountClt.LimitZoom
import CountClt.WaveOuter
import CountClt.Covariance
import CountClt.Envelope
import Mathlib.Tactic

/-! # The lower bound for the variance for densities with critical points

Lemma 8 of `oracle/notes/clt-class-lean.md`. [0,1] is cut into J short pieces with nodes outside of
the set Z of critical points (`exists_nodes`). The defects at the nodes are small
(`KinkedAt.small`). The mean count on [0,1) has the order n^{2/3} (`Bumpy.mean_lower`). At most |Z|
pieces meet Z, and their mean count is a small part of the whole. So one piece without critical
points has a mean count of order n^{2/3} (`Bumpy.exists_part`). It may depend on n. On this piece
the density is equal to a density with kinks, and the waves on the piece give the lower bound for
the variance (`variance_lower_part`). The data outside of the piece are independent, and the two
defects at its ends are small (`variance_of_part`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f G : ℝ → ℝ} {n J : ℕ} {u v x y z ϑ κ Λ : ℝ} {Z : Finset ℝ} {U : Set ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### Tools -/

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le {ι : Type*} (s : Finset ι) {g : ι → ℝ} (h : ∀ i ∈ s, 0 < g i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, c ≤ g i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  · obtain ⟨i, hi, h1⟩ := s.exists_min_image g hs
    exact ⟨g i, h i hi, h1⟩

/-- A power of log n is small against a power of n. -/
theorem log_pow_le (k : ℕ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ k ≤ ε*(n:ℝ)^s := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).comp_tendsto
    tendsto_natCast_atTop_atTop).bound hε
  filter_upwards [h, eventually_ge_atTop 1] with n h hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ Real.log n := Real.log_nonneg hn1
  simp only [Function.comp, Real.rpow_natCast] at h
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h

theorem Bumpy.regular (h : Bumpy f) (hf : Continuous f) : Regular f where
  cont := hf
  h1 := h.h1
  pos := h.pos
  lip := by obtain ⟨S, -, h1⟩ := h.lip; exact ⟨S, h1⟩

/-- **The lower bound on a part**, for densities with kinks. -/
theorem variance_lower_part (hG : Kinked G) (hc : Continuous G) {c₀ : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (hc₀ : 0 < c₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ win, IsWin win → c₀*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win G n u v → ∀ β : ℝ,
        c*n ≤ Var[fun w => win G n u v w - β*(cnt w u v : ℝ); poissonSample (densLaw G) n] :=
  variance_lower_part_reg (hG.regular hc) (hG.hasCutter hc) hu huv hv hc₀

/-! ### Small defects -/

/-- **The defect at a point inside of U is small.** -/
theorem KinkedAt.small (hK : KinkedAt f κ Λ U) (hr : Regular f) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) {δ : ℝ}
    (hδ : 0 < δ) (hU : Icc (y-δ) (y+δ) ⊆ U) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1) :
    SmallDefect f x y z := by
  obtain ⟨lo, hi, S, hB⟩ := exists_bounds hr.cont hr.pos hr.lip
  have hhi : 0 < hi := hB.lo_pos.trans_le ((hB.low 0 (by simp)).trans (hB.high 0 (by simp)))
  obtain ⟨C, hC⟩ := outer_defect (S := S) hB.lo_pos hhi hκ hΛ
  intro ε hε
  obtain ⟨r, hr0, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ y-x ∧ r ≤ z-y :=
    ⟨min δ (min (y-x) (z-y)), lt_min hδ (lt_min (sub_pos.mpr hxy) (sub_pos.mpr hyz)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, log_pow_le 4 (s := 1/3) (by norm_num) hr0,
    log_pow_le 16 (s := 1/6) (by norm_num) (ε := ε/(|C|+1)) (by positivity),
    hT.eventually_ge_atTop (1/(z-x)), eventually_gt_atTop 0] with n hC h1 h2 h3 hn win hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have h4 : Real.log n ^ 4/(n:ℝ)^(1/3:ℝ) ≤ r := by rwa [div_le_iff₀ hT0]
  have hl : 0 ≤ Real.log n ^ 4/(n:ℝ)^(1/3:ℝ) := by positivity
  rw [div_le_iff₀ (by linarith)] at h3
  obtain ⟨d1, d2⟩ := hC f U hB hr.cont hr.h1 hK x y y z _ _ rfl rfl hx le_rfl hz h3
    (.inr ⟨by linarith, fun t ht => hU ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (.inr ⟨by linarith, fun t ht => hU ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩) win hw
  refine ⟨d1, ?_⟩
  have e1 : √(n:ℝ) = ((n:ℝ)^(1/6:ℝ))^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e2 : (n:ℝ)^(1/3:ℝ) = ((n:ℝ)^(1/6:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e4 : (n:ℝ)^2 = ((n:ℝ)^(1/6:ℝ))^12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have d3 : ∫ w, cutDefect win f n x y z w ^ 4 ∂poissonSample (densLaw f) n ≤
      C*(((n:ℝ)^(1/3:ℝ))^2*(y-y) + Real.log n ^ 4*(n:ℝ)^(1/3:ℝ))^4 := d2
  have hs : 0 < (n:ℝ)^(1/6:ℝ) := Real.rpow_pos_of_pos hn' _
  rw [e2] at d3
  rw [e1, e4]
  set s := (n:ℝ)^(1/6:ℝ)
  set l := Real.log n
  have hl0 : 0 ≤ l^16 := by positivity
  calc _ ≤ s^3*(C*((s^2)^2*(y-y) + l^4*s^2)^4) := by gcongr
    _ = C*(l^16*s^11) := by ring
    _ ≤ (|C|+1)*(l^16*s^11) := by gcongr; linarith [le_abs_self C]
    _ ≤ (|C|+1)*((ε/(|C|+1)*s)*s^11) := by gcongr
    _ = _ := by field_simp

/-- The defects at all points outside of Z are small. -/
theorem small_off (hr : Regular f)
    (hK : ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ))
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1) (hy : y ∉ Z) : SmallDefect f x y z := by
  obtain ⟨ϑ, hϑ, h⟩ := exists_off hy
  obtain ⟨κ, Λ, hκ, hΛ, hK⟩ := hK (ϑ/2) (by positivity)
  refine hK.small hr hκ hΛ (δ := ϑ/2) (by positivity) (fun t ht p hp => ?_) hx hxy hyz hz
  have h1 := h p hp
  have h2 : |y - p| ≤ |y - t| + |t - p| := abs_sub_le _ _ _
  have h3 : |y - t| ≤ ϑ/2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  linarith

/-- **The mean count on [0,1) has at least the order n^{2/3}.** -/
theorem Bumpy.mean_lower (h : Bumpy f) (hf : Continuous f) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → c*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n 0 1 := by
  have hr := h.regular hf
  obtain ⟨Z, -, hK⟩ := h.crit
  obtain ⟨q₁, q₂, h0, h12, h1, z1, z2, m1, m2, m3⟩ := exists_quarters hr Z
  exact mean_lower_cuts hr.h1 hf h.not_one h0 h12 h1 m1 m2 m3
    (small_off hr hK le_rfl h0 (h12.trans h1) le_rfl z1) (small_off hr hK h0.le h12 h1 le_rfl z2)

/-- The mean count of an interval is at most of the order of its length times n^{2/3}. -/
theorem mean_upper (hr : Regular f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ x z, 0 ≤ x → z ≤ 1 →
    1 ≤ (n:ℝ)^(1/3:ℝ)*(z-x) → ∀ win, IsWin win →
      segMean win f n x z ≤ M*(z-x)*((n:ℝ)^(1/3:ℝ))^2 := by
  have := hr.h1.prob
  obtain ⟨M, hM⟩ := envelope hr.cont hr.h1 hr.pos hr.lip one_pos
  refine ⟨|M 1|, abs_nonneg _, ?_⟩
  filter_upwards [hM, eventually_gt_atTop 0] with n hM hn x z hx hz hxz win hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have h0 : 0 < z-x := pos_of_mul_pos_right (one_pos.trans_le hxz) hT0.le
  have h1 : 1*(n:ℝ)^(-(1/3):ℝ) ≤ z-x := by
    rw [one_mul, Real.rpow_neg hn'.le, inv_le_iff_one_le_mul₀ hT0, mul_comm]; exact hxz
  obtain ⟨Y, y1, y2⟩ := hM x z hx hz h1
  have y3 := y1.int 1
  have y4 := y1.le 1
  simp only [pow_one] at y3 y4
  calc segMean win f n x z ≤ ∫ w, Y w ∂poissonSample (densLaw f) n := by
        refine integral_mono_ae (seg_int hw hr.cont hn x z _ _) y3 ?_
        filter_upwards [y2] with w hy
        rw [seg_pos (sub_pos.mp h0)]
        exact hy x z le_rfl le_rfl h1 win hw
    _ ≤ M 1*((n:ℝ)^(2/3:ℝ)*(z-x)) := y4
    _ ≤ |M 1| * ((n:ℝ)^(2/3:ℝ)*(z-x)) := by gcongr; exact le_abs_self _
    _ = _ := by rw [e2]; ring

/-! ### The pieces -/

/-- J pieces of [0,1] of length at most 2/J. The inner nodes are not in Z. -/
structure Nodes (Z : Finset ℝ) (J : ℕ) (x : ℕ → ℝ) : Prop where
  zero : x 0 = 0
  one : x J = 1
  lt : ∀ j < J, x j < x (j+1)
  short : ∀ j < J, x (j+1) - x j ≤ 2/J
  out : ∀ j, 0 < j → j < J → x j ∉ Z

theorem exists_nodes (Z : Finset ℝ) (hJ : 0 < J) : ∃ x, Nodes Z J x := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have h1 (j : ℕ) : ∃ y ∈ Ioo ((j:ℝ)/J) ((j+1/2)/J), y ∉ Z :=
    (Ioo_infinite (by gcongr; linarith)).exists_notMem_finset Z
  choose r r1 r2 using h1
  let x (j : ℕ) : ℝ := if j = 0 then 0 else if J ≤ j then 1 else r j
  have low (j : ℕ) (hj : j ≤ J) : (j:ℝ)/J ≤ x j := by
    simp only [x]
    split_ifs with h1 h2
    · simp [h1]
    · rw [div_le_one hJ']; exact_mod_cast hj
    · exact (r1 j).1.le
  have high (j : ℕ) (hj : j ≤ J) : x j ≤ (j+1/2)/J := by
    simp only [x]
    split_ifs with h1 h2
    · positivity
    · rw [le_div_iff₀ hJ']
      have : (J:ℝ) ≤ j := by exact_mod_cast h2
      linarith
    · exact (r1 j).2.le
  refine ⟨x, by simp [x], ?_, fun j hj => ?_, fun j hj => ?_, fun j h0 hj => ?_⟩
  · simp [x, hJ.ne']
  · refine (high j hj.le).trans_lt (lt_of_lt_of_le ?_ (low (j+1) hj))
    gcongr; push_cast; linarith
  · have h2 := high (j+1) hj
    have h3 := low j hj.le
    calc x (j+1) - x j ≤ ((j+1:ℕ)+1/2)/J - (j:ℝ)/J := by linarith
      _ = (3/2)/J := by push_cast; ring
      _ ≤ _ := by gcongr; norm_num
  · simp only [x, ite_eq_right h0.ne', ite_eq_right hj.not_ge]; exact r2 j

namespace Nodes
variable {x : ℕ → ℝ}

theorem mono (h : Nodes Z J x) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.lt j (by omega)).le

theorem mem (h : Nodes Z J x) {j : ℕ} (hj : j ≤ J) : x j ∈ Icc (0:ℝ) 1 :=
  ⟨h.zero ▸ h.mono (Nat.zero_le j) hj, h.one ▸ h.mono hj le_rfl⟩

/-- At most |Z| pieces meet Z. -/
theorem card_bad (h : Nodes Z J x) :
    ((Finset.range J).filter fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1))).card ≤ Z.card := by
  have h1 : ∀ j ∈ (Finset.range J).filter fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)),
      ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)) := fun j hj => (Finset.mem_filter.mp hj).2
  choose! g g1 g2 using h1
  refine Finset.card_le_card_of_injOn g (fun j hj => g1 j hj) fun i hi j hj hij => ?_
  have key {i j : ℕ} (hi : i ∈ (Finset.range J).filter fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)))
      (hj : j ∈ (Finset.range J).filter fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)))
      (hij : g i = g j) : ¬ i < j := by
    intro hlt
    have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have a1 := (g2 i hi).2
    have a2 := (g2 j hj).1
    have a3 := h.mono (show i+1 ≤ j from hlt) hj1.le
    rw [hij] at a1
    exact h.out j (by omega) hj1 (le_antisymm a2 (a1.trans a3) ▸ g1 j hj)
  exact le_antisymm (not_lt.mp (key hj hi hij.symm)) (not_lt.mp (key hi hj hij))

/-- **The mean count is the sum of the mean counts of the pieces**, up to a small term. -/
theorem mean_sum (h : Nodes Z J x) (hr : Regular f)
    (hK : ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → segMean win f n 0 1 ≤
      (∑ j ∈ Finset.range J, segMean win f n (x j) (x (j+1))) + J*(ε*((n:ℝ)^(1/3:ℝ))^2) := by
  have := hr.h1.prob
  have h1 : ∀ j ∈ Finset.range J, ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      |segMean win f n 0 (x (j+1)) - segMean win f n 0 (x j) - segMean win f n (x j) (x (j+1))| ≤
        ε*((n:ℝ)^(1/3:ℝ))^2 := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    refine SmallDefect.mean ?_ hr.cont hε
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact .of_end (.inl h.zero.symm)
    · refine small_off hr hK le_rfl ?_ (h.lt j hj) (h.mem hj).2 (h.out j h0 hj)
      rw [← h.zero]
      exact (h.lt 0 (by omega)).trans_le (h.mono h0 hj.le)
  filter_upwards [(eventually_all_finset _).mpr h1] with n h1 win hw
  have h2 : ∀ k ≤ J, segMean win f n 0 (x k) ≤
      (∑ j ∈ Finset.range k, segMean win f n (x j) (x (j+1))) + k*(ε*((n:ℝ)^(1/3:ℝ))^2) := by
    intro k
    induction k with
    | zero => intro _; simp [h.zero, segMean, seg_self le_rfl]
    | succ k ih =>
      intro hk
      have h3 := (abs_le.mp (h1 k (Finset.mem_range.mpr hk) win hw)).2
      rw [Finset.sum_range_succ]
      push_cast
      linarith [ih (by omega)]
  have h3 := h2 J le_rfl
  rwa [h.one] at h3

end Nodes

/-- **A piece without critical points that has a large mean count.** The piece may depend on n. -/
theorem Bumpy.exists_part (h : Bumpy f) (hf : Continuous f)
    (hK : ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)) :
    ∃ (J : ℕ) (x : ℕ → ℝ) (c : ℝ), Nodes Z J x ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      ∃ j < J, (∀ p ∈ Z, p ∉ Icc (x j) (x (j+1))) ∧
        c*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n (x j) (x (j+1)) := by
  have hr := h.regular hf
  obtain ⟨c₀, hc₀, hlow⟩ := h.mean_lower hf
  obtain ⟨M, hM0, hM⟩ := mean_upper hr
  obtain ⟨J, hJ⟩ := exists_nat_gt (8*(Z.card*M)/c₀)
  have hJ' : (0:ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  have hJ0 : 0 < J := by exact_mod_cast hJ'
  obtain ⟨x, hx⟩ := exists_nodes Z hJ0
  refine ⟨J, x, c₀/(4*J), hx, by positivity, ?_⟩
  obtain ⟨d, hd, hd'⟩ := exists_pos_le (Finset.range J) (g := fun j => x (j+1) - x j)
    fun j hj => sub_pos.mpr (hx.lt j (Finset.mem_range.mp hj))
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlow, hM, hx.mean_sum hr hK (ε := c₀/(4*J)) (by positivity),
    hT.eventually_ge_atTop (1/d), eventually_gt_atTop 0] with n hlow hM hsum ht hn win hw
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h1 := (hlow win hw).trans (hsum win hw)
  set T := (n:ℝ)^(1/3:ℝ)
  rw [div_le_iff₀ hd] at ht
  by_contra! hno
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J)
    fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1))] at h1
  have h2 : ∑ j ∈ (Finset.range J).filter fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)),
      segMean win f n (x j) (x (j+1)) ≤ c₀/4*T^2 := by
    have h3 : ∀ j ∈ (Finset.range J).filter fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)),
        segMean win f n (x j) (x (j+1)) ≤ M*(2/J)*T^2 := by
      intro j hj
      have hj := (Finset.mem_filter.mp hj).1
      have hj1 := Finset.mem_range.mp hj
      refine (hM _ _ (hx.mem hj1.le).1 (hx.mem hj1).2 (ht.trans ?_) win hw).trans ?_
      · gcongr; exact hd' j hj
      · gcongr; exact hx.short j hj1
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    gcongr
    have h4 : (((Finset.range J).filter fun j => ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1))).card : ℝ) ≤
        Z.card := by exact_mod_cast hx.card_bad
    rw [div_lt_iff₀ hc₀] at hJ
    calc _ ≤ (Z.card:ℝ)*(M*(2/J)) := by gcongr
      _ = (8*(Z.card*M))/(4*J) := by ring
      _ ≤ (J*c₀)/(4*J) := by gcongr
      _ = _ := by field_simp
  have h5 : ∑ j ∈ (Finset.range J).filter fun j => ¬ ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)),
      segMean win f n (x j) (x (j+1)) ≤ c₀/4*T^2 := by
    have h3 : ∀ j ∈ (Finset.range J).filter fun j => ¬ ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1)),
        segMean win f n (x j) (x (j+1)) ≤ c₀/(4*J)*T^2 := by
      intro j hj
      obtain ⟨hj, hj2⟩ := Finset.mem_filter.mp hj
      push Not at hj2
      exact (hno j (Finset.mem_range.mp hj) hj2).le
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    have h4 : (((Finset.range J).filter fun j => ¬ ∃ p ∈ Z, p ∈ Icc (x j) (x (j+1))).card : ℝ) ≤
        J := by exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range J).le
    calc _ ≤ (J:ℝ)*(c₀/(4*J)*T^2) := by gcongr
      _ = _ := by field_simp
  have h6 : (J:ℝ)*(c₀/(4*J)*T^2) = c₀/4*T^2 := by field_simp
  have h7 : 0 < c₀*T^2 := by positivity
  linarith

/-! ### From the piece to [0,1) -/

/-- The count of a part depends on the density on this part only. -/
theorem count_part_congr (hf : H1Density f) (hG : H1Density G) (hfc : Continuous f)
    (hGc : Continuous G) (hw : IsWin win) (hn : 0 < n) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (h : ∀ x ∈ Icc u v, G x = f x) : segMean win f n u v = segMean win G n u v ∧
      ∀ β : ℝ, Var[fun w => win f n u v w - β*(cnt w u v : ℝ); poissonSample (densLaw f) n] =
        Var[fun w => win G n u v w - β*(cnt w u v : ℝ); poissonSample (densLaw G) n] := by
  have hz : Zoomed f G n n 0 1 u v := ⟨hn, hn, one_pos, hu, hv, by linarith, by linarith,
    fun x hx => by rw [zero_add, one_mul, mul_one, h x hx]⟩
  have hp := hz.pair_law hf hG hGc hw le_rfl huv le_rfl
  simp only [zero_add, one_mul] at hp
  have hc : Measurable fun w : Batch => (cnt w u v : ℝ) :=
    (measurable_of_countable fun k : ℕ => (k:ℝ)).comp (measurable_countIn measurableSet_Ico)
  have m1 := ((hw.meas hfc hn huv).prodMk hc).aemeasurable (μ := poissonSample (densLaw f) n)
  have m2 := ((hw.meas hGc hn huv).prodMk hc).aemeasurable (μ := poissonSample (densLaw G) n)
  refine ⟨?_, fun β => ?_⟩
  · simp only [segMean, seg_pos huv]
    have e1 := integral_map m1 (f := Prod.fst) measurable_fst.aestronglyMeasurable
    have e2 := integral_map m2 (f := Prod.fst) measurable_fst.aestronglyMeasurable
    rw [hp] at e1
    exact e1.symm.trans e2
  · have hg : Measurable fun q : ℝ × ℝ => q.1 - β*q.2 := by fun_prop
    have e1 := variance_map hg.aemeasurable m1
    have e2 := variance_map hg.aemeasurable m2
    rw [hp] at e1
    exact e1.symm.trans e2

/-- **From a part to [0,1).** The data outside of the part are independent of the count of the part,
and the defects at the ends of the part are small. -/
theorem variance_of_part (hd : H1Density f) (hf : Continuous f) (huv : u < v)
    (d1 : SmallDefect f 0 u 1) (d2 : SmallDefect f u v 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      (∀ β : ℝ, c*n ≤ Var[fun w => win f n u v w - β*(cnt w u v : ℝ);
        poissonSample (densLaw f) n]) →
      ∀ β : ℝ, c/4*n ≤ Var[fun w => win f n 0 1 w - β*(w.1:ℝ); poissonSample (densLaw f) n] := by
  have := hd.prob
  filter_upwards [d1.sq hf (ε := c/16) (by positivity), d2.sq hf (ε := c/16) (by positivity),
    eventually_gt_atTop 0] with n h1 h2 hn win hw hV β
  set P := poissonSample (densLaw f) n
  set A := Ico u v
  have hA : MeasurableSet A := measurableSet_Ico
  have mc {S : Set ℝ} (hS : MeasurableSet S) : MemLp (fun w => (countIn S w : ℝ)) 2 P := by
    refine (size_memLp n).mono ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (measurable_countIn hS)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast countIn_le _ w
  have fc {S B : Set ℝ} (hS : MeasurableSet S) (hB : S ⊆ B) :
      Measurable[countField B] fun w => β*(countIn S w : ℝ) := by
    let _ : MeasurableSpace Batch := countField B
    exact ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (countIn_field hS hB)).const_mul β
  -- inside, outside, defects
  let X (w : Batch) : ℝ := seg win f n u v w - β*(countIn A w : ℝ)
  let R (w : Batch) : ℝ := seg win f n 0 u w + seg win f n v 1 w - β*(countIn Aᶜ w : ℝ)
  let D (w : Batch) : ℝ := cutDefect win f n 0 u 1 w + cutDefect win f n u v 1 w
  have lX : MemLp X 2 P := (seg_memLp hw hf hn u v _ _).sub ((mc hA).const_mul β)
  have lR : MemLp R 2 P := ((seg_memLp hw hf hn 0 u _ _).add (seg_memLp hw hf hn v 1 _ _)).sub
    ((mc hA.compl).const_mul β)
  have l1 : MemLp (cutDefect win f n 0 u 1) 2 P := cutDefect_memLp hw hf hn
  have l2 : MemLp (cutDefect win f n u v 1) 2 P := cutDefect_memLp hw hf hn
  have lD : MemLp D 2 P := l1.add l2
  have fX : Measurable[countField A] X := by
    have a1 := fc hA (subset_refl A)
    have a2 := seg_field hw hf hn u v
    let _ : MeasurableSpace Batch := countField A
    exact Measurable.sub a2 a1
  have fR : Measurable[countField Aᶜ] R := by
    have a1 := fc hA.compl (subset_refl Aᶜ)
    have a2 := (seg_field hw hf hn 0 u).mono (countField_mono (B := Aᶜ) fun t ht ht' =>
      ht.2.not_ge ht'.1) le_rfl
    have a3 := (seg_field hw hf hn v 1).mono (countField_mono (B := Aᶜ) fun t ht ht' =>
      ht'.2.not_ge ht.1) le_rfl
    let _ : MeasurableSpace Batch := countField Aᶜ
    exact Measurable.sub (Measurable.add a2 a3) a1
  have hind : IndepFun X R P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (field_indep (densLaw f) n (A := A) (B := Aᶜ) disjoint_compl_right) fR.comap_le) fX.comap_le
  have hsum : c*n ≤ Var[X + R; P] := by
    rw [hind.variance_add lX lR]
    have e : X = fun w => win f n u v w - β*(cnt w u v : ℝ) :=
      funext fun w => by simp only [X, seg_pos huv]; rfl
    have := hV β
    rw [← e] at this
    linarith [variance_nonneg R P]
  have eq : (fun w => win f n 0 1 w - β*(w.1:ℝ)) = fun w => (X + R) w + D w := by
    funext w
    have h4 : countIn A w + countIn Aᶜ w = w.1 := by
      simp only [countIn, ← Finset.sum_add_distrib, mem_compl_iff]
      rw [Finset.sum_congr rfl (g := fun _ => 1) fun i _ => by split_ifs <;> simp_all]
      simp
    have h5 : (w.1:ℝ) = countIn A w + countIn Aᶜ w := by exact_mod_cast h4.symm
    rw [h5, ← seg_pos (win := win) (f := f) (n := n) zero_lt_one w]
    simp only [Pi.add_apply, X, R, D, cutDefect]; ring
  have sD : √Var[D; P] ≤ √(c*n)/2 := by
    have b1 : √Var[cutDefect win f n 0 u 1; P] ≤ √(c/16*n) :=
      Real.sqrt_le_sqrt ((variance_le_expectation_sq l1.aestronglyMeasurable).trans (h1 win hw))
    have b2 : √Var[cutDefect win f n u v 1; P] ≤ √(c/16*n) :=
      Real.sqrt_le_sqrt ((variance_le_expectation_sq l2.aestronglyMeasurable).trans (h2 win hw))
    have b3 : √(c/16*n) = √(c*n)/4 := by
      rw [show c/16*n = c*n/4^2 by ring, Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq (by norm_num)]
    have b4 := sd_add l1 l2
    exact b4.trans (by linarith)
  have hL : MemLp (fun w => (X + R) w + D w) 2 P := (lX.add lR).add lD
  have s1 := sd_sub (X := X + R) (Y := fun w => (X + R) w + D w) (lX.add lR) hL
  have e2 : (fun w => (X + R) w - ((X + R) w + D w)) = -D := by
    funext w; simp
  rw [e2, variance_neg] at s1
  have s2 := Real.sqrt_le_sqrt hsum
  rw [eq]
  have s3 : √(c*n)/2 ≤ √Var[fun w => (X + R) w + D w; P] := by linarith
  have s4 := pow_le_pow_left₀ (by positivity) s3 2
  rw [Real.sq_sqrt (variance_nonneg _ _), div_pow, Real.sq_sqrt (by positivity)] at s4
  linarith

/-- An interval without points of Z has a positive distance to Z. -/
theorem exists_part_off (h : ∀ p ∈ Z, p ∉ Icc u v) : ∃ ϑ : ℝ, 0 < ϑ ∧ Icc u v ⊆ off Z ϑ := by
  obtain ⟨ϑ, hϑ, h1⟩ := exists_pos_le Z (g := fun p => max (u-p) (p-v)) fun p hp => by
    by_contra! h2
    obtain ⟨h3, h4⟩ := max_le_iff.mp h2
    exact h p hp ⟨by linarith, by linarith⟩
  refine ⟨ϑ, hϑ, fun t ht p hp => (h1 p hp).trans (max_le ?_ ?_)⟩
  · exact le_trans (by linarith [ht.1]) (le_abs_self _)
  · exact le_trans (by linarith [ht.2]) (neg_le_abs _)

/-- **Lemma 8**, if f is equal to a density with kinks outside of the zones. -/
theorem Bumpy.variance_low_of (h : Bumpy f) (hf : Continuous f)
    (hK : ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ))
    (hO : ∃ ϑ₀ : ℝ, 0 < ϑ₀ ∧ ∀ ϑ, 0 < ϑ → ϑ ≤ ϑ₀ → ∃ G : ℝ → ℝ, Kinked G ∧ Continuous G ∧
      ∀ x ∈ Icc (0:ℝ) 1, x ∈ off Z ϑ → G x = f x) : VarianceLow f := by
  have hr := h.regular hf
  obtain ⟨ϑ₀, hϑ₀, hO⟩ := hO
  obtain ⟨J, x, c₁, hx, hc₁, hpart⟩ := h.exists_part hf hK
  -- one piece
  have one (j : ℕ) : ∃ c : ℝ, 0 < c ∧ (j < J → (∀ p ∈ Z, p ∉ Icc (x j) (x (j+1))) →
      ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
        c₁*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n (x j) (x (j+1)) → ∀ β : ℝ,
          c*n ≤ Var[fun w => win f n 0 1 w - β*(w.1:ℝ); poissonSample (densLaw f) n]) := by
    by_cases hj : j < J ∧ ∀ p ∈ Z, p ∉ Icc (x j) (x (j+1))
    swap
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    obtain ⟨hj, hoff⟩ := hj
    have hu := (hx.mem hj.le).1
    have hv := (hx.mem hj).2
    have huv := hx.lt j hj
    obtain ⟨ϑ, hϑ, h1⟩ := exists_part_off hoff
    obtain ⟨G, hG, hGc, hGf⟩ := hO (min ϑ ϑ₀) (lt_min hϑ hϑ₀) (min_le_right _ _)
    have hGe : ∀ t ∈ Icc (x j) (x (j+1)), G t = f t := fun t ht =>
      hGf t ⟨hu.trans ht.1, ht.2.trans hv⟩ fun p hp => (min_le_left _ _).trans (h1 ht p hp)
    obtain ⟨c, hc, hlow⟩ := variance_lower_part hG hGc hu huv hv hc₁
    have d1 : SmallDefect f 0 (x j) 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact .of_end (.inl hx.zero.symm)
      · refine small_off hr hK le_rfl ?_ (huv.trans_le hv) le_rfl (hx.out j h0 hj)
        rw [← hx.zero]
        exact (hx.lt 0 (by omega)).trans_le (hx.mono h0 hj.le)
    have d2 : SmallDefect f (x j) (x (j+1)) 1 := by
      rcases (show j+1 ≤ J from hj).eq_or_lt with h0 | h0
      · exact .of_end (.inr (by rw [h0, hx.one]))
      · refine small_off hr hK hu huv ?_ le_rfl (hx.out _ (Nat.succ_pos j) h0)
        rw [← hx.one]
        exact (hx.lt _ h0).trans_le (hx.mono (show j+1+1 ≤ J from h0) le_rfl)
    refine ⟨c/4, by positivity, fun _ _ => ?_⟩
    filter_upwards [hlow, variance_of_part hr.h1 hf huv d1 d2 hc, eventually_gt_atTop 0]
      with n hlow hall hn win hw hm
    obtain ⟨e1, e2⟩ := count_part_congr hr.h1 hG.h1 hf hGc hw hn hu huv hv hGe
    rw [e1] at hm
    exact hall win hw fun β => by rw [e2]; exact hlow win hw hm β
  choose c hc hone using one
  obtain ⟨c₀, hc₀, hmin⟩ := exists_pos_le (Finset.range J) (g := c) fun j _ => hc j
  have hev : ∀ j ∈ Finset.range J, ∀ᶠ n : ℕ in atTop, (∀ p ∈ Z, p ∉ Icc (x j) (x (j+1))) →
      ∀ win, IsWin win → c₁*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n (x j) (x (j+1)) → ∀ β : ℝ,
        c j*n ≤ Var[fun w => win f n 0 1 w - β*(w.1:ℝ); poissonSample (densLaw f) n] := by
    intro j hj
    by_cases hoff : ∀ p ∈ Z, p ∉ Icc (x j) (x (j+1))
    · filter_upwards [hone j (Finset.mem_range.mp hj) hoff] with n h1 _
      exact h1
    · exact Eventually.of_forall fun n h1 => absurd h1 hoff
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hpart, (eventually_all_finset _).mpr hev] with n hpart hev win hw β
  obtain ⟨j, hj, hoff, hm⟩ := hpart win hw
  have hj := Finset.mem_range.mpr hj
  refine le_trans ?_ (hev j hj hoff win hw hm β)
  gcongr
  exact hmin j hj

/-- **Lemma 8.** In the Poisson model the variance of m - βN is at least cn, with one c for all β.
-/
theorem Bumpy.variance_low (h : Bumpy f) (hf : Continuous f) : VarianceLow f := by
  obtain ⟨Z, hZ, hK⟩ := h.crit
  exact h.variance_low_of hf hK
    (exists_outer (h.regular hf) (fun z hz => (hZ z hz).choose_spec.1) hK)

end OracleCount.CLT
