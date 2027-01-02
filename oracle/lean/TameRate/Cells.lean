import TameRate.Good

/-! # Good intervals, in the two regimes

Let λ = n b w. On a good interval the loss of the best bins is of the same order as ∫ min{f², n^(-2/3) (f|f'|)^(2/3)}.
For large λ, cut the interval into about λ^(1/3) equal cells and use `seen_cell` in each. For bounded λ, use `unseen`.
For the upper bound, the same cells are the bins. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {n q : ℕ} {u v w s t a K b y T x : ℝ}

theorem root_le (hn : 0 < n) (hT : 0 ≤ T) (hs : 0 ≤ s) (h : T ≤ n*s^3) : (n:ℝ)^(-(2/3):ℝ) * T^(2/3:ℝ) ≤ s^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : s^2 = (s^3)^(2/3:ℝ) := by rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs]; norm_num
  rw [Real.rpow_neg hn'.le, ← Real.inv_rpow hn'.le, ← Real.mul_rpow (by positivity) hT, e]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [inv_mul_le_iff₀ hn']; exact h

theorem le_root (hn : 0 < n) (hs : 0 ≤ s) (h : n*s^3 ≤ T) : s^2 ≤ (n:ℝ)^(-(2/3):ℝ) * T^(2/3:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 ≤ T := le_trans (by positivity) h
  have e : s^2 = (s^3)^(2/3:ℝ) := by rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs]; norm_num
  rw [Real.rpow_neg hn'.le, ← Real.inv_rpow hn'.le, ← Real.mul_rpow (by positivity) hT, e]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [le_inv_mul_iff₀ hn']; exact h

theorem rate_nonneg' (h : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ TameRisk.rate f x :=
  Real.rpow_nonneg (mul_nonneg (h x) (abs_nonneg _)) _

theorem low_nonneg (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℝ) : 0 ≤ low f n x :=
  le_min (sq_nonneg _) (mul_nonneg (by positivity) (rate_nonneg' h x))

theorem low_meas (h : Measurable f) (n : ℕ) : Measurable (low f n) :=
  (h.pow_const 2).min (((h.mul (measurable_deriv f).abs).pow_const _).const_mul _)

theorem low_int (h : SDens f) (n : ℕ) (a b : ℝ) : IntervalIntegrable (low f n) volume a b := by
  refine (by simpa using h.sq_int 0 a b : IntervalIntegrable (fun x => f x ^ 2) volume a b).mono_fun
    (low_meas h.meas n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖low f n x‖ ≤ ‖f x ^ 2‖
  rw [Real.norm_of_nonneg (low_nonneg h.nonneg n x), Real.norm_of_nonneg (sq_nonneg _)]
  exact min_le_left _ _

theorem low_int_nonneg (h : SDens f) (n : ℕ) (hab : a ≤ b) : 0 ≤ ∫ x in a..b, low f n x :=
  intervalIntegral.integral_nonneg_of_forall hab (low_nonneg h.nonneg n)

theorem low_const (h : SDens f) {c d : ℝ} (huv : u ≤ v) (hc : ∀ x ∈ Ioo u v, c ≤ low f n x ∧ low f n x ≤ d) :
    (v-u)*c ≤ ∫ x in u..v, low f n x ∧ ∫ x in u..v, low f n x ≤ (v-u)*d := by
  have e (c : ℝ) : ∫ _ in u..v, c = (v-u)*c := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← e c, ← e d]
  exact ⟨intervalIntegral.integral_mono_on_of_le_Ioo huv intervalIntegrable_const (low_int h _ _ _)
      fun x hx => (hc x hx).1,
    intervalIntegral.integral_mono_on_of_le_Ioo huv (low_int h _ _ _) intervalIntegrable_const fun x hx => (hc x hx).2⟩

/-- The point i/q of the way from u to v. -/
def cell (u v : ℝ) (q i : ℕ) : ℝ := u + (v-u)*((i:ℝ)/q)

theorem cell_step (hq : 0 < q) (i : ℕ) : cell u v q (i+1) - cell u v q i = (v-u)/q := by
  have : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [cell]; push_cast; field_simp; ring

theorem cell_zero : cell u v q 0 = u := by simp [cell]

theorem cell_last (hq : 0 < q) : cell u v q q = v := by
  have : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [cell, this]

theorem cell_mono (huv : u ≤ v) {i j : ℕ} (hij : i ≤ j) : cell u v q i ≤ cell u v q j := by
  have := sub_nonneg.mpr huv
  simp only [cell]; gcongr

theorem floor_cells (h : SDens f) (hq : 0 < q) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (H : ∀ i < q, Floor f n (cell u v q i) (cell u v q (i+1)) a) : Floor f n u v (q*a) := by
  have key : ∀ i ≤ q, Floor f n u (cell u v q i) (i*a) := fun i hi => by
    induction i with
    | zero => rw [cell_zero, Nat.cast_zero, zero_mul]; exact .zero le_rfl
    | succ i ih =>
      have h1 := (ih (by omega)).join h (H i (by omega)) hu (cell_zero.symm.trans_le (cell_mono huv i.zero_le))
        (cell_mono huv i.le_succ) (((cell_mono huv hi).trans_eq (cell_last hq)).trans hv)
      refine h1.mono (le_of_eq ?_); push_cast; ring
  have := key q le_rfl
  rwa [cell_last hq] at this

theorem costs_cells (hq : 0 < q) (huv : u < v)
    (H : ∀ i < q, Costs f n (cell u v q i) (cell u v q (i+1)) a) : Costs f n u v (q*a) := by
  have key : ∀ i ≤ q, Costs f n u (cell u v q i) (i*a) := fun i hi => by
    induction i with
    | zero => rw [cell_zero, Nat.cast_zero, zero_mul]; exact ⟨∅, patch_empty _, by simp⟩
    | succ i ih =>
      have h1 := (ih (by omega)).join (H i (by omega)) (cell_zero.symm.trans_le (cell_mono huv.le i.zero_le))
        (cell_mono huv.le i.le_succ)
      refine h1.mono (le_of_eq ?_); push_cast; ring
  have := key q le_rfl
  rwa [cell_last hq] at this

namespace Good

/-- The size of the minimum on a good interval, with y³ = n b w. -/
theorem low_size (g : Good f K b u v) (hn : 0 < n) (hy : 0 < y) (e : y^3 = n*b*(v-u)) (hx : x ∈ Ioo u v) :
    min (b^2) ((b/(K*y))^2) ≤ low f n x ∧ low f n x ≤ min ((K*b)^2) ((K*b/y)^2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr g.lt
  have hb := g.pos
  have hK1 := g.one
  have hK : 0 < K := by linarith
  obtain ⟨s1, s2⟩ := g.size x hx
  obtain ⟨d1, d2⟩ := g.slope x hx
  have hf : 0 < f x := by linarith
  have hd := abs_nonneg (deriv f x)
  have ey : (n:ℝ)*b/y^3 = 1/(v-u) := by rw [e]; field_simp
  refine ⟨min_le_min (pow_le_pow_left₀ hb.le s1 2) (le_root hn (by positivity) ?_),
    min_le_min (pow_le_pow_left₀ hf.le s2 2) (root_le hn (by positivity) (by positivity) ?_)⟩
  · have e1 : (n:ℝ)*(b/(K*y))^3 = b*(b/(K*(v-u)))*(1/K^2) := by
      calc _ = b^2/K^3*((n:ℝ)*b/y^3) := by field_simp
        _ = _ := by rw [ey]; field_simp
    have h1 : b/(K*(v-u)) ≤ |deriv f x| := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 1/K^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h3 : b*(b/(K*(v-u))) ≤ f x*|deriv f x| := by gcongr
    rw [e1]
    exact (mul_le_of_le_one_right (by positivity) h2).trans h3
  · have e1 : (n:ℝ)*(K*b/y)^3 = K*b*(K*b/(v-u))*K := by
      calc _ = b^2*K^3*((n:ℝ)*b/y^3) := by field_simp
        _ = _ := by rw [ey]; field_simp
    have h1 : |deriv f x| ≤ K*b/(v-u) := by rw [le_div_iff₀ hw]; linarith
    have h3 : f x*|deriv f x| ≤ K*b*(K*b/(v-u)) := by gcongr
    rw [e1]
    exact h3.trans (le_mul_of_one_le_right (by positivity) hK1)

end Good

theorem cube_root (hT : 0 < T) : ∃ y > 0, y^3 = T := by
  refine ⟨T^(1/3:ℝ), by positivity, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num

/-- **A good interval, from below.** -/
theorem good_floor (hK : 1 ≤ K) : ∃ c > 0, ∀ {f : ℝ → ℝ}, SDens f → ∀ {n : ℕ}, 2 ≤ n → ∀ {u v b : ℝ}, Good f K b u v →
    prim f v - prim f u ≤ 1/2 → Floor f n u v (c * ∫ x in u..v, low f n x) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨δ, hδ, hδ4, H⟩ := seen_cell hK
  obtain ⟨c, hc, L, hL, H⟩ := H (δ^3/(108*K^2)) (by positivity)
  have hL0 : 0 < L := by linarith
  set c1 := Real.exp (-(2*(K*L^3)))/(2916*K^4) with hc1
  have hc10 : 0 < c1 := by positivity
  refine ⟨min c1 (c/(2*K^2)), lt_min hc10 (by positivity), ?_⟩
  intro f h n hn u v b g hP
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hw := sub_pos.mpr g.lt
  have hb := g.pos
  obtain ⟨y, hy, e⟩ := cube_root (T := n*b*(v-u)) (by positivity)
  have hlow := low_const (n := n) h g.lt.le fun x hx => g.low_size hn0 hy e hx
  have hI := low_int_nonneg h n g.lt.le
  have hup : ∫ x in u..v, low f n x ≤ (v-u)*(K*b)^2 :=
    hlow.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hw.le)
  have hup2 : ∫ x in u..v, low f n x ≤ (v-u)*(K*b/y)^2 :=
    hlow.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le)
  rcases le_or_gt y L with hyL | hyL
  · have hm := (mass_between h g.lt.le g.size).2
    have hl : (n:ℝ)*(prim f v - prim f u) ≤ K*L^3 := by
      calc _ ≤ (n:ℝ)*(K*b*(v-u)) := by gcongr
        _ = K*y^3 := by rw [e]; ring
        _ ≤ _ := by gcongr
    have hβ {s t : ℝ} (hs : u ≤ s) (ht : t ≤ v) (hst : t - s = (v-u)/3) :
        b^2*(v-u)/(2916*K^2) ≤ bias f s t := by
      refine le_trans (le_of_eq ?_) (g.bias_ge h hs (by linarith) ht)
      rw [hst]; field_simp; norm_num
    refine (unseen h g.left g.lt g.right hP hl (by positivity) (hβ le_rfl (by linarith) (by ring))
      (hβ (by linarith) (by linarith) (by ring)) (hβ (by linarith) le_rfl (by ring))).mono ?_
    calc _ ≤ c1*((v-u)*(K*b)^2) := by gcongr; exact min_le_left _ _
      _ = _ := by rw [hc1]; field_simp
  · have hy1 : 1 ≤ y := by linarith
    have hq : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr hy1
    have hq' : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast hq
    have hqy : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le hy.le
    have hyq : y ≤ 2*⌊y⌋₊ := by
      have h1 := Nat.lt_floor_add_one y
      have h2 : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hq
      linarith
    have hfl : Floor f n u v (⌊y⌋₊*(c*(b/n))) := by
      refine floor_cells h hq g.left g.lt.le g.right fun i hi => ?_
      have a1 : u ≤ cell u v ⌊y⌋₊ i := cell_zero.symm.trans_le (cell_mono g.lt.le i.zero_le)
      have a2 : cell u v ⌊y⌋₊ (i+1) ≤ v := (cell_mono g.lt.le hi).trans_eq (cell_last hq)
      have a3 := cell_step (u := u) (v := v) hq i
      have a4 : 0 < (v-u)/⌊y⌋₊ := by positivity
      have a5 : cell u v ⌊y⌋₊ i < cell u v ⌊y⌋₊ (i+1) := by linarith
      have hκ {s t : ℝ} (hs : u ≤ s) (ht : t ≤ v) (hst : t - s = δ*((v-u)/⌊y⌋₊)) :
          δ^3/(108*K^2)*(b/n) ≤ bias f s t := by
        refine le_trans ?_ (g.bias_ge h hs (by rw [← sub_pos, hst]; positivity) ht)
        rw [hst]
        have e1 : (b/(K*(v-u)))^2*(δ*((v-u)/⌊y⌋₊))^3/108 = δ^3/(108*K^2)*(b/n)*(y^3/⌊y⌋₊^3) := by
          rw [e]; field_simp
        rw [e1]
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [one_le_div (by positivity)]
        gcongr
      refine H h hn (g.left.trans a1) a5 (a2.trans g.right) ?_ hb
        (fun x hx => g.size x ⟨a1.trans_lt hx.1, hx.2.trans_le a2⟩) ?_ ?_ ?_
      · have := h.mono a1
        have := h.mono a2
        linarith
      · rw [a3]
        have e1 : (n:ℝ)*b*((v-u)/⌊y⌋₊) = y^3/⌊y⌋₊ := by rw [e]; ring
        rw [e1, le_div_iff₀ hq']
        calc L*⌊y⌋₊ ≤ y*y := by gcongr
          _ ≤ y^3 := by nlinarith
      · rw [a3]
        refine hκ a1 ?_ (by ring)
        have : δ*((v-u)/⌊y⌋₊) ≤ (v-u)/⌊y⌋₊ := mul_le_of_le_one_left a4.le (by linarith)
        linarith
      · rw [a3]
        refine hκ ?_ a2 (by ring)
        have : δ*((v-u)/⌊y⌋₊) ≤ (v-u)/⌊y⌋₊ := mul_le_of_le_one_left a4.le (by linarith)
        linarith
    refine hfl.mono ?_
    calc _ ≤ c/(2*K^2)*((v-u)*(K*b/y)^2) := by gcongr; exact min_le_right _ _
      _ = c*(b/n)*(n*b*(v-u)/y^2)/2 := by field_simp
      _ = c*(b/n)*y/2 := by rw [← e]; field_simp
      _ ≤ c*(b/n)*(2*⌊y⌋₊)/2 := by gcongr
      _ = _ := by ring

/-- **A good interval, from above.** -/
theorem good_costs (h : SDens f) (g : Good f K b u v) (hn : 0 < n) (hl : 1/8 ≤ n*b*(v-u)) :
    Costs f n u v (n * (16*K^4 * ∫ x in u..v, low f n x)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr g.lt
  have hb := g.pos
  have hK1 := g.one
  have hK : 0 < K := by linarith
  obtain ⟨y, hy, e⟩ := cube_root (T := n*b*(v-u)) (by positivity)
  have hy2 : 1/2 ≤ y := by
    by_contra! hlt
    have : y^3 < (1/2)^3 := pow_lt_pow_left₀ hlt hy.le (by norm_num)
    norm_num at this; linarith
  have hlow := (low_const (n := n) h g.lt.le fun x hx => g.low_size hn hy e hx).1
  have h1 : (b/(2*K*y))^2 ≤ min (b^2) ((b/(K*y))^2) := by
    refine le_min (pow_le_pow_left₀ (by positivity) ?_ 2) (pow_le_pow_left₀ (by positivity) ?_ 2)
    · refine div_le_self hb.le ?_
      nlinarith
    · gcongr; nlinarith
  have h2 := (mul_le_mul_of_nonneg_left h1 hw.le).trans hlow
  have hq : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  have hq' : (0:ℝ) < ⌈y⌉₊ := by exact_mod_cast hq
  have hyq : y ≤ ⌈y⌉₊ := Nat.le_ceil y
  have hqy : (⌈y⌉₊:ℝ) ≤ 3*y := by linarith [Nat.ceil_lt_add_one hy.le]
  have hfl : Costs f n u v (⌈y⌉₊*(n*((v-u)/⌈y⌉₊*(K*b/⌈y⌉₊)^2) + K*b)) := by
    refine costs_cells hq g.lt fun i hi => ?_
    have a1 : u ≤ cell u v ⌈y⌉₊ i := cell_zero.symm.trans_le (cell_mono g.lt.le i.zero_le)
    have a2 : cell u v ⌈y⌉₊ (i+1) ≤ v := (cell_mono g.lt.le hi).trans_eq (cell_last hq)
    have a3 := cell_step (u := u) (v := v) hq i
    have a4 : 0 < (v-u)/⌈y⌉₊ := by positivity
    have a5 : cell u v ⌈y⌉₊ i < cell u v ⌈y⌉₊ (i+1) := by linarith
    refine (bin_cost a5).mono (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ((g.bias_le h a1 a5 a2).trans_eq ?_) hn'.le
      rw [a3]; field_simp
    · have := (mass_between h a5.le fun x hx => g.size x ⟨a1.trans_lt hx.1, hx.2.trans_le a2⟩).2
      rw [SquareRisk.Block.height, div_le_iff₀ (by linarith)]
      exact this
  refine hfl.mono ?_
  have e2 : (n:ℝ)*((v-u)*(b/(2*K*y))^2) = b*y/(4*K^2) := by
    calc _ = b*(n*b*(v-u))/(4*K^2*y^2) := by field_simp; ring
      _ = _ := by rw [← e]; field_simp
  have h3 : b*y/(4*K^2) ≤ n * ∫ x in u..v, low f n x := by rw [← e2]; gcongr
  have h4 : (⌈y⌉₊:ℝ)*(n*((v-u)/⌈y⌉₊*(K*b/⌈y⌉₊)^2)) ≤ K^2*(b*y) := by
    calc _ = K^2*b*(n*b*(v-u))/⌈y⌉₊^2 := by field_simp
      _ = K^2*b*y^3/⌈y⌉₊^2 := by rw [← e]
      _ ≤ K^2*b*y^3/y^2 := by gcongr
      _ = _ := by field_simp
  have h5 : (⌈y⌉₊:ℝ)*(K*b) ≤ 3*K^2*(b*y) := by
    calc _ ≤ 3*y*(K*b) := by gcongr
      _ ≤ 3*y*(K^2*b) := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ 4*K^2*(b*y) := by rw [mul_add]; linarith
    _ = 16*K^4*(b*y/(4*K^2)) := by field_simp; norm_num
    _ ≤ 16*K^4*(n * ∫ x in u..v, low f n x) := by gcongr
    _ = _ := by ring

end OracleCount.TameRate
