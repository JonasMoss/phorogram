import PrunedTree.SplitTree

/-! # The pruned tree against any bins

Take any bins of [0,1) and a step function c ≥ 0 on them, for instance the averages of f. The tree of f costs at most
160 (1 + ∫f²) log n times ∫(f-c)² + (log n / n) (1 + the sum of the heights of c).

The reason: an interval of the tree that lies in a bin is paid by the squared distance there. If it does not lie in a
bin, it contains an end of each bin that it meets. Each end is in one interval of a level. So on each level a bin is
charged at most twice. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)

variable {f c : ℝ → ℝ} {n j k : ℕ} {C : Finset (ℝ × ℝ)} {a : ℝ × ℝ → ℝ}

/-- c is a step function: it has the height a(e) ≥ 0 on the bin e. The bins cover [0,1). -/
structure Steps (C : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (c : ℝ → ℝ) : Prop where
  covers : ∀ x ∈ Set.Ico (0:ℝ) 1, ∃ e ∈ C, x ∈ Set.Ico e.1 e.2
  nonneg : ∀ e ∈ C, 0 ≤ a e
  eq : ∀ e ∈ C, ∀ x ∈ Set.Ico e.1 e.2, c x = a e
  two : MemLp c 2 GeneralPilot.unitVol

open Classical in
/-- The heights of the bins with an end in the interval. A bin with both ends in it counts twice. -/
def ends (C : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (i : ℕ × ℕ) : ℝ :=
  ∑ e ∈ C, a e * ((if e.1 ∈ cell i then 1 else 0) + if e.2 ∈ cell i then 1 else 0)

namespace Steps
variable (q : Steps C a c)
include q

theorem term_nonneg (i) : ∀ e ∈ C, 0 ≤ a e * ((open Classical in if e.1 ∈ cell i then (1:ℝ) else 0) +
    open Classical in if e.2 ∈ cell i then 1 else 0) :=
  fun e he => mul_nonneg (q.nonneg e he) (by split_ifs <;> norm_num)

theorem ends_nonneg (i) : 0 ≤ ends C a i := sum_nonneg (q.term_nonneg i)

/-- Each end is in at most one interval of a level. -/
theorem ends_sum (j : ℕ) : ∑ k ∈ range (2^j), ends C a (j,k) ≤ 2 * ∑ e ∈ C, a e := by
  classical
  have one (x : ℝ) : ∑ k ∈ range (2^j), (if x ∈ cell (j,k) then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_boole]
    have : #{k ∈ range (2^j) | x ∈ cell (j,k)} ≤ 1 := card_le_one.mpr fun k hk k' hk' => by
      rw [← number_eq (mem_filter.mp hk).2, ← number_eq (mem_filter.mp hk').2]
    exact_mod_cast this
  simp only [ends]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← mul_sum, sum_add_distrib, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [one e.1, one e.2]) (q.nonneg e he)

/-- An interval lies in a bin, or c is at most `ends` on it. -/
theorem inside_or (hk : k < 2^j) : (∃ b, ∀ x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), c x = b) ∨
    ∀ x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), 0 ≤ c x ∧ c x ≤ ends C a (j,k) := by
  classical
  by_cases h : ∃ e ∈ C, e.1 ≤ (k:ℝ)/2^j ∧ ((k:ℝ)+1)/2^j ≤ e.2
  · obtain ⟨e, he, h1, h2⟩ := h
    exact Or.inl ⟨a e, fun x hx => q.eq e he x ⟨h1.trans hx.1.le, hx.2.trans_le h2⟩⟩
  refine Or.inr fun x hx => ?_
  have h1 : ((k:ℝ)+1)/2^j ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  obtain ⟨e, he, hxe⟩ := q.covers x ⟨(in_unit hk hx).1.le, hx.2.trans_le h1⟩
  rw [q.eq e he x hxe]
  refine ⟨q.nonneg e he, le_trans ?_ (single_le_sum (q.term_nonneg (j,k)) he)⟩
  refine le_mul_of_one_le_right (q.nonneg e he) ?_
  have h2 : e.1 ∈ cell (j,k) ∨ e.2 ∈ cell (j,k) := by
    by_contra! hc
    exact h ⟨e, he, not_lt.mp fun h3 => hc.1 ⟨h3, hxe.1.trans hx.2.le⟩,
      not_lt.mp fun h3 => hc.2 ⟨hx.1.trans hxe.2, h3.le⟩⟩
  rcases h2 with h2 | h2 <;> rw [ite_eq_left h2] <;> split_ifs <;> norm_num

theorem int_one : IntegrableOn c (Set.Ioc 0 1) := q.two.integrable one_le_two

theorem int_two : IntegrableOn (fun x => c x ^ 2) (Set.Ioc 0 1) := q.two.integrable_sq

theorem diff_one (h : L2Dens f) : IntegrableOn (fun x => f x - c x) (Set.Ioc 0 1) := h.int_one.sub q.int_one

theorem diff_two (h : L2Dens f) : IntegrableOn (fun x => (f x - c x)^2) (Set.Ioc 0 1) := (h.two.sub q.two).integrable_sq

/-- f² from the distance to c and c². -/
theorem rest_two (h : L2Dens f) (hk : k < 2^j) :
    rest f (j,k) ≤ 2 * mass (fun x => (f x - c x)^2) (j,k) + 2 * mass (fun x => c x ^ 2) (j,k) := by
  have h1 := rest_le_const h.int_one h.int_two hk 0
  simp only [sub_zero] at h1
  refine h1.trans ?_
  rw [← mass_two (q.diff_two h) q.int_two hk]
  refine mass_mono h.int_two (two_int (q.diff_two h) q.int_two) hk fun x _ => ?_
  nlinarith [sq_nonneg (f x - c x - c x)]

theorem rest_one (h : L2Dens f) (hk : k < 2^j) {b : ℝ}
    (hb : ∀ x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), c x = b) :
    rest f (j,k) ≤ mass (fun x => (f x - c x)^2) (j,k) :=
  (rest_le_const h.int_one h.int_two hk b).trans <|
    mass_mono (sub_sq_int h.int_one h.int_two b) (q.diff_two h) hk fun x hx => by rw [hb x hx]

/-- **The price of a bin that is cut.** -/
theorem price_cut (h : L2Dens f) (hk : k < 2^j) {s : ℝ} (hs : Real.log n / n = s) (h0 : 0 < s)
    (hc : price f n (j,k) < rest f (j,k)) :
    price f n (j,k) ≤ 2 * mass (fun x => (f x - c x)^2) (j,k) + 3 * s * ends C a (j,k) := by
  have hD : 0 ≤ mass (fun x => (f x - c x)^2) (j,k) := setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _
  have hH := q.ends_nonneg (j,k)
  have hsH := mul_nonneg h0.le hH
  have hd : (0:ℝ) < 2^j := by positivity
  rcases q.inside_or hk with ⟨b, hb⟩ | hb
  · linarith [q.rest_one h hk hb]
  set H := ends C a (j,k)
  have h1 : mass c (j,k) ≤ (2^j)⁻¹ * H := by
    rw [← mass_const]
    exact mass_mono q.int_one (integrableOn_const (by simp)) hk fun x hx => (hb x hx).2
  have h2 : mass (fun x => c x ^ 2) (j,k) ≤ (2^j)⁻¹ * H^2 := by
    rw [← mass_const]
    exact mass_mono q.int_two (integrableOn_const (by simp)) hk fun x hx => pow_le_pow_left₀ (hb x hx).1 (hb x hx).2 2
  have hy := mass_young (q.diff_one h) (q.diff_two h) hk s
  have e1 : mass f (j,k) = mass c (j,k) + mass (fun x => f x - c x) (j,k) := by
    rw [← mass_add q.int_one (q.diff_one h) hk]; congr 1; funext x; ring
  have h3 : s * (2^j * mass c (j,k)) ≤ s * H := by
    gcongr
    calc _ ≤ 2^j * ((2^j)⁻¹ * H) := by gcongr
      _ = H := by field_simp
  have h4 := q.rest_two h hk
  have hp : price f n (j,k) ≤ s * H + 2 * (s^2 * 2^j) + mass (fun x => (f x - c x)^2) (j,k) := by
    rw [price_eq, hs, e1, mul_add, mul_add]; linarith
  rcases le_total H (s * 2^j) with h5 | h5
  · have h6 : (2^j)⁻¹ * H^2 ≤ s * H := by
      rw [← div_eq_inv_mul, div_le_iff₀ hd]; nlinarith
    linarith
  · have h6 : s^2 * 2^j ≤ s * H := by nlinarith
    linarith

/-- The squared distances of short intervals. -/
theorem fine (h : L2Dens f) (hk : k < 2^j) {d G : ℝ} (hd0 : 0 ≤ d) (hd : ((2:ℝ)^j)⁻¹ ≤ d^2) (hG : 0 ≤ G)
    (hc : ∫ x in (0:ℝ)..1, c x ^ 2 ≤ G^2) :
    rest f (j,k) ≤ 2 * mass (fun x => (f x - c x)^2) (j,k) + 2 * (d * G) * ends C a (j,k) := by
  have hD : 0 ≤ mass (fun x => (f x - c x)^2) (j,k) := setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _
  have hH := q.ends_nonneg (j,k)
  rcases q.inside_or hk with ⟨b, hb⟩ | hb
  · have : 0 ≤ 2 * (d * G) * ends C a (j,k) := by positivity
    linarith [q.rest_one h hk hb]
  set H := ends C a (j,k)
  have h1 : mass c (j,k) ≤ d * G := by
    refine le_of_sq_le_sq ((mass_sq q.int_one q.int_two hk).trans ?_) (by positivity)
    rw [mul_pow]
    refine mul_le_mul hd (le_trans ?_ hc) (setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _) (by positivity)
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set q.int_two (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (cell_sub hk))
  have h2 : mass (fun x => c x ^ 2) (j,k) ≤ H * mass c (j,k) := by
    rw [← mass_mul]
    refine mass_mono q.int_two (q.int_one.const_mul H) hk fun x hx => ?_
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (hb x hx).2 (hb x hx).1
  have h3 := mul_le_mul_of_nonneg_left h1 hH
  linarith [q.rest_two h hk]

/-- **A tree that does nearly as well as any bins.** -/
theorem tree (h : L2Dens f) (hn : 2 ≤ n) : ∃ T, IsTree n T ∧ cost f n T ≤ 160 * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) *
    Real.log n * ((∫ x in (0:ℝ)..1, (f x - c x)^2) + Real.log n / n * (1 + ∑ e ∈ C, a e)) := by
  obtain ⟨hL, hs, hs1, hL1, -⟩ := rate_facts hn
  have hn0 : (0:ℝ) < n := by positivity
  set F := ∫ x in (0:ℝ)..1, f x ^ 2 with hFd
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set D := ∫ x in (0:ℝ)..1, (f x - c x)^2 with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set s := Real.log n / n with hsd
  set H := ∑ e ∈ C, a e
  have hH : 0 ≤ H := sum_nonneg q.nonneg
  have h1F : 1 ≤ 1 + F := by linarith
  have up {x : ℝ} (hx : 0 ≤ x) : x ≤ (1+F) * (3/2 * Real.log n * x) :=
    (le_mul_of_one_le_left hx hL1).trans (le_mul_of_one_le_left (by positivity) h1F)
  have hsH : 0 ≤ s * H := by positivity
  rcases le_total F D with hFD | hFD
  · refine ⟨∅, by simp [IsTree], ?_⟩
    have e : cost f n ∅ = F - 1 := by simp [cost, bias, hFd]
    rw [e]
    have h3 : 0 ≤ (1+F) * Real.log n * (158.5 * D + 160 * (s * (1+H))) := by positivity
    linarith [up hD0]
  -- the squares of c
  have hc2 : ∫ x in (0:ℝ)..1, c x ^ 2 ≤ (1+F)^2 := by
    have h3 : ∫ x in (0:ℝ)..1, c x ^ 2 ≤ 2 * F + 2 * D := by
      have e1 := mass_sum (two_int h.int_two (q.diff_two h)) 0
      have e2 := mass_two h.int_two (q.diff_two h) (j := 0) (k := 0) (by simp)
      have e3 := mass_sum h.int_two 0
      have e4 := mass_sum (q.diff_two h) 0
      have e5 := mass_sum q.int_two 0
      simp only [pow_zero, range_one, sum_singleton] at e1 e3 e4 e5
      rw [hFd, hD, ← e3, ← e4, ← e5, ← e2]
      refine mass_mono q.int_two (two_int h.int_two (q.diff_two h)) (by simp) fun x _ => ?_
      nlinarith [sq_nonneg (2 * f x - c x)]
    nlinarith [sq_nonneg (1-F)]
  have hDi (i) : 0 ≤ mass (fun x => (f x - c x)^2) i := setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _
  obtain ⟨T, hT, hc⟩ := any_tree h hn
    (a := fun i => 2 * mass (fun x => (f x - c x)^2) i + 3 * s * ends C a i) (A := 2 * D + 3 * s * (2 * H))
    (E := 2 * D + 2 * (1/n * (1+F)) * (2 * H))
    (fun j k hk => add_nonneg (mul_nonneg (by norm_num) (hDi _)) (mul_nonneg (by positivity) (q.ends_nonneg _)))
    (fun j k hk => q.price_cut h hk hsd.symm hs)
    (fun j => by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass_sum (q.diff_two h)]
      gcongr; exact q.ends_sum j)
    (fun j hj => by
      refine (sum_le_sum fun k hk => q.fine h (mem_range.mp hk) (by positivity) hj (by positivity) hc2).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass_sum (q.diff_two h)]
      gcongr; exact q.ends_sum j)
  refine ⟨T, hT, hc.trans ?_⟩
  have e1 : 1/(n:ℝ) * H * Real.log n = s * H := by rw [hsd]; ring
  have h1 : 1/(n:ℝ) * H ≤ 3/2 * Real.log n * (1/(n:ℝ) * H) := le_mul_of_one_le_left (by positivity) hL1
  have h1' : 1/(n:ℝ) * H ≤ Real.log n * (9/4 * (s * H)) := by
    have := mul_le_mul_of_nonneg_right hL1 hsH
    have h2 : 1/(n:ℝ) * H ≤ 3/2 * (s * H) := by rw [← e1]; linarith
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1' (by linarith : 0 ≤ 1+F)
  have h3 : Real.log n * (2 * D + 3 * s * (2 * H)) ≤ (1+F) * (Real.log n * (2 * D + 3 * s * (2 * H))) :=
    le_mul_of_one_le_left (by positivity) h1F
  have h4 : 0 ≤ (1+F) * Real.log n * (107 * D + 157 * s + (s*H)) := by positivity
  have h5 := up hD0
  have h6 := up hs.le
  linarith

end Steps
end OracleCount.PrunedTree.Good
