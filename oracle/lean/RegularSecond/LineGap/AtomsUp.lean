module

public import RegularSecond.LineGap.Atoms

/-! # Nearby grids split few pairs of atoms

If two atoms are in one bin of the first grid and in different bins of the second, then an edge of
the second grid lies between them. That edge is within $\rho=h(\|\Delta\|+|t|)$ of an edge of the
first grid, so one of the two atoms is within ρ of it. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {g g' : ℝ → ℝ} {F h a h' a' : ℝ} {M : ℕ}

/-- One of two separated points is near an edge of the second grid. -/
theorem near_of_split (hh : 0 < h) (hh' : 0 < h') {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (hy : y ∈ Ioc (0:ℝ) 1) (hxy : x < y) (h1 : bin h a x = bin h a y)
    (h2 : bin h' a' x ≠ bin h' a' y) :
    h' * nd (x / h' - a' / h') ≤ h * (nd (a' / h' - a / h) + |1 / h' - 1 / h|) ∨
      h' * nd (y / h' - a' / h') ≤ h * (nd (a' / h' - a / h) + |1 / h' - 1 / h|) := by
  obtain ⟨p1, p2⟩ := (bin_eq_iff hh).1 (rfl : bin h a x = bin h a x)
  obtain ⟨p3, p4⟩ := (bin_eq_iff hh).1 h1.symm
  obtain ⟨q1, q2⟩ := (bin_eq_iff hh').1 (rfl : bin h' a' x = bin h' a' x)
  set k := bin h a x
  set l := bin h' a' x
  set e := a' + (l + 1) * h' with he
  have hey : e < y := by
    by_contra hc
    exact h2 ((bin_eq_iff hh').2 ⟨by linarith, not_lt.1 hc⟩).symm
  have e0 : 0 < e := by linarith [hx.1]
  have e1 : e ≤ 1 := by linarith [hy.2]
  set t := 1 / h' - 1 / h
  set d := a' / h' - a / h
  have h3 : |e / h - a / h - round (e / h - a / h)| ≤ nd d + |t| := by
    change nd (e / h - a / h) ≤ _
    have h4 : e / h - a / h = (d - t * e) + ((l + 1 : ℤ) : ℝ) := by
      simp only [d, t, he]; push_cast; field_simp; ring
    rw [h4, nd_add_int]
    refine (nd_sub _ _).trans ?_
    gcongr
    refine (nd_le_abs _).trans ?_
    rw [abs_mul, abs_of_pos e0]
    exact mul_le_of_le_one_right (abs_nonneg _) e1
  set r := round (e / h - a / h)
  have h5 : |e - (a + r * h)| ≤ h * (nd d + |t|) := by
    calc _ = h * |e / h - a / h - r| := by
          have e2 : e - (a + r * h) = h * (e / h - a / h - r) := by field_simp; ring
          rw [e2, abs_mul, abs_of_pos hh]
      _ ≤ _ := by gcongr
  have near (z : ℝ) (hz : |z - e| ≤ h * (nd d + |t|)) : h' * nd (z / h' - a' / h') ≤
      h * (nd d + |t|) := by
    have h6 := nd_le (z / h' - a' / h') (l + 1)
    calc _ ≤ h' * |z / h' - a' / h' - ((l + 1 : ℤ) : ℝ)| := by gcongr
      _ = |z - e| := by
          have e2 : z - e = h' * (z / h' - a' / h' - ((l + 1 : ℤ) : ℝ)) := by
            push_cast; rw [he]; field_simp; ring
          rw [e2, abs_mul, abs_of_pos hh']
      _ ≤ _ := hz
  rw [abs_le] at h5
  rcases le_or_gt r k with hr | hr
  · left
    refine near x ?_
    have : (r:ℝ) * h ≤ k * h := by gcongr
    rw [abs_le]; constructor <;> linarith [h5.2]
  · right
    refine near y ?_
    have h7 : (k:ℝ) + 1 ≤ r := by exact_mod_cast hr
    have : ((k:ℝ) + 1) * h ≤ r * h := by gcongr
    rw [abs_le]; constructor <;> linarith [h5.1]

theorem rep_mem (hM : 0 < M) (c : Fin M) : ((c:ℝ) + 1) / M ∈ ucell M c ∧
    ((c:ℝ) + 1) / M ∈ Ioc (0:ℝ) 1 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h : ((c:ℝ) + 1) / M ∈ ucell M c := by
    rw [mem_ucell]; exact ⟨by gcongr; linarith, le_rfl⟩
  exact ⟨h, ucell_subset hM c.2 h⟩

/-- **Closeness from above.** -/
theorem same2_upper (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hF0 : 0 ≤ F) (hM : 0 < M) (hh : 0 < h)
    (hh' : 0 < h') (hh1 : h' ≤ 1) (hfit : Fits M h a) :
    same2 (atomP g M) (atomB M h a) (atomB M h a) -
        same2 (atomP g M) (atomB M h a) (atomB M h' a') ≤
      12 * F ^ 2 * h * (h * (nd (a' / h' - a / h) + |1 / h' - 1 / h|) / h' + 1 / (M * h')) := by
  classical
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  set ρ := h * (nd (a' / h' - a / h) + |1 / h' - 1 / h|)
  have hρ : 0 ≤ ρ := mul_nonneg hh.le (add_nonneg (nd_nonneg _) (abs_nonneg _))
  let P (c : Fin M) : Prop := h' * nd (((c:ℝ) + 1) / M / h' - a' / h') ≤ ρ
  let p := atomP g M
  let β := atomB M h a
  have hp (c) : 0 ≤ p c := atomP_nonneg hg c
  have hsplit (c c' : Fin M) (h1 : β c' = β c) (h2 : atomB M h' a' c' ≠ atomB M h' a' c) :
      P c ∨ P c' := by
    have hne : c ≠ c' := fun h => h2 (by rw [h])
    have r1 := (rep_mem hM c).2
    have r2 := (rep_mem hM c').2
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have h4 : ((c:ℝ) + 1) / M < (c' + 1) / M := by
        have : (c:ℝ) < c' := by exact_mod_cast h3
        gcongr
      exact near_of_split hh hh' r1 r2 h4 h1.symm h2.symm
    · have h4 : ((c':ℝ) + 1) / M < (c + 1) / M := by
        have : (c':ℝ) < c := by exact_mod_cast h3
        gcongr
      exact (near_of_split hh hh' r2 r1 h4 h1 h2).symm
  have hq (c) : ∑ c', (if β c' = β c then p c' else 0) ≤ F * h :=
    binP_atoms_le hg hF hF0 hM hh hfit (β c)
  have h1 : same2 p β β - same2 p β (atomB M h' a') ≤ 2 * (F * h * ∑ c, if P c then p c else 0) := by
    rw [same2_diff]
    have h2 (c c' : Fin M) : p c * (if β c' = β c ∧ atomB M h' a' c' ≠ atomB M h' a' c then p c' else 0) ≤
        (if P c then p c else 0) * (if β c' = β c then p c' else 0) +
          (if P c' then p c' else 0) * (if β c = β c' then p c else 0) := by
      have n1 : 0 ≤ (if P c then p c else 0) := by split_ifs; exacts [hp c, le_rfl]
      have n2 : 0 ≤ (if P c' then p c' else 0) := by split_ifs; exacts [hp c', le_rfl]
      by_cases h3 : β c' = β c
      · rw [ite_eq_left h3, ite_eq_left h3.symm]
        by_cases h4 : atomB M h' a' c' ≠ atomB M h' a' c
        · rw [ite_eq_left ⟨h3, h4⟩]
          rcases hsplit c c' h3 h4 with h5 | h5
          · rw [ite_eq_left h5]; exact le_add_of_nonneg_right (mul_nonneg n2 (hp c))
          · rw [ite_eq_left h5, mul_comm]; exact le_add_of_nonneg_left (mul_nonneg n1 (hp c'))
        · rw [ite_eq_right fun h => h4 h.2, mul_zero]
          exact add_nonneg (mul_nonneg n1 (hp c')) (mul_nonneg n2 (hp c))
      · rw [ite_eq_right (fun h : β c' = β c ∧ _ => h3 h.1), ite_eq_right h3,
          ite_eq_right (fun h : β c = β c' => h3 h.symm)]; simp
    have h6 : ∑ c, (if P c then p c else 0) * ∑ c', (if β c' = β c then p c' else 0) ≤
        F * h * ∑ c, if P c then p c else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hq c) (by split_ifs; exacts [hp c, le_rfl])
    calc _ ≤ ∑ c, ∑ c', ((if P c then p c else 0) * (if β c' = β c then p c' else 0) +
          (if P c' then p c' else 0) * (if β c = β c' then p c else 0)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun c' _ => h2 c c'
      _ = 2 * ∑ c, (if P c then p c else 0) * ∑ c', (if β c' = β c then p c' else 0) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm (f := fun c c' => (if P c' then p c' else 0) *
            (if β c = β c' then p c else 0)), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c' _ => by ring
      _ ≤ _ := by gcongr
  set δ := ρ / h' + 1 / (M * h')
  have hδ : 0 ≤ δ := by positivity
  have h7 : ∑ c, (if P c then p c else 0) ≤ F * (6 * δ) := by
    have hs : MeasurableSet {x : ℝ | nd (x / h' - a' / h') ≤ δ} :=
      measurableSet_le (measurable_nd.comp ((measurable_id.div_const _).sub_const _)) measurable_const
    refine (atoms_le_mass hg hM hs fun c hc x hx => ?_).trans ?_
    · have h8 : |x - ((c:ℝ) + 1) / M| ≤ 1 / M := by
        rw [mem_ucell] at hx
        have : ((c:ℝ) + 1) / M = c / M + 1 / M := by ring
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have h9 := nd_add (((c:ℝ) + 1) / M / h' - a' / h') ((x - ((c:ℝ) + 1) / M) / h')
      have e : ((c:ℝ) + 1) / M / h' - a' / h' + (x - ((c:ℝ) + 1) / M) / h' = x / h' - a' / h' := by
        ring
      rw [e] at h9
      have h10 : nd ((x - ((c:ℝ) + 1) / M) / h') ≤ 1 / (M * h') := by
        refine (nd_le_abs _).trans ?_
        rw [abs_div, abs_of_pos hh', ← div_div]
        gcongr
      have h11 : nd (((c:ℝ) + 1) / M / h' - a' / h') ≤ ρ / h' := by
        rw [le_div_iff₀ hh', mul_comm]; exact hc
      change nd (x / h' - a' / h') ≤ δ
      linarith
    · have e : {x : ℝ | nd (x / h' - a' / h') ≤ δ} ∩ Ioc 0 1 =
          {x ∈ Ioc (0:ℝ) 1 | nd (x / h' - a' / h') ≤ δ} := by ext x; exact and_comm
      rw [e]
      have h12 := norm_setIntegral_le_of_norm_le_const (f := g) (μ := volume) (C := F)
        (s := {x ∈ Ioc (0:ℝ) 1 | nd (x / h' - a' / h') ≤ δ})
        ((measure_mono (sep_subset _ _)).trans_lt (measure_Ioc_lt_top (a := (0:ℝ)) (b := 1)))
        fun x _ => by rw [Real.norm_of_nonneg (hg.nonneg x)]; exact hF x
      refine ((le_abs_self _).trans h12).trans ?_
      gcongr
      refine (vol_near hh' (a' / h') hδ).trans ?_
      calc _ = 2 * δ * (1 + 2 * h') := by field_simp
        _ ≤ 2 * δ * (1 + 2 * 1) := by gcongr
        _ = _ := by ring
  refine h1.trans ?_
  calc _ ≤ 2 * (F * h * (F * (6 * δ))) := by gcongr
    _ = _ := by ring

end OracleCount.RegularSecond.LineGap
