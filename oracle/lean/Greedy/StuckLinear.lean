import Greedy.StuckTheorem

/-!
# Extra cuts on a bin where the density is linear

Theorem 3, part 2, of oracle/entries/greedy.md, and an example for both parts.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ}

theorem integral_affine (a b u v : ℝ) :
    ∫ x in u..v, (a + b * x) = a * (v - u) + b * (v^2 - u^2) / 2 := by
  have hi : IntervalIntegrable (fun x => b * x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- The target of a line, up to sign. -/
theorem target_line {l r : Cut X} {a b : ℝ} (hlr : l.x < r.x)
    (hf : ∀ x ∈ Icc l.x r.x, f x = a + b * x) {c : Cut X} (hc : c.x ∈ Icc l.x r.x) :
    target f l r c = -(b * (c.x - l.x) * (r.x - c.x) / 2) := by
  have key {v : ℝ} (hv : l.x ≤ v) (hv' : v ≤ r.x) :
      ∫ x in l.x..v, f x = a * (v - l.x) + b * (v^2 - l.x^2) / 2 := by
    have : ∫ x in l.x..v, f x = ∫ x in l.x..v, (a + b * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hv] at hx
      exact hf x ⟨hx.1, hx.2.trans hv'⟩
    rw [this, integral_affine]
  have hw := (sub_pos.mpr hlr).ne'
  rw [target, key hc.1 hc.2, key hlr.le le_rfl]
  field_simp
  ring

theorem line_integrable {l r : Cut X} {a b : ℝ} (hlr : l.x < r.x)
    (hf : ∀ x ∈ Icc l.x r.x, f x = a + b * x) :
    IntervalIntegrable f volume l.x r.x ∧
      IntervalIntegrable (fun x => f x ^ 2) volume l.x r.x := by
  have hc : ContinuousOn f (uIcc l.x r.x) := by
    rw [uIcc_of_le hlr.le]
    exact ContinuousOn.congr (by fun_prop) hf
  exact ⟨hc.intervalIntegrable, (hc.pow 2).intervalIntegrable⟩

/-- Any bound B ≥ 0 for the gain of each cut alone gives the bound 2B for all together. -/
theorem gain_le_of_linear {l r : Cut X} {cs : List (Cut X)} (hcs : Cuts l cs r) {a b B : ℝ}
    (hf : ∀ x ∈ Icc l.x r.x, f x = a + b * x) (hB : 0 ≤ B)
    (h : ∀ c ∈ cs, loss f l [] r - loss f l [c] r ≤ B) :
    loss f l [] r - loss f l cs r ≤ 2 * B := by
  have hlr : l.x < r.x := hcs.lt
  have hw := sub_pos.mpr hlr
  obtain ⟨h1, h2⟩ := line_integrable hlr hf
  let q : Cut X → ℝ := fun c => |b| * (c.x - l.x) * (r.x - c.x) / 2
  have hR := noise_ends (f := f) hlr
  have hin : ∀ c ∈ cs, InBin l r c := fun c hc => .inr (.inr (hcs.mem c hc))
  -- the energy only sees q
  have edge_eq {u v : Cut X} (hu : InBin l r u) (hv : InBin l r v) :
      edge Cut.x (target f l r) (noise f l r) u v = edge Cut.x q (noise f l r) u v := by
    unfold edge
    rw [target_line hlr hf (hu.mem hlr), target_line hlr hf (hv.mem hlr)]
    congr 2
    unfold q
    linear_combination -(((v.x - l.x) * (r.x - v.x) - (u.x - l.x) * (r.x - u.x))^2 / 4) *
      sq_abs b
  have energy_eq (ds : List (Cut X)) : ∀ u, InBin l r u → (∀ c ∈ ds, InBin l r c) →
      energy Cut.x (target f l r) (noise f l r) u ds r = energy Cut.x q (noise f l r) u ds r := by
    induction ds with
    | nil => intro u hu _; exact edge_eq hu (.inr (.inl rfl))
    | cons c ds ih =>
      intro u hu hd
      have hc := hd c (by simp)
      simp only [energy]
      rw [edge_eq hu hc, ih c hc fun d hd' => hd d (List.mem_cons_of_mem _ hd')]
  rw [gain_eq hcs h1 h2, energy_eq cs l (.inl rfl) hin]
  rcases eq_or_ne b 0 with rfl | hb
  · exact (energy_nonpos (S := InBin l r) (fun c _ => by simp [q]) (.inr (.inl rfl)) cs l
      (.inl rfl) hin hcs).trans (by positivity)
  have hb' : 0 < |b| := abs_pos.mpr hb
  have ql : q l = 0 := by simp [q]
  have qr : q r = 0 := by simp [q]
  have hsl (u v : Cut X) (huv : u.x < v.x) :
      slope Cut.x q u v = |b| / 2 * (l.x + r.x - u.x - v.x) := by
    have := (sub_pos.mpr huv).ne'
    unfold slope q
    field_simp
    ring
  let M := 2 * B / (|b| * (r.x - l.x))
  have hM : M * (|b| / 2 * (r.x - l.x)) = B := by unfold M; field_simp
  have hM0 : 0 ≤ M := by unfold M; positivity
  have hpos (c : Cut X) (hc : l.x < c.x ∧ c.x < r.x) : 0 < q c :=
    div_pos (mul_pos (mul_pos hb' (sub_pos.mpr hc.1)) (sub_pos.mpr hc.2)) two_pos
  have hbd (u v : Cut X) (hu : InBin l r u) (hv : InBin l r v) :
      -(r.x - l.x) ≤ l.x + r.x - u.x - v.x ∧ l.x + r.x - u.x - v.x ≤ r.x - l.x := by
    have := hu.mem hlr
    have := hv.mem hlr
    simp only [mem_Icc] at *
    constructor <;> linarith
  have := energy_le (t := Cut.x) (q := q) (R := noise f l r) (S := InBin l r) (M := M) (τ := -B)
    (fun c hc => by
      have := hc.mem hlr
      exact div_nonneg (mul_nonneg (mul_nonneg hb'.le (sub_nonneg.mpr this.1))
        (sub_nonneg.mpr this.2)) two_pos.le)
    (by
      rintro c (rfl | rfl | hc) h'
      exacts [hR.1, hR.2, absurd h' (hpos c hc).ne'])
    (fun u v w _ _ _ huv hvw => by
      rw [hsl u v huv, hsl v w hvw]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (fun u v hu hv huv => by
      rw [hsl u v huv, ← hM, ← mul_neg, ← mul_neg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbd u v hu hv).1 (by positivity)) hM0)
    (r := r) (.inr (.inl rfl)) (by simp [psi, qr, hR.2]) cs l B (.inl rfl)
    (fun c hc => by
      refine ⟨hin c hc, ?_⟩
      have hc' := hcs.mem c hc
      have h3 := h c hc
      rw [gain_eq (increasing_cons.mpr ⟨hc'.1, increasing_nil.mpr hc'.2⟩) h1 h2,
        energy_eq [c] l (.inl rfl) (by simpa using hin c hc),
        energy_single hc'.1 hc'.2 ⟨ql, qr⟩ hR] at h3
      have p1 := sub_pos.mpr hc'.1
      have p2 := sub_pos.mpr hc'.2
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos p1 p2)] at h3
      have hq := hpos c hc'
      have h4 : psi q (noise f l r) c = (q c ^ 2 - noise f l r c ^ 2) / q c := by
        unfold psi; field_simp
      rw [h4, div_le_iff₀ hq]
      have h5 : M * q c = B * ((c.x - l.x) * (r.x - c.x)) / (r.x - l.x) := by
        unfold M q; field_simp
      rw [h5, le_div_iff₀ hw]
      linarith) hcs
    (fun v hv hlv => by
      rw [hsl l v hlv, psi, ql, hR.1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero]
      rw [← hM, mul_comm M]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbd l v (.inl rfl) hv).2 (by positivity)) hM0)
  linarith

/-- **Theorem 3, part 2.** Let f be linear on the bin from l to r. If a finite set of cuts lowers
the loss, then one of these cuts alone gains at least half as much. -/
theorem gain_le_two_mul {l r : Cut X} {cs : List (Cut X)} (hcs : Cuts l cs r) {a b : ℝ}
    (hf : ∀ x ∈ Icc l.x r.x, f x = a + b * x) (h : loss f l cs r < loss f l [] r) :
    ∃ c ∈ cs, loss f l [] r - loss f l cs r ≤ 2 * (loss f l [] r - loss f l [c] r) := by
  have hne : ({c | c ∈ cs} : Set (Cut X)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro he
    have : cs = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
      (Set.ext_iff.mp he c).mp hc
    subst this
    exact lt_irrefl _ h
  obtain ⟨c, hc, hm⟩ := Set.exists_max_image {c | c ∈ cs}
    (fun c => loss f l [] r - loss f l [c] r) (List.finite_toSet cs) hne
  refine ⟨c, hc, ?_⟩
  by_cases h0 : 0 ≤ loss f l [] r - loss f l [c] r
  · exact gain_le_of_linear hcs hf h0 hm
  · have := gain_le_of_linear hcs hf le_rfl fun d hd => (hm d hd).trans (not_le.mp h0).le
    linarith

theorem gain_single {l c r : Cut X} (h1 : l.x < c.x) (h2 : c.x < r.x)
    (i1 : IntervalIntegrable f volume l.x r.x)
    (i2 : IntervalIntegrable (fun x => f x ^ 2) volume l.x r.x) :
    loss f l [] r - loss f l [c] r = (r.x - l.x) / ((c.x - l.x) * (r.x - c.x)) *
      (target f l r c ^ 2 - noise f l r c ^ 2) := by
  rw [gain_eq (increasing_cons.mpr ⟨h1, increasing_nil.mpr h2⟩) i1 i2,
    energy_single h1 h2 (target_ends (h1.trans h2)) (noise_ends (h1.trans h2))]

/-- An example for part 1: with f = 1/2 + x on [0,1] and a single observation inside,
wherever it is, no single cut helps. So no finite set of cuts helps. -/
theorem one_observation {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) {l r : Cut [y]} (hl : l.x = 0)
    (hr : r.x = 1) :
    (∀ c : Cut [y], l.x < c.x → c.x < r.x →
      loss (fun x => 1/2 + x) l [] r < loss (fun x => 1/2 + x) l [c] r) ∧
    ∀ cs, Cuts l cs r → loss (fun x => 1/2 + x) l [] r ≤ loss (fun x => 1/2 + x) l cs r := by
  have hlr : l.x < r.x := by rw [hl, hr]; norm_num
  have hf : ∀ x ∈ Icc l.x r.x, (fun x : ℝ => 1/2 + x) x = 1/2 + 1 * x := by simp
  obtain ⟨i1, i2⟩ := line_integrable hlr hf
  have hlk : l.k = 0 := by
    have := l.above
    simpa [hl, hy.1] using this
  have hrk : r.k = 1 := by
    have h1 := r.below
    have h2 := r.above
    simp [hr, hy.2, hy.2.le] at h1 h2
    omega
  have key : ∀ c : Cut [y], l.x < c.x → c.x < r.x →
      loss (fun x => 1/2 + x) l [] r < loss (fun x => 1/2 + x) l [c] r := by
    intro c h1 h2
    have hg := gain_single h1 h2 i1 i2
    have hw : 0 < (r.x - l.x) / ((c.x - l.x) * (r.x - c.x)) :=
      div_pos (sub_pos.mpr hlr) (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))
    have hk : c.k = 0 ∨ c.k = 1 := by
      have h3 := c.above
      have h4 : [y].countP (fun z => z ≤ c.x) ≤ [y].length := List.countP_le_length
      simp only [List.length_singleton] at h4
      omega
    rw [← sub_neg, hg]
    refine mul_neg_of_pos_of_neg hw ?_
    have e (v : ℝ) : ∫ x in (0:ℝ)..v, (1/2 + x) = 1/2 * v + v^2/2 := by
      simpa using integral_affine (1/2) 1 0 v
    rw [hl] at h1
    rw [hr] at h2
    simp only [target, noise, hl, hr, hlk, hrk, e, List.length_singleton]
    rcases hk with hk | hk <;> rw [hk] <;> push_cast
    · nlinarith [mul_pos h1 h1, mul_pos (mul_pos h1 h1) h1]
    · nlinarith [mul_pos (sub_pos.mpr h2) (sub_pos.mpr h2), mul_pos h1 (sub_pos.mpr h2),
        mul_pos (mul_pos (sub_pos.mpr h2) (sub_pos.mpr h2)) h1]
  refine ⟨key, fun cs hcs => stuck_of_monotone (.inl fun a _ b _ hab => ?_)
    (fun c h1 h2 => (key c h1 h2).le) hcs⟩
  simpa using hab

end GreedyStuck
