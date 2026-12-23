module

public import SharpCount.MeshCost

/-! # Refinement of the mesh

Joining q cells of width δ gives a mesh of width D = qδ. A partition of the coarse mesh is a
partition of the fine mesh with the same cost. Its tube mass changes a little, since the tube
kernel is evaluated at more points. `cell_refine` bounds the change on one coarse cell, and
`tiltRisk_refine` gives the resulting bound for the tilted risk. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

section
variable {a δ : ℝ} {W : ℕ → ℝ} {i j p q : ℕ}

/-- Sum over the fine cells, coarse cell by coarse cell. -/
theorem sum_refine (F : ℕ → ℝ) (q : ℕ) {i j : ℕ} (h : i ≤ j) : ∑ x ∈ Finset.Ico (q*i) (q*j), F x =
    ∑ p ∈ Finset.Ico i j, ∑ l ∈ Finset.range q, F (q*p+l) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [Finset.sum_Ico_succ_top h, ← ih, mul_add_one,
      ← Finset.sum_Ico_consecutive F (Nat.mul_le_mul_left q h) (Nat.le_add_right _ q),
      Finset.sum_Ico_eq_sum_range F (q*j), Nat.add_sub_cancel_left]

/-- Variation of the path inside the coarse cell p. -/
def rough (a δ : ℝ) (W : ℕ → ℝ) (q p : ℕ) : ℝ :=
  δ/a^2 * ∑ l ∈ Finset.range q, |W (q*p+l) - W (q*p)|

theorem slp_refine (δ : ℝ) (W : ℕ → ℝ) (q i j : ℕ) :
    slp δ W (q*i) (q*j) = slp (q*δ) (fun p => W (q*p)) i j := by
  unfold slp wid; push_cast; congr 1; ring

/-- The change of the tube mass on one coarse cell. -/
theorem cell_refine (ha : 0 < a) (hδ : 0 < δ) (hq : 0 < q) (h1 : i ≤ p) (h2 : p < j) :
    |∑ l ∈ Finset.range q, tub a δ W (q*i) (q*j) (q*p+l) -
      tub a (q*δ) (fun p => W (q*p)) i j p| ≤
    q*δ/a^2 * (q*δ + 3*cst (q*δ) (fun p => W (q*p)) i j p) + rough a δ W q p := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  set D := q*δ with hD
  have hD0 : 0 < D := by positivity
  set V := fun p => W (q*p) with hV
  set s := slp D V i j with hs
  set α := wid D i p with hα
  set β := wid D p j with hβ
  have hα0 : 0 ≤ α := wid_nonneg hD0 h1
  have hβ0 : D ≤ β := by
    have : (p:ℝ)+1 ≤ j := by exact_mod_cast h2
    rw [hβ, wid]; nlinarith
  have hw : wid D i j = α+β := by rw [hα, hβ, wid_add]
  set E := D*(1+3*(s^2+(α+β)^2/12)) with hE
  have key : ∀ l ∈ Finset.range q, |tub a δ W (q*i) (q*j) (q*p+l) -
      δ * tri a (V p - itp D V i j p - α*β/2)| ≤ δ/a^2*(|W (q*p+l) - W (q*p)| + E) := by
    intro l hl
    have hl1 : (l:ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.1 hl).le
    set e := (l:ℝ)*δ with he
    have he0 : 0 ≤ e := by positivity
    have he1 : e ≤ D := by rw [he, hD]; gcongr
    have w1 : wid δ (q*i) (q*p+l) = α + e := by rw [hα, he, hD, wid, wid]; push_cast; ring
    have w2 : wid δ (q*p+l) (q*j) = β - e := by rw [hβ, he, hD, wid, wid]; push_cast; ring
    have hdiff : (W (q*p+l) - itp δ W (q*i) (q*j) (q*p+l) - (α+e)*(β-e)/2) -
        (V p - itp D V i j p - α*β/2) = (W (q*p+l) - W (q*p)) - s*e - e*(β-α-e)/2 := by
      rw [itp, itp, slp_refine, w1, ← hα, ← hD, ← hV, ← hs]
      simp only [hV]; ring
    have b1 : |s*e| ≤ D*((1+s^2)/2) := by
      rw [abs_mul, abs_of_nonneg he0]
      have : |s| ≤ (1+s^2)/2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
      calc |s| * e ≤ (1+s^2)/2*D := by gcongr
        _ = _ := by ring
    have b2 : |e*(β-α-e)/2| ≤ D*((1+(α+β)^2)/4) := by
      have h3 : |β-α-e| ≤ α+β := abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : α+β ≤ (1+(α+β)^2)/2 := by nlinarith [sq_nonneg (α+β-1)]
      rw [abs_div, abs_mul, abs_of_nonneg he0, abs_two]
      calc e * |β-α-e| / 2 ≤ D*((1+(α+β)^2)/2)/2 := by gcongr; exact h3.trans h4
        _ = _ := by ring
    have b3 : D*((1+s^2)/2) + D*((1+(α+β)^2)/4) ≤ E := by
      rw [hE, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s, sq_nonneg (α+β)]) hD0.le
    unfold tub
    rw [w1, w2, ← mul_sub, abs_mul, abs_of_pos hδ]
    calc _ ≤ δ*(|(W (q*p+l) - itp δ W (q*i) (q*j) (q*p+l) - (α+e)*(β-e)/2) -
          (V p - itp D V i j p - α*β/2)| / a^2) := by gcongr; exact tri_lip ha _ _
      _ ≤ δ*((|W (q*p+l) - W (q*p)| + E)/a^2) := by
        gcongr
        rw [hdiff]
        linarith [abs_sub ((W (q*p+l) - W (q*p)) - s*e) (e*(β-α-e)/2),
          abs_sub (W (q*p+l) - W (q*p)) (s*e)]
      _ = _ := by ring
  have e1 : tub a D V i j p =
      ∑ _l ∈ Finset.range q, δ * tri a (V p - itp D V i j p - α*β/2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, tub, hD]; ring
  rw [e1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    rough, cst, hw, ← hs, hE]
  ring

/-- Tilted cost of the coarse cell with the refinement error. -/
def over (a δ η : ℝ) (W : ℕ → ℝ) (q : ℕ) (i j p : ℕ) : ℝ :=
  til a (q*δ) η (fun p => W (q*p)) i j p + |η| * (q*δ/a^2 *
    (q*δ + 3*cst (q*δ) (fun p => W (q*p)) i j p) + rough a δ W q p)

/-- A step of the coarse mesh, seen on the fine mesh. -/
theorem step_refine (ha : 0 < a) (hδ : 0 < δ) (hq : 0 < q) (η : ℝ) (h : i < j) :
    stepOf (til a δ η W) (q*i) (q*j) ≤ stepOf (over a δ η W q) i j := by
  unfold stepOf
  rw [sum_refine _ q h.le]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_Ico] at hp
  have h1 := cell_refine (W := W) ha hδ hq hp.1 hp.2
  have h2 : ∑ l ∈ Finset.range q, cst δ W (q*i) (q*j) (q*p+l) =
      cst (q*δ) (fun p => W (q*p)) i j p := by
    have h3 : wid δ (q*i) (q*j) = wid (q*δ) i j := by unfold wid; push_cast; ring
    unfold cst
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, slp_refine, h3]; ring
  unfold til over
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, til]
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg η)
  rw [← abs_mul, mul_sub] at h4
  linarith [(abs_le.1 h4).2]

/-- **Refinement for one path.** -/
theorem best_refine (ha : 0 < a) (hδ : 0 < δ) (hq : 0 < q) (η : ℝ) (m : ℕ) :
    best (til a δ η W) 0 (q*m) ≤ best (til a (q*δ) η (fun p => W (q*p))) 0 m +
      |η| * (q*δ/a^2 * ((1+6*(|η|/a))*(m*(q*δ)) + 3*best (cst (q*δ) (fun p => W (q*p))) 0 m) +
        ∑ p ∈ Finset.range m, rough a δ W q p) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  set V := fun p => W (q*p) with hV
  have hD : 0 < q*δ := by positivity
  obtain ⟨π, h1, h2, h3⟩ := exists_best (til a (q*δ) η V) (Nat.zero_le m)
  have h4 : best (til a δ η W) 0 (q*m) ≤ best (over a δ η W q) 0 m := by
    rw [best_zero, best_zero]
    exact (opt_refine _ hq m).trans (opt_mono fun i j h _ => step_refine ha hδ hq η h)
  have h5 := h4.trans (best_le_tot h1 h2 (Nat.zero_le m))
  have h6 : tot (over a δ η W q) π 0 m = tot (til a (q*δ) η V) π 0 m + |η| * (q*δ/a^2 *
      (m*(q*δ) + 3*tot (cst (q*δ) V) π 0 m) + ∑ p ∈ Finset.range m, rough a δ W q p) := by
    simp only [tot, over, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, ← Finset.range_eq_Ico, ← hV, Finset.card_range]
    ring
  have hw : wid (q*δ) 0 m = m*(q*δ) := by unfold wid; push_cast; ring
  have h7 : tot (cst (q*δ) V) π 0 m ≤ best (cst (q*δ) V) 0 m + 2*(|η|/a*(m*(q*δ))) := by
    have e1 := (abs_le.1 (best_til_near ha hD η V (Nat.zero_le m))).2
    have e2 : |η * tot (tub a (q*δ) V) π 0 m| ≤ |η| * (wid (q*δ) 0 m / a) := by
      rw [abs_mul, abs_of_nonneg (tot_tub_nonneg ha hD π 0 m)]
      exact mul_le_mul_of_nonneg_left (tot_tub_le ha hD π (Nat.zero_le m)) (abs_nonneg _)
    have e3 : tot (til a (q*δ) η V) π 0 m =
        tot (cst (q*δ) V) π 0 m + η * tot (tub a (q*δ) V) π 0 m := tot_tilt _ _ _ _ _ _
    have e4 : |η| * (wid (q*δ) 0 m / a) = |η|/a*(m*(q*δ)) := by rw [hw]; ring
    linarith [(abs_le.1 e2).1]
  rw [h6, h3] at h5
  have h8 : q*δ/a^2 * (m*(q*δ) + 3*tot (cst (q*δ) V) π 0 m) ≤ q*δ/a^2 *
      ((1+6*(|η|/a))*(m*(q*δ)) + 3*best (cst (q*δ) V) 0 m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact h5.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add h8 le_rfl) (abs_nonneg η)))

end

/-! ### Means -/

theorem path_group {δ : ℝ} {q : ℕ} (g : ℕ → ℝ) :
    (fun p => path δ g (q*p)) = path (q*δ) (groupSum q g) := by
  funext p
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [path]
  have h := sum_groupSum q g 0 p (Nat.zero_le _)
  rw [mul_zero, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at h
  have h1 : √(q:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'
  rw [path, path, h, Real.sqrt_mul (Nat.cast_nonneg q)]
  field_simp

/-- The variation inside a coarse cell of width D has mean at most D √D / a². -/
theorem rough_mean {a δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) (p : ℕ) :
    Integrable (fun g => rough a δ (path δ g) q p) gaussLaw ∧
      ∫ g, rough a δ (path δ g) q p ∂gaussLaw ≤ q*δ*√(q*δ)/a^2 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  set D := q*δ with hD
  have hs : 0 < √D := Real.sqrt_pos.2 (by positivity)
  have key : ∀ l ∈ Finset.range q, Integrable (fun g => |path δ g (q*p+l) - path δ g (q*p)|)
      gaussLaw ∧ ∫ g, |path δ g (q*p+l) - path δ g (q*p)| ∂gaussLaw ≤ √D := by
    intro l hl
    have hl1 : (l:ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.1 hl).le
    set s := Finset.Ico (q*p) (q*p+l)
    have hb (g : ℕ → ℝ) : |path δ g (q*p+l) - path δ g (q*p)| ≤
        δ/(2*√D) * (∑ x ∈ s, g x)^2 + √D/2 := by
      rw [path_sub δ g (Nat.le_add_right _ _)]
      set X := ∑ x ∈ s, g x
      have h1 : (√δ*X)^2 = δ*X^2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
      have h2 : δ/(2*√D)*X^2 = (√δ*X)^2/(2*√D) := by rw [h1]; ring
      have h3 : |√δ*X| = |√δ*X| * (2*√D)/(2*√D) := by field_simp
      have h4 : √D/2 = (√D)^2/(2*√D) := by field_simp
      rw [h2, h4, ← add_div, h3]
      gcongr
      nlinarith [sq_abs (√δ*X), sq_nonneg (|√δ*X| - √D)]
    have i1 : Integrable (fun g : ℕ → ℝ => δ/(2*√D) * (∑ x ∈ s, g x)^2 + √D/2) gaussLaw :=
      ((gaussLaw_sum_sq_integrable s).const_mul _).add (integrable_const _)
    have i2 : Integrable (fun g => |path δ g (q*p+l) - path δ g (q*p)|) gaussLaw := by
      refine i1.mono' ?_ (ae_of_all _ fun g => ?_)
      · exact ((path_measurable δ _).sub (path_measurable δ _)).norm.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs]; exact hb g
    refine ⟨i2, (integral_mono i2 i1 hb).trans ?_⟩
    rw [integral_add ((gaussLaw_sum_sq_integrable s).const_mul _) (integrable_const _),
      integral_const_mul, gaussLaw_sum_sq, integral_const, probReal_univ, one_smul, Nat.card_Ico,
      Nat.add_sub_cancel_left]
    have h1 : δ/(2*√D)*l ≤ √D/2 := by
      have h2 : δ*l ≤ (√D)^2 := by
        rw [Real.sq_sqrt (by positivity), hD, mul_comm δ]; gcongr
      calc _ = δ*l/(2*√D) := by ring
        _ ≤ (√D)^2/(2*√D) := by gcongr
        _ = _ := by field_simp
    linarith
  refine ⟨(integrable_finsetSum _ fun l hl => (key l hl).1).const_mul _, ?_⟩
  unfold rough
  rw [integral_const_mul, integral_finsetSum _ fun l hl => (key l hl).1]
  calc _ ≤ δ/a^2 * ∑ _l ∈ Finset.range q, √D := by
        gcongr with l hl; exact (key l hl).2
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hD]; ring

/-- Upper bound for the tilted risk on refinements of a grid of width D. -/
def tiltUp (a η D : ℝ) (m : ℕ) : ℝ := tiltRisk a 1 1 D η m + |η| * (D/a^2 *
  ((1+6*(|η|/a))*(m*D) + 3*modelRisk 1 1 D m) + m*(D*√D/a^2))

/-- **Refinement of the mesh.** -/
theorem tiltRisk_refine {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (η : ℝ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    tiltRisk a 1 1 δ η (q*m) ≤ tiltUp a η (q*δ) m := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hD : 0 < q*δ := by positivity
  have hG := groupSum_measurable q
  have comp {F : (ℕ → ℝ) → ℝ} (hF : Integrable F gaussLaw) :
      Integrable (fun g => F (groupSum q g)) gaussLaw ∧
        ∫ g, F (groupSum q g) ∂gaussLaw = ∫ g, F g ∂gaussLaw := by
    have hF' := hF
    rw [← gaussLaw_group hq] at hF'
    refine ⟨hF'.comp_measurable hG, ?_⟩
    conv_rhs => rw [← gaussLaw_group hq]
    exact (integral_map hG.aemeasurable hF'.aestronglyMeasurable).symm
  obtain ⟨i1, e1⟩ := comp (best_til_integrable ha hD η (Nat.zero_le m))
  obtain ⟨i2, e2⟩ := comp (best_cst_integrable hD 0 m)
  have i3 := integrable_finsetSum (Finset.range m) fun p _ => (rough_mean (a := a) hδ hq p).1
  have i4 := ((integrable_const (μ := gaussLaw) ((1+6*(|η|/a))*(m*(q*δ)))).add
    (i2.const_mul 3)).const_mul (q*δ/a^2)
  have hpt (g : ℕ → ℝ) := best_refine (W := path δ g) ha hδ hq η m
  simp only [path_group] at hpt
  rw [tiltRisk_eq hδ, tiltUp, tiltRisk_eq hD, modelRisk_eq hD, ← e1, ← e2]
  refine (integral_mono (best_til_integrable ha hδ η (Nat.zero_le _))
    (i1.add ((i4.add i3).const_mul |η|)) hpt).trans ?_
  refine (integral_add i1 ((i4.add i3).const_mul |η|)).trans_le ?_
  gcongr
  rw [integral_const_mul]
  gcongr
  refine (integral_add i4 i3).trans_le (add_le_add (le_of_eq ?_) ?_)
  · rw [integral_const_mul]
    congr 1
    refine (integral_add (integrable_const _) (i2.const_mul 3)).trans ?_
    rw [integral_const, probReal_univ, one_smul, integral_const_mul]
  · rw [integral_finsetSum _ fun p _ => (rough_mean (a := a) hδ hq p).1]
    calc _ ≤ ∑ _p ∈ Finset.range m, q*δ*√(q*δ)/a^2 :=
          Finset.sum_le_sum fun p _ => (rough_mean hδ hq p).2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end OracleCount.SharpCount.Mesh
