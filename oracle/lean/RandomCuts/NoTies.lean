import RandomCuts.Longest

/-! # Ties have probability zero

In the local model with slope and height, almost surely no two candidates of a bin are equally good,
and none leaves the cost unchanged. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)

variable {M : ℕ} {a c u u' α β t : ℝ}

/-- The cost of the bin (s,t) with bias α(t-s)³/12 and noise β(w t - w s)²/(t-s). -/
def mix (α β : ℝ) (w : ℝ → ℝ) (s t : ℝ) : ℝ := α*(t-s)^3/12 + β*(w t - w s)^2/(t-s)

theorem eval_meas (t : ℝ) : Measurable fun W : Path => W t :=
  (show Continuous fun W : Path => W t by fun_prop).measurable

/-- A quadratic equation for the increment after t, with coefficients from the past, has no solution. -/
theorem quad_ae (ht : 0 ≤ t) (htc : t < c) (ha : 0 ≤ a) (hat : a ≤ t) (hu : 0 ≤ u) (hut : u ≤ t)
    {A₀ B₀ : ℝ × ℝ × ℝ → ℝ} (hA : Continuous A₀) (hB : Continuous B₀) {C : ℝ} (hC : C ≠ 0) :
    ∀ᵐ W : Path ∂wiener, A₀ (W a, W u, W t) + B₀ (W a, W u, W t) * (W c - W t) + C*(W c - W t)^2 ≠ 0 := by
  have hb := wiener_brownian.toIsPreBrownianReal
  let X : Path → ℝ := fun W => W c - W t
  let Y : Path → ℝ × ℝ × ℝ := fun W => (W a, W u, W t)
  have mX : Measurable X := (eval_meas c).sub (eval_meas t)
  have mY : Measurable Y := (eval_meas a).prodMk ((eval_meas u).prodMk (eval_meas t))
  have ind : IndepFun X Y wiener := by
    let va : Set.Iic (⟨t, ht⟩ : ℝ≥0) := ⟨⟨a, ha⟩, hat⟩
    let vu : Set.Iic (⟨t, ht⟩ : ℝ≥0) := ⟨⟨u, hu⟩, hut⟩
    let vt : Set.Iic (⟨t, ht⟩ : ℝ≥0) := ⟨⟨t, ht⟩, Set.self_mem_Iic⟩
    have m3 : Measurable fun y : Set.Iic (⟨t, ht⟩ : ℝ≥0) → ℝ => (y va, y vu, y vt) := by fun_prop
    let vs : ℝ≥0 := ⟨c-t, by linarith⟩
    have m1 : Measurable fun x : ℝ≥0 → ℝ => x vs := by fun_prop
    have h := (hb.indepFun_shift ⟨t, ht⟩).comp m1 m3
    have e : ((t:ℝ) + (c-t)) = c := by ring
    refine h.congr (ae_of_all _ fun W => ?_) (ae_of_all _ fun W => rfl)
    change W (t + (c-t)) - W t = W c - W t
    rw [e]
  have lX : wiener.map X = gaussianReal 0 (nnDist c t) := (hb.hasLaw_sub ⟨c, ht.trans htc.le⟩ ⟨t, ht⟩).map_eq
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mY.aemeasurable).mp ind
  let S : Set (ℝ × ℝ × ℝ × ℝ) := {p | A₀ p.2 + B₀ p.2 * p.1 + C*p.1^2 = 0}
  have mS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hnull : (wiener.map fun W => (X W, Y W)) S = 0 := by
    have : NullSingletonClass (gaussianReal 0 (nnDist c t)) := nullSingletonClass_gaussianReal (by
      rw [Ne, nnDist_eq_zero]; exact htc.ne')
    rw [hlaw, lX, Measure.prod_apply_symm mS]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    refine (Set.Finite.measure_zero ?_ _)
    let p : Polynomial ℝ := Polynomial.C (A₀ y) + Polynomial.C (B₀ y) * Polynomial.X + Polynomial.C C * Polynomial.X^2
    have hp : p ≠ 0 := by
      intro h
      have : p.coeff 2 = C := by simp [p]
      rw [h, Polynomial.coeff_zero] at this
      exact hC this.symm
    refine (p.rootSet_finite ℝ).subset fun x hx => ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hp, ?_⟩
    have hx : A₀ y + B₀ y * x + C*x^2 = 0 := hx
    simpa [p] using hx
  rw [Measure.map_apply (mX.prodMk mY) mS] at hnull
  exact (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun W h => h

theorem no_tie_keep (hβ : 0 < β) (ha : 0 ≤ a) (h1 : a < u) (h2 : u < c) :
    ∀ᵐ W : Path ∂wiener, mix α β W a u + mix α β W u c ≠ mix α β W a c := by
  have p1 := sub_pos.mpr h1
  have p2 := sub_pos.mpr h2
  have p3 : 0 < c-a := by linarith
  have hC : β/(c-u) - β/(c-a) ≠ 0 := by
    have : β/(c-a) < β/(c-u) := div_lt_div_of_pos_left hβ p2 (by linarith)
    exact (sub_pos.mpr this).ne'
  filter_upwards [quad_ae (t := u) (c := c) (a := a) (u := u) (ha.trans h1.le) h2 ha h1.le (ha.trans h1.le) le_rfl
    (A₀ := fun y => α*(u-a)^3/12 + β*(y.2.2-y.1)^2/(u-a) + α*(c-u)^3/12 - α*(c-a)^3/12 - β*(y.2.2-y.1)^2/(c-a))
    (B₀ := fun y => -(2*β*(y.2.2-y.1)/(c-a))) (by fun_prop) (by fun_prop) hC] with W h e
  refine h ?_
  rw [← sub_eq_zero] at e
  rw [← e]
  unfold mix
  have : W c - W a = (W c - W u) + (W u - W a) := by ring
  rw [this]
  ring

theorem no_tie_two (hβ : 0 < β) (ha : 0 ≤ a) (h1 : a < u) (h2 : u < u') (h3 : u' < c) :
    ∀ᵐ W : Path ∂wiener, mix α β W a u + mix α β W u c ≠ mix α β W a u' + mix α β W u' c := by
  have hC : β/(c-u) - β/(c-u') ≠ 0 := by
    have : β/(c-u) < β/(c-u') := div_lt_div_of_pos_left hβ (by linarith) (by linarith)
    exact (sub_neg.mpr this).ne
  have hu := ha.trans h1.le
  filter_upwards [quad_ae (t := u') (c := c) (a := a) (u := u) (hu.trans h2.le) h3 ha (h1.trans h2).le hu h2.le
    (A₀ := fun y => α*(u-a)^3/12 + β*(y.2.1-y.1)^2/(u-a) + α*(c-u)^3/12 + β*(y.2.2-y.2.1)^2/(c-u) -
      (α*(u'-a)^3/12 + β*(y.2.2-y.1)^2/(u'-a) + α*(c-u')^3/12))
    (B₀ := fun y => 2*β*(y.2.2-y.2.1)/(c-u)) (by fun_prop) (by fun_prop) hC] with W h e
  refine h ?_
  rw [← sub_eq_zero] at e
  rw [← e]
  unfold mix
  have : W c - W u = (W c - W u') + (W u' - W u) := by ring
  rw [this]
  ring

/-- The candidates of every node are different. -/
def Apart (V : Tree (Fin M → ℝ)) : Prop := ∀ v, Function.Injective (V v)

theorem Apart.below {V : Tree (Fin M → ℝ)} (h : Apart V) (b : Bool) : Apart (below b V) := fun v => h (b :: v)

theorem apart_ae : ∀ᵐ V ∂cutLaw M, Apart V := by
  refine all_nodes _ ?_
  rcases M with _ | m
  · exact ae_of_all _ fun U i => i.elim0
  have tie (i j : Fin (m+1)) (hij : j ≠ i) : ∀ᵐ U ∂fracs m, U i ≠ U j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    have h : ∀ᵐ p ∂uniform.prod (Measure.pi fun _ : Fin m => uniform), p.1 ≠ p.2 k := by
      have ms : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k} :=
        measurableSet_eq_fun (by fun_prop) (by fun_prop)
      refine (ae_iff.mpr ?_)
      simp only [ne_eq, not_not]
      rw [Measure.prod_apply_symm ms]
      refine (lintegral_congr fun U' => ?_).trans lintegral_zero
      refine measure_mono_null (t := {U' k}) (fun y hy => hy) ?_
      exact (Measure.restrict_apply_le _ _).trans_eq (Set.Finite.measure_zero (by simp) _) |>.antisymm zero_le
    exact (split_at i).quasiMeasurePreserving.ae h
  have all : ∀ᵐ U ∂fracs m, ∀ i j, j ≠ i → U i ≠ U j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases h : j = i
      · exact ae_of_all _ fun _ h' => absurd h h'
      · exact (tie i j h).mono fun _ h' _ => h'
  filter_upwards [all] with U h i j e
  by_contra hne
  exact h i j (Ne.symm hne) e

/-- Almost every path has no ties. -/
theorem noTie_ae (hβ : 0 < β) (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c : ℝ}, Inside V → Apart V → 0 ≤ a → a < c →
    ∀ᵐ W : Path ∂wiener, NoTie (mix α β W) d V a c := by
  induction d with
  | zero => intro V a c _ _ _ _; exact ae_of_all _ fun _ => trivial
  | succ d ih =>
    intro V a c hV hA ha h
    have hp (i) := place_mem h (hV [] i)
    have k1 : ∀ᵐ W : Path ∂wiener, ∀ i, mix α β W a (place a c (V [] i)) + mix α β W (place a c (V [] i)) c ≠
        mix α β W a c := ae_all_iff.mpr fun i => no_tie_keep hβ ha (hp i).1 (hp i).2
    have k2 : ∀ᵐ W : Path ∂wiener, ∀ i j, i ≠ j →
        mix α β W a (place a c (V [] i)) + mix α β W (place a c (V [] i)) c ≠
          mix α β W a (place a c (V [] j)) + mix α β W (place a c (V [] j)) c := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h' => absurd hij h'
      have hne : place a c (V [] i) ≠ place a c (V [] j) := by
        intro e
        have : (c-a)*V [] i = (c-a)*V [] j := by simpa [place] using e
        exact hij (hA [] (mul_left_cancel₀ (sub_pos.mpr h).ne' this))
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact (no_tie_two hβ ha (hp i).1 hl (hp j).2).mono fun _ h' _ => h'
      · exact (no_tie_two hβ ha (hp j).1 hl (hp i).2).mono fun _ h' _ => h'.symm
    have k3 : ∀ᵐ W : Path ∂wiener, ∀ i, NoTie (mix α β W) d (below false V) a (place a c (V [] i)) ∧
        NoTie (mix α β W) d (below true V) (place a c (V [] i)) c := ae_all_iff.mpr fun i =>
      (ih (hV.below _) (hA.below _) ha (hp i).1).and (ih (hV.below _) (hA.below _) (ha.trans (hp i).1.le) (hp i).2)
    filter_upwards [k1, k2, k3] with W a1 a2 a3 using ⟨a1, a2, a3⟩

end OracleCount.RandomCuts
