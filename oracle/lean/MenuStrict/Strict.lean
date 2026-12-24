module

public import MenuStrict.Block
public import CountGap.Upper
import Mathlib.Tactic

/-! # One more split fraction always helps

If S is a proper subset of T, the risk of the recursive oracle with the fractions T is smaller than
that with the fractions S by a constant, at every phase (`strict_profile`). -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open GeneralPilot HaarRisk CountGap SharpRisk Information

variable {S T : Finset ℝ}

/-! ### Trees with fewer fractions -/

/-- The same tree in a larger menu. -/
def incl (h : S ⊆ T) : Shape S → Shape T
  | .leaf => .leaf
  | .fork p L R => .fork ⟨p.1, h p.2⟩ (incl h L) (incl h R)

theorem incl_knots (h : S ⊆ T) (U : Shape S) (u v : ℝ) : knots (incl h U) u v = knots U u v := by
  induction U generalizing u v with
  | leaf => rfl
  | fork p L R ih jh => rw [incl, knots, knots, ih, jh]

theorem incl_ok (h : S ⊆ T) {a : ℝ → ℝ → ℝ → Prop} (ha : ∀ s ∈ S, ∀ u v, a s u v) (U : Shape S)
    (u v : ℝ) : Ok a (incl h U) u v := by
  induction U generalizing u v with
  | leaf => trivial
  | fork p L R ih jh => exact ⟨ha _ p.2 _ _, ih _ _, jh _ _⟩

/-! ### Telescoping -/

theorem exists_menu (hS : S.Nonempty) (hST : S ⊆ T) (hT : ∀ s ∈ T, s ∈ Ioo (0:ℝ) 1) {p : ℝ}
    (hp : p ∈ T) (hpS : p ∉ S) : ∃ s0 d, Menu S s0 d (S.max' hS) (S.min' hS) p ∧
      ∀ s ∈ T, s0 ≤ s ∧ s ≤ 1-s0 := by
  obtain ⟨t, ht, h1⟩ := T.exists_min_image (fun s => min s (1-s)) ⟨p, hp⟩
  obtain ⟨r, hr, h2⟩ := S.exists_min_image (fun s => |s-p|) hS
  have t0 := hT t ht
  have hs0 : 0 < min t (1-t) := lt_min t0.1 (sub_pos.2 t0.2)
  have hb : ∀ s ∈ T, min t (1-t) ≤ s ∧ s ≤ 1 - min t (1-t) := fun s hs => by
    have h3 := h1 s hs
    exact ⟨h3.trans (min_le_left _ _), by linarith [h3.trans (min_le_right s (1-s))]⟩
  have hrp : 0 < |r-p| := abs_pos.2 (sub_ne_zero.2 fun h => hpS (h ▸ hr))
  refine ⟨min t (1-t), min 1 |r-p|, ⟨hs0, ?_, lt_min one_pos hrp, min_le_left _ _,
    hb _ (hST (S.max'_mem hS)), hb _ (hST (S.min'_mem hS)), hb p hp, fun s hs =>
      ⟨S.min'_le s hs, S.le_max' s hs, (min_le_right _ _).trans (h2 s hs)⟩⟩, hb⟩
  linarith [min_le_left t (1-t), min_le_right t (1-t)]

/-- The menu S everywhere, and p inside the first k blocks. -/
def upTo (S : Finset ℝ) (p D : ℝ) (k : ℕ) : ℝ → ℝ → ℝ → Prop := fun s u v =>
  s ∈ S ∨ (s = p ∧ ∃ i < k, (2*(i:ℝ)+1)*D - D ≤ u ∧ v ≤ (2*(i:ℝ)+1)*D + D)

/-- **The risk at a finite scale.** -/
theorem strict_risk (hS : S.Nonempty) (hST : S ⊂ T) (hs : ∀ s ∈ S, s ∈ Ioo (0:ℝ) 1)
    (ht : ∀ s ∈ T, s ∈ Ioo (0:ℝ) 1) : ∃ κ x₀ : ℝ, 0 < κ ∧ ∀ x ≥ x₀,
      (whiteField ht).risk x + κ ≤ (whiteField hs).risk x := by
  obtain ⟨p, hp, hpS⟩ := Finset.exists_of_ssubset hST
  have hsub := hST.1
  obtain ⟨s0, d, hmenu, hb⟩ := exists_menu hS hsub ht hp hpS
  obtain ⟨D, q, ε, hD, hq, hε, hblock⟩ := block_prob (Ω := ℝ → ℝ) (μ := pathLaw) hmenu
    (S.max'_mem hS) (S.min'_mem hS)
  refine ⟨ε*q/(4*D), log (4*D), by positivity, fun x hx => ?_⟩
  set L := exp x with hL
  have hL0 : 0 < L := exp_pos x
  have hL4 : 4*D ≤ L := (log_le_iff_le_exp (by positivity)).1 hx
  set X : ℝ → (ℝ → ℝ) → ℝ := fun t w => √L * w (t/L)
  have hX : GaussianClock pathLaw X (fun t => L * whiteEnd (t/L)) := scaled_clock hL0
  have hA := scaled_end hL0
  set n := ⌊L/(2*D)⌋₊
  have hn1 : (n:ℝ)*(2*D) ≤ L := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have hn2 : L < ((n:ℝ)+1)*(2*D) := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
  let e (k : ℕ) (w : ℝ → ℝ) : ℝ := low T (upTo S p D k) L fun t => X t w
  have hXm : Measurable fun (w : ℝ → ℝ) t => X t w := Measurable.of_eval hX.measurable
  have e0 (k w) : 0 ≤ e k w := le_ciInf fun U => cost_nonneg ht U.1 hL0
  have em (k) : Measurable (e k) := low_meas.comp hXm
  have ei (k) : Integrable (e k) pathLaw := by
    have h1 := hX.integrable_sq 0 L
    refine ((integrable_const ((L-0)^3/12)).add (h1.div_const (L-0))).mono'
      (em k).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (e0 k w)]
    exact low_le ht hL0 _ (T := .leaf) trivial
  have mono (k w) : e (k+1) w ≤ e k w := le_ciInf fun U => low_le ht hL0 _ (U.2.mono
    fun s u v h => h.imp_right fun ⟨h1, i, hi, h2⟩ => ⟨h1, i, hi.trans (Nat.lt_succ_self _), h2⟩)
  have step (k) (hk : k < n) : ∫ w, e (k+1) w ∂pathLaw + ε*q ≤ ∫ w, e k w ∂pathLaw := by
    have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := by positivity
    have h1 := hblock T hsub hp hb X _ L ((2*(k:ℝ)+1)*D) (upTo S p D k) (upTo S p D (k+1)) hX hA
      (by nlinarith) (by nlinarith) (fun s hs _ _ => .inl hs)
      (fun s u v h => h.imp_right fun ⟨h1, i, hi, h2⟩ =>
        ⟨h1, i, hi.trans (Nat.lt_succ_self _), h2⟩)
      (fun s u v h1 h2 h3 h4 => by
        rcases h4 with h4 | ⟨-, i, hi, h5, h6⟩
        · exact h4
        · have : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
          nlinarith)
      (fun u v h1 h2 => .inr ⟨rfl, k, Nat.lt_succ_self _, h1, h2⟩)
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := pathLaw) (f := fun w => e k w - e (k+1) w)
      (ae_of_all _ fun w => sub_nonneg.2 (mono k w)) ((ei k).sub (ei (k+1))) ε
    rw [integral_sub (ei k) (ei (k+1))] at h2
    have h3 : {w | low T (upTo S p D (k+1)) L (fun t => X t w) + ε ≤
        low T (upTo S p D k) L (fun t => X t w)} = {w | ε ≤ e k w - e (k+1) w} := by
      ext w
      change e (k+1) w + ε ≤ e k w ↔ ε ≤ e k w - e (k+1) w
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    rw [h3] at h1
    have := mul_le_mul_of_nonneg_left h1 hε.le
    linarith
  have tel (k) (hk : k ≤ n) : ∫ w, e k w ∂pathLaw + k*(ε*q) ≤ ∫ w, e 0 w ∂pathLaw := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := step k (by omega)
      push_cast
      linarith
  have r1 := risk_eq hs x
  have r2 := risk_eq ht x
  -- S-trees are allowed from the start
  have b1 : ∫ w, e 0 w ∂pathLaw ≤ L * (whiteField hs).risk x := by
    rw [← r1]
    have hle (w : ℝ → ℝ) : e 0 w ≤ ⨅ U : Shape S, listCost (fun t => √(exp x) * w (t/exp x))
        (exp x) 0 (knots U 0 (exp x)) := by
      refine le_ciInf fun U => ?_
      have := low_le ht hL0 (fun t => X t w) (incl_ok hsub (a := upTo S p D 0)
        (fun s hs _ _ => .inl hs) U 0 L)
      rwa [CountGap.treeCost, incl_knots] at this
    refine integral_mono (ei 0) ?_ hle
    have hm : Measurable fun w : ℝ → ℝ => ⨅ U : Shape S,
        listCost (fun t => √(exp x) * w (t/exp x)) (exp x) 0 (knots U 0 (exp x)) :=
      Measurable.iInf fun U => (treeCost_meas U 0 L).comp hXm
    refine ((integrable_const ((L-0)^3/12)).add ((hX.integrable_sq 0 L).div_const (L-0))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg ((e0 0 w).trans (hle w))]
    exact ciInf_le (f := fun U : Shape S => CountGap.treeCost (fun t => X t w) U 0 L)
      ⟨0, forall_mem_range.2 fun U => cost_nonneg hs U hL0⟩ .leaf
  have b2 : L * (whiteField ht).risk x ≤ ∫ w, e n w ∂pathLaw := by
    rw [← r2]
    have hle (w : ℝ → ℝ) : ⨅ U : Shape T, listCost (fun t => √(exp x) * w (t/exp x))
        (exp x) 0 (knots U 0 (exp x)) ≤ e n w := le_ciInf fun U =>
      ciInf_le (f := fun U : Shape T => CountGap.treeCost (fun t => X t w) U 0 L)
        ⟨0, forall_mem_range.2 fun U => cost_nonneg ht U hL0⟩ U.1
    exact integral_mono_of_nonneg (ae_of_all _ fun w => le_ciInf fun U => cost_nonneg ht U hL0)
      (ei n) (ae_of_all _ hle)
  have h5 := tel n le_rfl
  have h6 : L*(ε*q/(4*D)) ≤ n*(ε*q) := by
    have : L ≤ n*(4*D) := by linarith
    calc _ ≤ n*(4*D)*(ε*q/(4*D)) := by gcongr
      _ = _ := by field_simp
  have : L*((whiteField ht).risk x + ε*q/(4*D)) ≤ L*(whiteField hs).risk x := by
    rw [mul_add]; linarith
  exact le_of_mul_le_mul_left this hL0

/-! ### The limit -/

theorem steps_mono (h : S ⊆ T) : logSteps S ⊆ logSteps T := by
  rintro a ⟨p, hp, ha⟩
  exact ⟨p, h hp, ha⟩

/-- **More fractions, smaller price**, at every phase and by at least a constant κ. -/
theorem strict_profile (hS : S.Nonempty) (hST : S ⊂ T) (hs : ∀ s ∈ S, s ∈ Ioo (0:ℝ) 1)
    (ht : ∀ s ∈ T, s ∈ Ioo (0:ℝ) 1) : ∃ κ : ℝ, 0 < κ ∧ ∀ P Q : ℝ → ℝ,
      FieldProfile (whiteField hs) P → FieldProfile (whiteField ht) Q → ∀ x, Q x + κ ≤ P x := by
  obtain ⟨κ, x₀, hκ, h⟩ := strict_risk hS hST hs ht
  refine ⟨κ, hκ, fun P Q hP hQ x => ?_⟩
  obtain ⟨p, hp⟩ := hS
  set s := -log p with hsd
  have hs0 : 0 < s := neg_pos.2 (log_neg (hs p hp).1 (hs p hp).2)
  have m1 : s ∈ AddSubgroup.closure (logSteps S) := AddSubgroup.subset_closure ⟨p, hp, .inl rfl⟩
  have m2 : s ∈ AddSubgroup.closure (logSteps T) :=
    AddSubgroup.closure_mono (steps_mono hST.1) m1
  have ht1 : Tendsto (fun n : ℕ => x + n*s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hs0)
  have per {R : ℝ → ℝ} (hR : ∀ x, R (x+s) = R x) (n : ℕ) : R (x+n*s) = R x := by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← hR (x+n*s)]; congr 1; push_cast; ring
  have l1 := (hP.limit.comp ht1).add_const (P x)
  have l2 := ((hQ.limit.comp ht1).add_const (Q x)).add_const κ
  simp only [Function.comp_def, per (hP.periods s m1), per (hQ.periods s m2), sub_add_cancel,
    zero_add] at l1 l2
  exact le_of_tendsto_of_tendsto l2 l1 ((ht1.eventually (eventually_ge_atTop x₀)).mono
    fun n hn => h _ hn)

/-- The price of a phase profile is monotone. -/
theorem phase_mono {f P Q : ℝ → ℝ} {κ s t : ℝ} (hf : H1Density f) (hP : Continuous P) (hs : 0 < s)
    (hPs : Function.Periodic P s) (hQ : Continuous Q) (ht : 0 < t) (hQt : Function.Periodic Q t)
    (h : ∀ x, Q x + κ ≤ P x) (m : ℝ) : phaseIntegral Q f m + κ * J f ≤ phaseIntegral P f m := by
  have hv := densityAmp_cont hf
  have int {R : ℝ → ℝ} {r : ℝ} (hR : Continuous R) (hr : 0 < r) (hRr : Function.Periodic R r) :
      IntervalIntegrable (fun x => NodalGrid.price R m (deriv f x) (densityAmp f x ^ 2)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (phasePrice_integrable hR hr hRr hf.ac.intervalIntegrable_deriv.1 hf.sq.1
        (hv.intervalIntegrable 0 1).1 ((hv.pow 2).intervalIntegrable 0 1).1 (Real.log m))
  have h1 := int hP hs hPs
  have h2 := int hQ ht hQt
  have h3 := int (R := fun _ => κ) continuous_const one_pos fun _ => rfl
  rw [← constant_price_integral hf κ m, phaseIntegral, phaseIntegral]
  change _ + ∫ x in (0:ℝ)..1, NodalGrid.price (fun _ => κ) m (deriv f x) (densityAmp f x ^ 2) ≤ _
  rw [← intervalIntegral.integral_add h2 h3]
  refine intervalIntegral.integral_mono_on zero_le_one (h2.add h3) h1 fun x _ => ?_
  rw [NodalGrid.price, NodalGrid.price, NodalGrid.price, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (Real.rpow_nonneg (by positivity) _)

/-- **More fractions always help.** Let S be a proper subset of T. For every density in H¹ that is
not uniform, the risk of the recursive oracle with the fractions T is eventually smaller than that
with the fractions S, by at least κ J(f), where κ depends on S and T alone. -/
theorem strict_price (hS : S.Nonempty) (hST : S ⊂ T) (hs : ∀ s ∈ S, s ∈ Ioo (0:ℝ) 1)
    (ht : ∀ s ∈ T, s ∈ Ioo (0:ℝ) 1) : ∃ κ : ℝ, 0 < κ ∧ ∀ f, H1Density f →
      (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) →
      ∀ᶠ n in atTop, empiricalRisk T f n + κ * J f ≤ empiricalRisk S f n := by
  obtain ⟨c₀, c, hc₀, hc, hk⟩ := exists_uniformKMT
  obtain ⟨κ, hκ, h⟩ := strict_profile hS hST hs ht
  have hT : T.Nonempty := hS.mono hST.1
  obtain ⟨P, cP, hP⟩ := white_profile hs hS
  obtain ⟨Q, cQ, hQ⟩ := white_profile ht hT
  refine ⟨κ/2, by positivity, fun f hf hne => ?_⟩
  have hJ : 0 < J f := J_pos hf hne
  have lim {S : Finset ℝ} (hs : ∀ s ∈ S, s ∈ Ioo (0:ℝ) 1) (hS : S.Nonempty) {P : ℝ → ℝ}
      (cP : Continuous P) (hP : FieldProfile (whiteField hs) P) :
      Tendsto (fun n => empiricalRisk S f n - phaseIntegral P f (widthScale n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_add_sub_cancel, add_zero] using
      (empirical_transfer hf (hk.approximation hc₀ hc hf) hS hs).add
        ((gaussian_phase_limit hf cP hP).comp scale_top)
  have per {S : Finset ℝ} (hs : ∀ s ∈ S, s ∈ Ioo (0:ℝ) 1) {P : ℝ → ℝ}
      (hP : FieldProfile (whiteField hs) P) : ∃ s, 0 < s ∧ Function.Periodic P s := by
    let law := (whiteField hs).delay hP.cut
    obtain ⟨s, h⟩ := law.active
    exact ⟨s, law.pos _ h, hP.periods s (AddSubgroup.subset_closure h)⟩
  obtain ⟨s, s1, s2⟩ := per hs hP
  obtain ⟨t, t1, t2⟩ := per ht hQ
  have hd := (lim hs hS cP hP).sub (lim ht hT cQ hQ)
  rw [sub_zero] at hd
  have hp : -(κ/2*J f) < 0 := neg_neg_of_pos (by positivity)
  filter_upwards [hd.eventually (lt_mem_nhds hp)] with n hn
  have := phase_mono hf cP s1 s2 cQ t1 t2 (h P Q hP hQ) (widthScale n)
  linarith

/-- **One constant each.** If S already has a limit constant, that of T is smaller. -/
theorem strict_constant (hS : S.Nonempty) (hST : S ⊂ T) (hs : ∀ s ∈ S, s ∈ Ioo (0:ℝ) 1)
    (ht : ∀ s ∈ T, s ∈ Ioo (0:ℝ) 1) (hd : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ C C' : ℝ, C' < C ∧ ∀ f, H1Density f →
      Tendsto (empiricalRisk S f) atTop (𝓝 (C * J f)) ∧
      Tendsto (empiricalRisk T f) atTop (𝓝 (C' * J f)) := by
  obtain ⟨c₀, c, hc₀, hc, hk⟩ := exists_uniformKMT
  obtain ⟨κ, hκ, h⟩ := strict_profile hS hST hs ht
  have hT : T.Nonempty := hS.mono hST.1
  have hd' : Dense (AddSubgroup.closure (logSteps T) : Set ℝ) :=
    hd.mono (AddSubgroup.closure_mono (steps_mono hST.1))
  obtain ⟨C, -, hP⟩ := white_constant_profile hs hS hd
  obtain ⟨C', -, hQ⟩ := white_constant_profile ht hT hd'
  refine ⟨C, C', by linarith [h _ _ hP hQ 0], fun f hf => ?_⟩
  have lim {S : Finset ℝ} (hs : ∀ s ∈ S, s ∈ Ioo (0:ℝ) 1) (hS : S.Nonempty) {C : ℝ}
      (hP : FieldProfile (whiteField hs) fun _ => C) :
      Tendsto (empiricalRisk S f) atTop (𝓝 (C * J f)) := by
    have hg := constant_price_limit hf C (gaussian_phase_limit hf continuous_const hP)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (empirical_transfer hf (hk.approximation hc₀ hc hf) hS hs).add (hg.comp scale_top)
  exact ⟨lim hs hS hP, lim ht hT hQ⟩

end OracleCount.MenuStrict
