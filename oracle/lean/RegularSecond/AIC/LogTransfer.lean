module
public import RegularSecond.AIC.LogBridge

/-! # Simultaneous transfer of the likelihood scores and the loss
See oracle/notes/regular-ranking.md sections 13.2 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

def bridgeZ (f : ℝ → ℝ) (n M m : ℕ) (H : ℕ → ℝ) :=
  ∑ j ∈ range m, pearson (pr f m j) (grid f n M m H j)

def bridgeLoss (f : ℝ → ℝ) (n M m : ℕ) (H : ℕ → ℝ) :=
  (∫ x in (0:ℝ)..1, f x * log (f x)) + base f m + bridgeZ f n M m H

def bridgeScore (f : ℝ → ℝ) (n M m : ℕ) (H : ℕ → ℝ) :=
  -empirical m (grid f n M m H) (pr f m) + (m-1:ℝ)/n - bridgeZ f n M m H

def tracks (f : ℝ → ℝ) (M : ℕ) (X : Fin n → ℝ) (H : ℕ → ℝ) :=
  ∀ m ∈ menu n,
    |kl f m X - bridgeLoss f n M m H| ≤ 4*(n:ℝ)^(-(7/8):ℝ) ∧
    |classical m X - bridgeScore f n M m H| ≤ 7*(n:ℝ)^(-(7/8):ℝ) ∧
    ∀ b : Bool, |ideal f b m X - bridgeScore f n M m H| ≤ 27*(n:ℝ)^(-(7/8):ℝ)

theorem track_close (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → (∀ m ∈ menu n, m ∣ M) →
      ∀ X : Fin n → ℝ, Inside X → (∀ m ∈ menu n, close f m X) →
      ∀ H : ℕ → ℝ, (∀ k, |ecum f M X k - H k| ≤ D*log n) → tracks f M X H := by
  obtain ⟨C,hC,l⟩ := linear_bridge hf hc hb
  filter_upwards [bridge_budget hf hc hb hD,menu_pos,rel_small,calibration hf hc hb,
    log_pow_le 1 (C*D) (p := 1/8) (by norm_num),eventually_gt_atTop 0]
    with n b p s a r hn M hM hd X hx h H e m hm
  have hq : |quadratic f m X - bridgeZ f n M m H| ≤ 2*(n:ℝ)^(-(7/8):ℝ) :=
    quadratic_bridge hf hc hb (p m hm) hn hM (hd m hm) s (b m hm) (h m hm) e
  have hl : |linear f m X - -empirical m (grid f n M m H) (pr f m)| ≤
      (n:ℝ)^(-(7/8):ℝ) := by
    have t : empirical m (grid f n M m (ecum f M X)) (pr f m) =
        empirical m (masses (data m X)) (pr f m) :=
      sum_congr rfl fun j hj => by rw [grid_data hf (p m hm) hn hM (hd m hm) X hj]
    rw [linear,← t,neg_sub_neg,abs_sub_comm]
    refine (l (M := M) (n := n) (p m hm) (mul_nonneg hD.le (log_natCast_nonneg n)) e).trans ?_
    rw [div_le_iff₀ (by positivity),← rpow_add_one (by positivity : (n:ℝ) ≠ 0),
      show -(7/8:ℝ)+1 = 1/8 by norm_num,← mul_assoc]
    simpa using r
  obtain ⟨u,v⟩ := local_scores hf hc hb (p m hm) hn s hx (h m hm)
  have T (i : Bool) : |train i m X + (m-1:ℝ)/n - bridgeScore f n M m H| ≤
      7*(n:ℝ)^(-(7/8):ℝ) := by
    unfold bridgeScore
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (v i)).1,(abs_le.mp (v i)).2,
      (abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hq).1,(abs_le.mp hq).2]
  refine ⟨?_,T false,fun i => ?_⟩
  · unfold kl bridgeLoss
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp u).1,(abs_le.mp u).2,
      (abs_le.mp hq).1,(abs_le.mp hq).2]
  · unfold ideal corrected
    have z := (a m hm).2 i
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (T i)).1,(abs_le.mp (T i)).2,
      (abs_le.mp z).1,(abs_le.mp z).2]

/-- The same Gaussian bridge works for the loss and all three scores.
The refinement can be chosen arbitrarily fine subject to divisibility. -/
theorem transfer (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → (∀ m ∈ menu n, m ∣ M) →
      ∀ E : Set (Fin n → ℝ), ∀ S : Set (ℕ → ℝ), MeasurableSet E → MeasurableSet S →
      (∀ X ∈ E, Inside X → ∀ H, tracks f M X H → H ∈ S) →
      sampleLaw f n E ≤ ENNReal.ofReal (A/(n:ℝ)^18) +
        normalLaw (Fin M) (gcum f n M ⁻¹' S) := by
  obtain ⟨C,k,hC,hk,h⟩ := couple hf
  let D := C + 18/k
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2+C,by positivity,?_⟩
  filter_upwards [track_close hf hc hb hD,all_close hf hc hb,eventually_gt_atTop 0]
    with n t a hn M hM hd E S hE hS imp
  have := hf.isProbability_sample n
  let B := {X : Fin n → ℝ | ∃ m ∈ menu n, ¬close f m X}
  let U := toMeasurable (sampleLaw f n) B
  have bad : sampleLaw f n U ≤ ENNReal.ofReal (2/(n:ℝ)^18) := by
    unfold U
    rw [measure_toMeasurable,← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal a
  let x := 18*log n/k
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg n)) hk.le
  have good := h hn hM x hx (E \ U) S
    (hE.diff (measurableSet_toMeasurable _ _)) hS (by
      intro X e inside H w
      refine imp X e.1 inside H (t M hM hd X inside ?_ H ?_)
      · intro m hm
        by_contra z
        exact e.2 (subset_toMeasurable _ B ⟨m,hm,z⟩)
      · intro i
        exact (w i).trans_eq (by unfold D x; ring))
  have y : C*exp (-k*x) = C/(n:ℝ)^18 := by
    rw [show -k*x = -log ((n:ℝ)^18) by rw [log_pow]; unfold x; push_cast; field_simp,
      exp_neg,exp_log (by positivity),div_eq_mul_inv]
  rw [y] at good
  have sub : E ⊆ U ∪ (E \ U) := by intro X e; exact or_iff_not_imp_left.mpr fun u => ⟨e,u⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add bad good).trans_eq ?_))
  rw [← add_assoc,add_div,ENNReal.ofReal_add (by positivity) (by positivity)]

theorem measurable_bridgeLoss (f : ℝ → ℝ) (n M m : ℕ) :
    Measurable (bridgeLoss f n M m) := by
  unfold bridgeLoss bridgeZ pearson grid inc
  fun_prop

theorem measurable_bridgeScore (f : ℝ → ℝ) (n M m : ℕ) :
    Measurable (bridgeScore f n M m) := by
  unfold bridgeScore empirical bridgeZ pearson grid inc
  fun_prop

end OracleCount.RegularSecond.AIC.LogScore
