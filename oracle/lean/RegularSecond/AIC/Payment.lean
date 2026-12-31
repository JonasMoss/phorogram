module
public import RegularSecond.AIC.Peak

/-! # Integrating the two exceptional sets for a signed tilted improvement
See oracle/notes/regular-ranking.md section 15.3. -/
open Filter MeasureTheory Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {n : ℕ} {S : Contrast}

def pays (f : ℝ → ℝ) (S : Contrast) (t : ℝ) (X : Fin n → ℝ) (z : ℝ) :=
  ∃ k : ℕ, 0 < k ∧ k ≤ n^4 ∧ ∀ m : ℕ, 0 < m → m ≤ n^4 →
    S k X - S m X + t*(lossAt f m X - unitRisk f n) ≤ z

theorem pays.mono {X : Fin n → ℝ} {t a b : ℝ}
    (h : pays f S t X a) (hab : a ≤ b) : pays f S t X b := by
  obtain ⟨k,p,q,w⟩ := h
  exact ⟨k,p,q,fun m u v => (w m u v).trans hab⟩

theorem crude (hf : UnitH1 f f') (hs : EitherScore f S) {t : ℝ} (ht : |t| ≤ 1/4) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      pays f S t X (A*(n:ℝ)^4) := by
  let B := ∫ x, f x ^ 2
  have b : 0 ≤ B := by unfold B; positivity
  refine ⟨10*(1+B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 21] with n hn
  have p : 0 < n := by omega
  have q : 1 ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast p)
  have r : 0 ≤ unitRisk f n := by
    have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1,one_pos⟩⟩
    exact le_ciInf fun m => risk_nonneg _ _ _ _
  have u : unitRisk f n ≤ B+1 := by
    refine (risk_min f n one_pos).trans ?_
    rw [riskAt_eq' hf one_pos p,Nat.cast_one]
    have h := bias_le_sq hf (show 0 < (1:ℕ) from one_pos)
    rw [Nat.cast_one] at h
    have a : 1/(n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast p)
    unfold B at *
    linarith [div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg n)]
  filter_upwards [hf.ae_mem n] with X hx
  refine ⟨1,one_pos,one_le_pow₀ p,fun m hm h => ?_⟩
  obtain ⟨s1,s2⟩ := score_bounds hf hs hn hm X
  have l : 0 ≤ lossAt f m X := loss_nonneg _ _ _ _
  have w : (m:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast h
  have v : t*(lossAt f m X - unitRisk f n) ≤ lossAt f m X + unitRisk f n := by
    nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  unfold B at *
  linarith [loss_energy hf p hm hx,energy_le m X p,
    show 0 ≤ 2*(m:ℝ)/n by positivity, mul_le_mul_of_nonneg_left q b]

theorem benchmark (hf : UnitDensity f f') :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ k ≤ n^4 ∧ excess f n k ≤ unitScale f f' n := by
  filter_upwards [outer_risk hf one_pos (by norm_num : (0:ℝ)<1/8),
    window_near hf.nonuniform (by norm_num : (1:ℝ)/8 < 1/4),near_menu hf.nonuniform,
    menu_le,unitScale_pos hf.toUnitH1] with n o w a l g
  have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1,one_pos⟩⟩
  obtain ⟨⟨k,hk⟩,v⟩ := exists_lt_of_ciInf_lt
    (show unitRisk f n < unitRisk f n + unitScale f f' n by linarith)
  change riskAt f n k < _ at v
  have j := l k (a k (w k (o k hk (by linarith))))
  exact ⟨k,hk,j.trans (Nat.le_self_pow (by decide : 4 ≠ 0) n),by unfold excess; linarith⟩

theorem typical (hf : UnitDensity f f') (hs : EitherScore f S)
    {C t : ℝ} (hc : 0 < C) (ht : |t| ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X → calm f f' C n X →
      pays f S t X ((10*C+2)*unitScale f f' n) := by
  filter_upwards [benchmark hf,d_small hc one_pos,unitScale_pos hf.toUnitH1,
    eventually_gt_atTop 1] with n a b g hn X hx h
  obtain ⟨k,p,q,v⟩ := a
  obtain ⟨d,u,w,r⟩ := score_gain hf.toUnitH1 hs hn
  obtain ⟨i,j⟩ := b d w
  refine ⟨k,p,q,fun m hm hm' => ?_⟩
  rw [r X hx k p m hm t]
  have z : 0 ≤ excess f n m := sub_nonneg.mpr (risk_min f n hm)
  linarith [(gain_bounds hm hm' g h u i ht j).1,
    (gain_bounds p q g h u i (by norm_num : |(0:ℝ)| ≤ 1/4) j).2.1]

theorem cover_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) {c : ℝ} (hc : 0 ≤ c) :
    ∃ Y : Ω → ℝ, Integrable Y μ ∧ (∀ x, 0 ≤ Y x) ∧ (∀ x ∈ E, Y x = c) ∧
      (∫ x, Y x ∂μ) = μ.real E * c := by
  have h := measurableSet_toMeasurable μ E
  refine ⟨(toMeasurable μ E).indicator (fun _ => c), (integrable_const _).indicator h,
    Set.indicator_nonneg (fun _ _ => hc),fun x hx =>
      Set.indicator_of_mem (subset_toMeasurable μ E hx) _,?_⟩
  rw [integral_indicator_const _ h,smul_eq_mul,measureReal_def,measure_toMeasurable]
  rfl

theorem charge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E T : Set Ω) (P : Ω → ℝ → Prop) (hP : ∀ x a b, P x a → a ≤ b → P x b)
    {b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : ∀ᵐ x ∂μ, P x v ∧ (x ∉ E → P x u ∧ (x ∉ T → P x b))) :
    ∃ D : Ω → ℝ, Integrable D μ ∧ (∀ᵐ x ∂μ, P x (D x)) ∧
      (∫ x, D x ∂μ) = b + μ.real E*(v+|b|) + μ.real T*(u+|b|) := by
  obtain ⟨Y,i,y,p,e⟩ := cover_event μ E (add_nonneg hv (abs_nonneg b))
  obtain ⟨Z,j,z,q,r⟩ := cover_event μ T (add_nonneg hu (abs_nonneg b))
  have k : Integrable (fun x => b + Y x) μ := (integrable_const b).add i
  refine ⟨fun x => b + Y x + Z x,k.add j,?_,?_⟩
  · filter_upwards [hw] with x h
    by_cases a : x ∈ E
    · exact hP x _ _ h.1 (by linarith [p x a,z x,neg_le_abs b])
    by_cases c : x ∈ T
    · exact hP x _ _ (h.2 a).1 (by linarith [q x c,y x,neg_le_abs b])
    exact hP x _ _ ((h.2 a).2 c) (by linarith [y x,z x])
  · rw [integral_add k j,integral_add (integrable_const _) i,integral_const,probReal_univ,
      one_smul,e,r]

end OracleCount.RegularSecond.AIC
