module
public import RegularSecond.AIC.Payment

/-! # Unconditional second-order costs for LSCV and perfect squared-error correction
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {n : ℕ} {S : Contrast}

theorem budget (hf : UnitDensity f f') {A B K ε : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (he : 0 < ε) (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ p q : ℝ, p ≤ K/(n:ℝ)^12 → q ≤ δ →
      let g := unitScale f f' n
      b*g + p*(A*n^4+|b*g|) + q*(B*g+|b*g|) ≤ (b+ε)*unitGain f n := by
  let δ := (ε/4)/(B+|b|)
  have hd : 0 < δ := by unfold δ; positivity
  have z := ((hindsight_unit f f' hf).2.const_mul (b+ε)).eventually_const_lt
    (show b+ε/2 < (b+ε)*1 by linarith)
  obtain ⟨H,_,w⟩ := prices hf.toUnitH1
  refine ⟨δ,hd,?_⟩
  filter_upwards [z,unitScale_pos hf.toUnitH1,w,rate_small hf.toUnitH1 one_pos,
    per_sample hf.toUnitH1 (K*(A+|b|)) (by positivity : 0 < ε/4),
    eventually_ge_atTop 1] with n hn g h r s n1 p q hp hq
  have a : (1:ℝ) ≤ n := by exact_mod_cast n1
  have hn' : 0 < (n:ℝ) := by linarith
  have u : unitScale f f' n ≤ (n:ℝ)^4 :=
    (le_of_mul_le_mul_right h.2.2.2.1 hn').trans (r.2.trans (one_le_pow₀ a))
  have v : p*(A*n^4+|b*unitScale f f' n|) ≤ ε/4*unitScale f f' n := by
    rw [abs_mul,abs_of_pos g]
    calc
      _ ≤ K/(n:ℝ)^12 * ((A+|b|)*n^4) := by
        rw [add_mul A]; gcongr
      _ = K*(A+|b|)/(n:ℝ)^8 := by field_simp
      _ ≤ K*(A+|b|)/(n:ℝ) := by gcongr; exact le_self_pow₀ a (by decide)
      _ ≤ _ := s
  have y : q*(B*unitScale f f' n+|b*unitScale f f' n|) ≤ ε/4*unitScale f f' n := by
    rw [abs_mul,abs_of_pos g,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < B+|b|)).mp hq) g.le
  rw [← mul_div_assoc,lt_div_iff₀ g] at hn
  dsimp only
  linarith

theorem finite_tilt (hf : UnitDensity f f') (hs : EitherScore f S) : finiteTilt f f' S := by
  refine ⟨1/4,by norm_num,fun t ht η he => ?_⟩
  obtain ⟨C,hc,mod⟩ := moderate hf
  change Strong f (calm f f' C) at mod
  obtain ⟨K,hk,k⟩ := mod
  obtain ⟨A,ha,a⟩ := crude hf.toUnitH1 hs ht.le
  let ε := η/4
  have hε : 0 < ε := by unfold ε; positivity
  let b := width f f' t - deviation f f' + 2*ε
  obtain ⟨δ,hd,h⟩ := budget hf ha (by positivity : 0 < 10*C+2) hk (half_pos he) b
  have w := (peaks hf hc hε ht.le).and (peaks hf hc hε (by norm_num : |(0:ℝ)| ≤ 1/4))
  filter_upwards [k,a,h,w.real_lt hd,typical hf hs hc ht.le,
    unitScale_pos hf.toUnitH1,eventually_gt_atTop 1] with n kn an hn wn tn g hn'
  have := hf.isProbability_sample n
  let E := {X : Fin n → ℝ | ¬ calm f f' C n X}
  let T := {X : Fin n → ℝ | ¬ (peak f f' C t ε n X ∧ peak f f' C 0 ε n X)}
  obtain ⟨d,p,q,r⟩ := score_gain hf.toUnitH1 hs hn'
  have u : ∀ᵐ X ∂sampleLaw f n, pays f S t X (A*n^4) ∧ (X ∉ E →
      pays f S t X ((10*C+2)*unitScale f f' n) ∧ (X ∉ T →
      pays f S t X (b*unitScale f f' n))) := by
    filter_upwards [an,hf.toUnitH1.ae_mem n] with X big hx
    refine ⟨big,fun hE => ?_⟩
    have c : calm f f' C n X := not_not.mp hE
    refine ⟨tn X hx c,fun hT => ?_⟩
    have z : peak f f' C t ε n X ∧ peak f f' C 0 ε n X := not_not.mp hT
    obtain ⟨j,hj,hj',v⟩ := (z.2 d p q c).2
    rw [width_zero] at v
    refine ⟨j,hj,hj',fun m hm hm' => ?_⟩
    rw [r X hx j hj m hm t]
    unfold b
    linarith [(z.1 d p q c).1 m hm hm']
  obtain ⟨D,i,v,e⟩ := charge (sampleLaw f n) E T (pays f S t)
    (fun _ _ _ => pays.mono) (by positivity : 0 ≤ (10*C+2)*unitScale f f' n)
    (by positivity : 0 ≤ A*(n:ℝ)^4) u
  refine ⟨D,i,v,e.le.trans ((hn _ _ kn wn.le).trans_eq ?_)⟩
  unfold b width ε
  ring

theorem squared_tilt (hf : UnitDensity f f') (hs : EitherScore f S) :
    squareTilt f f' S := extend_tilt hf hs (finite_tilt hf hs)

theorem squared_costs (hf : UnitDensity f f') :
    squareCost f f' (@lscv) ∧ squareCost f f' (fun {n} => @exactScore n f) := by
  have h : 1 ≤ deviation f f' := one_le_sqrt.mpr
    (by linarith [slopeRatio_nonneg hf.toUnitH1])
  exact ⟨cost_law hf.toUnitH1 h (squared_separated hf)
    (squared_tilt hf (S := @lscv) (.inl fun _ _ => rfl)),
    cost_law hf.toUnitH1 h (squared_separated hf)
    (squared_tilt hf (S := fun {n} => @exactScore n f) (.inr fun _ _ => rfl))⟩

end OracleCount.RegularSecond.AIC
