import RandomCuts.PruneError

/-! # The best pruning has one limiting constant for each number of candidates -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
variable {m n : ℕ} {l A E : ℝ}

/-- A rare event contributes little if high moments are known. -/
theorem rare {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {X : Ω → ℝ≥0∞} (hX : Measurable X) {B : Set Ω}
    (hB : MeasurableSet B) (hn : 36 ≤ n) (hl : 1 ≤ l) (hA : 0 ≤ A) (hE : 1 ≤ E)
    (h1 : ∫⁻ o, X o^n ∂ρ ≤ ENNReal.ofReal ((A*l^(17/16:ℝ))^n)) (h2 : ρ B ≤ ENNReal.ofReal (E*l^(-(9/8):ℝ))) :
    ∫⁻ o in B, X o ∂ρ ≤ ENNReal.ofReal (A*E*l^(-(1/32):ℝ)) := by
  have l0 : 0 < l := by linarith
  have hn' : (36:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  set q : ℝ := (n:ℝ)/(n-1)
  have hpq : (n:ℝ).HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hq : 1/q = 1-1/n := by simp only [q]; field_simp
  have q0 : 0 < q := hpq.symm.pos
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq hX.aemeasurable (aemeasurable_const.indicator hB : AEMeasurable (B.indicator fun _ => (1:ℝ≥0∞)) ρ)
  have e1 : ∫⁻ o in B, X o ∂ρ = ∫⁻ o, (X * B.indicator fun _ => (1:ℝ≥0∞) : Ω → ℝ≥0∞) o ∂ρ := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun o => ?_
    by_cases ho : o ∈ B <;> simp [ho]
  have e2 : ∫⁻ o, (B.indicator (fun _ => (1:ℝ≥0∞)) o)^q ∂ρ = ρ B := by
    rw [← lintegral_indicator_one hB]
    refine lintegral_congr fun o => ?_
    by_cases ho : o ∈ B <;> simp [ho, q0]
  rw [e1]
  refine h.trans ?_
  rw [e2]
  simp only [ENNReal.rpow_natCast]
  have f1 : (∫⁻ o, X o^n ∂ρ)^(1/(n:ℝ)) ≤ ENNReal.ofReal (A*l^(17/16:ℝ)) := by
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn0, ENNReal.rpow_one]
  have f2 : (ρ B)^(1/q) ≤ ENNReal.ofReal (E*l^(-(35/32):ℝ)) := by
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have t : 1/(n:ℝ) ≤ 1/36 := one_div_le_one_div_of_le (by norm_num) hn'
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul l0.le, hq]
    have g1 : E^(1-1/(n:ℝ)) ≤ E := by
      have := Real.rpow_le_rpow_of_exponent_le hE (show 1-1/(n:ℝ) ≤ 1 by linarith [show 0 ≤ 1/(n:ℝ) by positivity])
      rwa [Real.rpow_one] at this
    have g2 : l^(-(9/8)*(1-1/(n:ℝ))) ≤ l^(-(35/32):ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
    gcongr
  refine (mul_le_mul' f1 f2).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (-(1/32):ℝ) = 17/16 + -(35/32) by norm_num, Real.rpow_add l0]; ring

/-- The sum of the reciprocal gaps. -/
def crowd (U : Fin (m+1) → ℝ) : ℝ≥0∞ := ∑ i, gaps U i

theorem crowd_meas : Measurable (crowd (m := m)) := by
  have := gaps_meas (m := m)
  unfold crowd; fun_prop

theorem crowd_mean (m : ℕ) : ∫⁻ V, crowd (V []) ∂cutLaw (m+1) = ∫⁻ U, crowd U ∂fracs m ∧ ∫⁻ U : Fin (m+1) → ℝ, crowd U ∂fracs m < ∞ := by
  refine ⟨(measurePreserving_eval_infinitePi (fun _ : List Bool => fracs m) []).lintegral_comp crowd_meas, ?_⟩
  unfold crowd
  rw [lintegral_finsetSum _ fun i _ => gaps_meas i]
  exact ENNReal.sum_lt_top.mpr fun i _ => gaps_mean i

theorem bad_meas (l : ℝ) : MeasurableSet {q : Tree (Fin (m+1) → ℝ) × Path | Bad l q.1 q.2} := by
  have hr : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path => q.1 [] := (measurable_pi_apply []).comp measurable_fst
  have hp (i) : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path => place 0 l (q.1 [] i) := by
    have : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path => q.1 [] i := (measurable_pi_apply i).comp hr
    unfold place; fun_prop
  have hg (i) := gain_meas (W := fun q : Tree (Fin (m+1) → ℝ) × Path => q.2) measurable_snd (measurable_const (a := (0:ℝ)))
    (measurable_const (a := l)) (hp i)
  have e : {q : Tree (Fin (m+1) → ℝ) × Path | Bad l q.1 q.2} = ⋃ i, ({q | Mid (q.1 []) i} ∩ ⋃ j, ⋃ _ : j ≠ i,
      {q | gainOf q.2 0 l (place 0 l (q.1 [] i)) ≤ gainOf q.2 0 l (place 0 l (q.1 [] j))}) := by
    ext q; simp [Bad]
  rw [e]
  exact MeasurableSet.iUnion fun i => (hr (mid_meas i)).inter
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_le (hg i) (hg j))

theorem bump_measurable (l u : ℝ) : Measurable fun W : Path => bump W 0 l u := by
  have ev (t : ℝ) : Measurable fun W : Path => W t := ContinuousMap.measurable_eval t
  unfold bump; fun_prop

/-- The bad event is rare. -/
theorem bad_prob (hl : 1 ≤ l) : ((cutLaw (m+1)).prod wiener) {q | Bad l q.1 q.2} ≤
    ENNReal.ofReal (9*(m+1)*(∫⁻ U : Fin (m+1) → ℝ, crowd U ∂fracs m).toReal*l^(-(9/8):ℝ)) := by
  have l0 : 0 < l := by linarith
  set S := ∫⁻ U : Fin (m+1) → ℝ, crowd U ∂fracs m
  have hS : S ≠ ∞ := (crowd_mean m).2.ne
  rw [Measure.prod_apply (bad_meas l)]
  have h : ∀ᵐ V ∂cutLaw (m+1), wiener (Prod.mk V ⁻¹' {q | Bad l q.1 q.2}) ≤
      ENNReal.ofReal (9*(m+1)*l^(-(9/8):ℝ)) * crowd (V []) := by
    filter_upwards [inside_ae] with V hV
    have hb (i) := bump_mean le_rfl (place_mem l0 (hV [] i)).1 (place_mem l0 (hV [] i)).2
    have hn (i) (W : Path) := bump_nonneg (w := W) (place_mem l0 (hV [] i)).1 (place_mem l0 (hV [] i)).2
    have bm (i) := bump_measurable l (place 0 l (V [] i))
    set c := ENNReal.ofReal (l^(-(9/8):ℝ))
    have h1 : wiener (Prod.mk V ⁻¹' {q | Bad l q.1 q.2}) ≤ ∫⁻ W : Path, ∑ i, ∑ j,
        ENNReal.ofReal (5+2*bump W 0 l (place 0 l (V [] i))+2*bump W 0 l (place 0 l (V [] j))) * (c * gaps (V []) i) ∂wiener := by
      rw [← lintegral_indicator_one (measurable_prodMk_left (bad_meas l))]
      refine lintegral_mono fun W => ?_
      by_cases hW : Bad l V W
      · rw [indicator_of_mem (show W ∈ Prod.mk V ⁻¹' {q | Bad l q.1 q.2} from hW)]
        exact bad_le hV hl hW
      · rw [indicator_of_notMem (show W ∉ Prod.mk V ⁻¹' {q | Bad l q.1 q.2} from hW)]; exact zero_le
    refine h1.trans_eq ?_
    have mt (i j) : Measurable fun W : Path => ENNReal.ofReal (5+2*bump W 0 l (place 0 l (V [] i))+2*bump W 0 l (place 0 l (V [] j))) * (c * gaps (V []) i) := by
      have := bm i; have := bm j; fun_prop
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => mt i j]
    have h2 (i j) : ∫⁻ W : Path, ENNReal.ofReal (5+2*bump W 0 l (place 0 l (V [] i))+2*bump W 0 l (place 0 l (V [] j))) * (c * gaps (V []) i) ∂wiener =
        ENNReal.ofReal 9 * (c * gaps (V []) i) := by
      have k1 : Integrable (fun W : Path => 5+2*bump W 0 l (place 0 l (V [] i))) wiener := (integrable_const _).add ((hb i).1.const_mul 2)
      have k2 : Integrable (fun W : Path => 5+2*bump W 0 l (place 0 l (V [] i))+2*bump W 0 l (place 0 l (V [] j))) wiener :=
        k1.add ((hb j).1.const_mul 2)
      rw [lintegral_mul_const _ (by have := bm i; have := bm j; fun_prop), ← ofReal_integral_eq_lintegral_ofReal k2
        (ae_of_all _ fun W => by have := hn i W; have := hn j W; positivity), integral_add k1 ((hb j).1.const_mul 2),
        integral_add (integrable_const _) ((hb i).1.const_mul 2), integral_const_mul, integral_const_mul, (hb i).2, (hb j).2]
      norm_num
    have h3 (i) : ∫⁻ W : Path, ∑ j, ENNReal.ofReal (5+2*bump W 0 l (place 0 l (V [] i))+2*bump W 0 l (place 0 l (V [] j))) * (c * gaps (V []) i) ∂wiener =
        (m+1) * (ENNReal.ofReal 9 * (c * gaps (V []) i)) := by
      rw [lintegral_finsetSum _ fun j _ => mt i j]
      simp [h2]
    simp only [h3]
    rw [crowd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal ((m:ℝ)+1) = (m:ℝ≥0∞)+1 by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]]
    ring
  refine (lintegral_mono_ae h).trans ?_
  have hm : Measurable fun V : Tree (Fin (m+1) → ℝ) => crowd (V []) := crowd_meas.comp (measurable_pi_apply [])
  rw [lintegral_const_mul _ hm, (crowd_mean m).1]
  have e : ENNReal.ofReal (9*(m+1)*l^(-(9/8):ℝ)) * S = ENNReal.ofReal (9*(m+1)*l^(-(9/8):ℝ)*S.toReal) := by
    rw [ENNReal.ofReal_mul (p := 9*((m:ℝ)+1)*l^(-(9/8):ℝ)) (by positivity), ENNReal.ofReal_toReal hS]
  exact e.trans_le (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

theorem zed_std (hl : 0 < l) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∫⁻ W : Path, ENNReal.ofReal ((1+bump W 0 l (place 0 l p))^2) ∂wiener ≤ ENNReal.ofReal (momBound 2 1) := by
  have h := place_mem hl hp
  have hL := zed_lin le_rfl h.1 h.2
  have e : wiener.map (fun W : Path => zed W 0 l (place 0 l p)) = gaussianReal 0 1 := by
    rw [hL.law]
    have : (fun W : Path => zed W 0 l (place 0 l p) * zed W 0 l (place 0 l p)) = fun W : Path => bump W 0 l (place 0 l p) := by
      ext W; rw [← pow_two, zed_sq h.1 h.2]
    rw [this, (bump_mean le_rfl h.1 h.2).2, Real.toNNReal_one]
  refine le_trans (le_of_eq ?_) (normal_mom zero_le_one 2)
  rw [← e, lintegral_map (by fun_prop) hL.meas]
  simp only [zed_sq h.1 h.2]

/-- **The mean error.** -/
theorem prune_error (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ l, 1 ≤ l →
    ∫⁻ p, ENNReal.ofReal |pruned p.1 p.2 0 l - (pruneRule m).mid p.1 p.2 l| ∂wiener.prod (cutLaw (m+1)) ≤
      ENNReal.ofReal (D*l^(-(1/32):ℝ)) := by
  obtain ⟨n, ⟨C, hC, hgrow⟩, hn⟩ := ((mom_growth m (a := 17/16) (by norm_num)).and (eventually_ge_atTop 36)).exists
  have hn1 : 1 ≤ n := by omega
  set s := (∫⁻ U : Fin (m+1) → ℝ, crowd U ∂fracs m).toReal
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  set E := max 1 (9*(m+1)*s)
  set K := max 1 (momBound n (1/12))
  have K1 : 1 ≤ K := le_max_left _ _
  set A := (m+1)*(2*(C+K))
  have hE : 1 ≤ E := le_max_left _ _
  have hq : 0 ≤ momBound 2 1 := by unfold momBound; positivity
  refine ⟨2*(A*E) + momBound 2 1*4*s, by positivity, fun l hl => ?_⟩
  have l0 : 0 < l := by linarith
  have la : 1 ≤ l^(17/16:ℝ) := Real.one_le_rpow hl (by norm_num)
  -- both costs have the same moment bound
  have piece {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : nrm m n (y*l) ≤ ENNReal.ofReal ((C+K)*l^(17/16:ℝ)) := by
    have hyl := mul_pos hy.1 l0
    rcases le_total (y*l) 1 with h | h
    · refine nrm_le hn1 (by positivity) ((mom_bound hyl n).trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 : (y*l)^3/12 ≤ 1/12 := by have := pow_le_one₀ hyl.le h (n := 3); linarith
      calc _ ≤ momBound n (1/12) := momBound_mono h1
        _ ≤ K := le_max_right _ _
        _ ≤ K^n := le_self_pow₀ K1 (by omega)
        _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          nlinarith
    · refine nrm_le hn1 (by positivity) ((hgrow _ h).trans (ENNReal.ofReal_le_ofReal ?_))
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have : (y*l)^(17/16:ℝ) ≤ l^(17/16:ℝ) := Real.rpow_le_rpow hyl.le (mul_le_of_le_one_left l0.le hy.2.le) (by norm_num)
      calc C*(y*l)^(17/16:ℝ) ≤ C*l^(17/16:ℝ) := by gcongr
        _ ≤ _ := by gcongr; linarith
  have rhs : ((m:ℝ≥0∞)+1) * ∫⁻ p, (nrm m n (p*l) + nrm m n ((1-p)*l))^n ∂uniform ≤ ENNReal.ofReal ((A*l^(17/16:ℝ))^n) := by
    have h1 : ∫⁻ p, (nrm m n (p*l) + nrm m n ((1-p)*l))^n ∂uniform ≤ ENNReal.ofReal ((2*(C+K)*l^(17/16:ℝ))^n) := by
      refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((2*(C+K)*l^(17/16:ℝ))^n)) (uniform_ae.mono fun p hp => ?_)).trans (by simp)
      have h2 := add_le_add (piece hp) (piece (y := 1-p) ⟨by linarith [hp.2], by linarith [hp.1]⟩)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
      rw [ENNReal.ofReal_pow (by positivity)]
      exact pow_le_pow_left₀ zero_le (h2.trans_eq (by congr 1; ring)) n
    refine (mul_le_mul_right h1 _).trans ?_
    rw [show ((m:ℝ≥0∞)+1) = ENNReal.ofReal ((m:ℝ)+1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one], ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (m:ℝ)+1 ≤ ((m:ℝ)+1)^n := le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) (by omega)
    calc _ ≤ ((m:ℝ)+1)^n * (2*(C+K)*l^(17/16:ℝ))^n := by gcongr
      _ = _ := by rw [← mul_pow]; congr 1; simp only [A]; ring
  -- swap the two means
  set ρ := (cutLaw (m+1)).prod wiener
  set B := {q : Tree (Fin (m+1) → ℝ) × Path | Bad l q.1 q.2}
  have mB : MeasurableSet B := bad_meas l
  let X : Tree (Fin (m+1) → ℝ) × Path → ℝ≥0∞ := fun q => ENNReal.ofReal (pruned q.2 q.1 0 l)
  let Y : Tree (Fin (m+1) → ℝ) × Path → ℝ≥0∞ := fun q => ENNReal.ofReal ((pruneRule m).mid q.2 q.1 l)
  let Z : Tree (Fin (m+1) → ℝ) × Path → ℝ≥0∞ := fun q => ∑ i, ENNReal.ofReal ((1+bump q.2 0 l (place 0 l (q.1 [] i)))^2) *
    (ENNReal.ofReal (4*l^(-(9/8):ℝ)) * gaps (q.1 []) i)
  have mX : Measurable X := (pruned_meas measurable_snd measurable_fst measurable_const measurable_const).ennreal_ofReal
  have mY : Measurable Y := (((pruneRule m).mid_meas' l).comp measurable_swap).ennreal_ofReal
  have pB : ρ B ≤ ENNReal.ofReal (E*l^(-(9/8):ℝ)) :=
    (bad_prob hl).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))
  have bX : ∫⁻ q, X q^n ∂ρ ≤ ENNReal.ofReal ((A*l^(17/16:ℝ))^n) := by
    rw [lintegral_prod _ (mX.pow_const n).aemeasurable]
    exact (mom_step hn1 l0).trans rhs
  have bY : ∫⁻ q, Y q^n ∂ρ ≤ ENNReal.ofReal ((A*l^(17/16:ℝ))^n) := by
    rw [lintegral_prod _ (mY.pow_const n).aemeasurable]
    refine (sum_step (H := fun V W => Y (V, W)^n) hn1 l0 fun V hV W => ?_).trans rhs
    rcases atBest_cases (Mid (V [])) with ⟨i, _, e⟩ | ⟨_, e⟩
    · have hp := place_mem l0 (hV [] i)
      have e1 : (pruneRule m).mid W V l = pruned W (below false V) 0 (place 0 l (V [] i)) +
        pruned W (below true V) (place 0 l (V [] i)) l := e _ _
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => (ENNReal.ofReal (pruned W (below false V) 0 (place 0 l (V [] j))) +
        ENNReal.ofReal (pruned W (below true V) (place 0 l (V [] j)) l))^n) (fun _ _ => zero_le) (Finset.mem_univ i))
      simp only [Y, e1]
      rw [ENNReal.ofReal_add (pruned_nonneg (hV.below _) hp.1) (pruned_nonneg (hV.below _) hp.2)]
    · have e1 : (pruneRule m).mid W V l = 0 := e _ _
      simp only [Y, e1, ENNReal.ofReal_zero]
      rw [zero_pow (by omega)]; exact zero_le
  have bZ : ∫⁻ V, ∫⁻ W, Z (V, W) ∂wiener ∂cutLaw (m+1) ≤ ENNReal.ofReal (momBound 2 1*4*s*l^(-(1/32):ℝ)) := by
    have hm : Measurable fun V : Tree (Fin (m+1) → ℝ) => crowd (V []) := crowd_meas.comp (measurable_pi_apply [])
    have hZ : ∀ᵐ V ∂cutLaw (m+1), ∫⁻ W, Z (V, W) ∂wiener ≤ ENNReal.ofReal (momBound 2 1*(4*l^(-(9/8):ℝ))) * crowd (V []) := by
      filter_upwards [inside_ae] with V hV
      simp only [Z]
      have mt (i) : Measurable fun W : Path => ENNReal.ofReal ((1+bump W 0 l (place 0 l (V [] i)))^2) := by
        have := bump_measurable l (place 0 l (V [] i)); fun_prop
      rw [lintegral_finsetSum _ fun i _ => (mt i).mul_const _, crowd, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_mul_const _ (mt i), ENNReal.ofReal_mul hq, mul_assoc]
      exact mul_le_mul_left (zed_std l0 (hV [] i)) _
    refine (lintegral_mono_ae hZ).trans ?_
    rw [lintegral_const_mul _ hm, (crowd_mean m).1, ← ENNReal.ofReal_toReal (crowd_mean m).2.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : l^(-(9/8):ℝ) ≤ l^(-(1/32):ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    calc _ = momBound 2 1*4*s*l^(-(9/8):ℝ) := by simp only [s]; ring
      _ ≤ _ := by gcongr
  have mD : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => ENNReal.ofReal |pruned p.1 p.2 0 l - (pruneRule m).mid p.1 p.2 l| :=
    (continuous_abs.measurable.comp ((pruned_meas measurable_fst measurable_snd measurable_const
      measurable_const).sub ((pruneRule m).mid_meas' l))).ennreal_ofReal
  have mXY : Measurable fun q => B.indicator (fun q => X q + Y q) q := (mX.add mY).indicator mB
  rw [lintegral_prod_symm _ mD.aemeasurable]
  have root := measurePreserving_eval_infinitePi (fun _ : List Bool => fracs m) []
  calc _ ≤ ∫⁻ V, (∫⁻ W, B.indicator (fun q => X q + Y q) (V, W) ∂wiener + ∫⁻ W, Z (V, W) ∂wiener) ∂cutLaw (m+1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [inside_ae, root.quasiMeasurePreserving.ae exists_mid] with V hV ⟨i, hi⟩
        have ms : Measurable fun W : Path => B.indicator (fun q => X q + Y q) (V, W) := mXY.comp measurable_prodMk_left
        rw [← lintegral_add_left ms]
        refine lintegral_mono fun W => ?_
        by_cases hW : Bad l V W
        · refine le_trans ?_ le_self_add
          rw [indicator_of_mem (show (V, W) ∈ B from hW)]
          obtain ⟨-, p1, -⟩ := mid_cost (w := W) hV l0 hi
          have p2 := pruned_nonneg (w := W) hV l0
          simp only [X, Y]
          rw [← ENNReal.ofReal_add p2 p1]
          refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩) <;> linarith
        · refine le_trans ?_ le_add_self
          refine (good_le hV hl hi hW).trans ?_
          exact Finset.single_le_sum (f := fun i => ENNReal.ofReal ((1+bump W 0 l (place 0 l (V [] i)))^2) *
            (ENNReal.ofReal (4*l^(-(9/8):ℝ)) * gaps (V []) i)) (fun _ _ => zero_le) (Finset.mem_univ i)
    _ = ∫⁻ q, B.indicator (fun q => X q + Y q) q ∂ρ + ∫⁻ V, ∫⁻ W, Z (V, W) ∂wiener ∂cutLaw (m+1) := by
        rw [lintegral_add_left mXY.lintegral_prod_right', lintegral_prod _ mXY.aemeasurable]
    _ ≤ (ENNReal.ofReal (A*E*l^(-(1/32):ℝ)) + ENNReal.ofReal (A*E*l^(-(1/32):ℝ))) +
        ENNReal.ofReal (momBound 2 1*4*s*l^(-(1/32):ℝ)) := by
        refine add_le_add ?_ bZ
        rw [lintegral_indicator mB, lintegral_add_left mX]
        exact add_le_add (rare mX mB hn hl (by positivity) hE bX pB) (rare mY mB hn hl (by positivity) hE bY pB)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end OracleCount.RandomCuts
