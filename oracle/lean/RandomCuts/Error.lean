import RandomCuts.Bump

/-! # Greedy splitting almost always takes the middle candidate in a long bin

`forced` cuts [0,l] at the candidate nearest the middle, whatever the noise, and then goes on
greedily. Its cost differs from the greedy cost by O(l^(3/4)) in the mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
variable {m : ℕ} {w : ℝ → ℝ} {l : ℝ}

/-- Greedy splitting after a first cut at the candidate nearest the middle. -/
def forced (w : ℝ → ℝ) (V : Tree (Fin (m+1) → ℝ)) (l : ℝ) : ℝ :=
  atBest (Mid (V [])) (fun i => final w (below false V) 0 (place 0 l (V [] i)) +
    final w (below true V) (place 0 l (V [] i)) l) 0

/-- The reciprocal gaps between candidate i and the others. -/
def gaps (U : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ≥0∞ :=
  spike (U i*(1-U i)) + ∑ j ∈ Finset.univ.erase i, spike (gap (U i) (U j))

/-- A bound for the error at one path. -/
def errBound (w : ℝ → ℝ) (U : Fin (m+1) → ℝ) (l : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((w l - w 0)^2/(l-0)) + ∑ i, (ENNReal.ofReal (bump w 0 l (place 0 l (U i))) +
    ENNReal.ofReal (l^(3/4:ℝ) * (1+bump w 0 l (place 0 l (U i)))) * gaps U i)

theorem near_big {x b : ℝ} (hx : 0 < x) (hl : 0 < l) (h : x*l^3 ≤ 4*b) :
    ENNReal.ofReal (l^3/12) ≤ ENNReal.ofReal (l^(3/4:ℝ) * (1+b)) * spike x := by
  have hb : 0 ≤ b := by have : 0 < x*l^3 := by positivity
                        linarith
  rw [spike, abs_of_pos hx, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : l^3 * x^(3/4:ℝ) = l^(3/4:ℝ) * (x*l^3)^(3/4:ℝ) := by
    rw [Real.mul_rpow hx.le (by positivity), ← Real.rpow_natCast l 3, ← Real.rpow_mul hl.le]
    rw [show ((3:ℕ):ℝ) = 3/4 + ((3:ℕ):ℝ)*(3/4) by norm_num, Real.rpow_add hl]
    ring_nf
  have h1 : (x*l^3)^(3/4:ℝ) ≤ 12*(1+b) := by
    have p : 0 ≤ x*l^3 := by positivity
    rcases le_total (x*l^3) 1 with h1 | h1
    · linarith [Real.rpow_le_one p h1 (show (0:ℝ) ≤ 3/4 by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_le h1 (show (3/4:ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this; linarith
  have h2 : 0 < x^(3/4:ℝ) := by positivity
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ h2]
  have h3 : 0 < l^(3/4:ℝ) := by positivity
  nlinarith

theorem place_zero (p : ℝ) : place 0 l p = p*l := by unfold place; ring

theorem gap_mid {U : Fin (m+1) → ℝ} {i j : Fin (m+1)} (h : Mid U i) (hj : j ≠ i) : 0 < gap (U i) (U j) := by
  have := sq_lt_sq.mpr (h j hj)
  unfold gap; nlinarith

theorem error_le {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hl : 0 < l) {i : Fin (m+1)} (hi : Mid (V []) i) :
    ENNReal.ofReal |final w V 0 l - forced w V l| ≤ errBound w (V []) l := by
  have hp (j) := place_mem hl (hV [] j)
  have hb (j) : 0 ≤ bump w 0 l (place 0 l (V [] j)) := bump_nonneg (hp j).1 (hp j).2
  have hf : forced w V l = final w (below false V) 0 (place 0 l (V [] i)) +
    final w (below true V) (place 0 l (V [] i)) l := atBest_mid hi _ _
  have ha (j) := after_eq (w := w) (a := 0) (c := l) (p := V [] j)
  simp only [sub_zero] at ha
  have hl3 : 0 < l^3 := by positivity
  set b := bump w 0 l (place 0 l (V [] i))
  -- the error is at most the cost before the cut and the noise of the cut
  have big : |final w V 0 l - forced w V l| ≤ (w l - w 0)^2/(l-0) + b + l^3/12 := by
    have h1 := final_nonneg (w := w) hV hl
    have h2 := final_le (w := w) hV hl
    have h3 := final_nonneg (w := w) (hV.below false) (hp i).1
    have h4 := final_nonneg (w := w) (hV.below true) (hp i).2
    have h5 := final_le (w := w) (hV.below false) (hp i).1
    have h6 := final_le (w := w) (hV.below true) (hp i).2
    have h7 := ha i
    have h8 : 0 ≤ l^3*(V [] i*(1-V [] i)) := by
      have := (hV [] i).1
      have := sub_nonneg.mpr (hV [] i).2.le
      positivity
    have h9 : cost w 0 l = l^3/12 + (w l - w 0)^2/(l-0) := by unfold cost; rw [sub_zero]
    unfold after at h7
    have := hb i
    rw [hf, abs_le]
    constructor <;> linarith
  have total : ENNReal.ofReal ((w l - w 0)^2/(l-0)) + (ENNReal.ofReal b +
      ENNReal.ofReal (l^(3/4:ℝ) * (1+b)) * gaps (V []) i) ≤ errBound w (V []) l :=
    add_le_add le_rfl (Finset.single_le_sum (f := fun j => ENNReal.ofReal (bump w 0 l (place 0 l (V [] j))) +
      ENNReal.ofReal (l^(3/4:ℝ) * (1+bump w 0 l (place 0 l (V [] j)))) * gaps (V []) j)
      (fun _ _ => zero_le) (Finset.mem_univ i))
  have finish (h : ENNReal.ofReal (l^3/12) ≤ ENNReal.ofReal (l^(3/4:ℝ) * (1+b)) * gaps (V []) i) :
      ENNReal.ofReal |final w V 0 l - forced w V l| ≤ errBound w (V []) l := by
    refine le_trans ?_ total
    refine (ENNReal.ofReal_le_ofReal big).trans ?_
    have h1 : 0 ≤ (w l - w 0)^2/(l-0) := by rw [sub_zero]; positivity
    rw [ENNReal.ofReal_add (add_nonneg h1 (hb i)) (by positivity), ENNReal.ofReal_add h1 (hb i), add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl h)
  by_cases n0 : V [] i*(1-V [] i)*l^3 ≤ 4*b
  · refine finish ((near_big (mul_pos (hV [] i).1 (sub_pos.mpr (hV [] i).2)) hl n0).trans ?_)
    exact mul_le_mul_right (le_self_add) _
  by_cases n1 : ∃ j, j ≠ i ∧ gap (V [] i) (V [] j)*l^3 ≤ 4*b
  · obtain ⟨j, hj, h⟩ := n1
    refine finish ((near_big (gap_mid hi hj) hl h).trans (mul_le_mul_right ?_ _))
    exact (Finset.single_le_sum (f := fun j => spike (gap (V [] i) (V [] j))) (fun _ _ => zero_le)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)).trans le_add_self
  -- otherwise the greedy cut is the middle candidate
  push Not at n0 n1
  have better (j) (hj : j ≠ i) : after w 0 l (place 0 l (V [] i)) < after w 0 l (place 0 l (V [] j)) := by
    have := n1 j hj
    have := hb j
    rw [ha i, ha j]
    unfold gap at *
    nlinarith
  have gain : after w 0 l (place 0 l (V [] i)) < cost w 0 l := by rw [ha i]; nlinarith
  have hB : Best w 0 l (V []) i := ⟨gain, fun j => by
    by_cases h : j = i
    · rw [h]
    · exact (better j h).le⟩
  have : final w V 0 l = forced w V l := by
    rw [hf, final_step hV hl]
    rcases atBest_cases (Best w 0 l (V [])) with ⟨j, hj, e⟩ | ⟨hn, _⟩
    · have : j = i := by
        by_contra h
        exact absurd (hj.2 i) (not_le.mpr (better j h))
      rw [e, this]
    · exact absurd hB (hn i)
  rw [this, sub_self, abs_zero, ENNReal.ofReal_zero]
  exact zero_le

theorem gaps_meas (i : Fin (m+1)) : Measurable fun U : Fin (m+1) → ℝ => gaps U i := by
  unfold gaps gap
  fun_prop

theorem gaps_mean (i : Fin (m+1)) : ∫⁻ U, gaps U i ∂fracs m < ∞ := by
  unfold gaps
  rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ fun j _ => by unfold gap; fun_prop]
  refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.sum_lt_top.mpr fun j hj => ?_⟩
  · have := (measurePreserving_eval (fun _ : Fin (m+1) => uniform) i).lintegral_comp
      (f := fun u => spike (u*(1-u))) (by fun_prop)
    exact this.trans_lt edge_spike
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
    have hm : Measurable fun p : ℝ × (Fin m → ℝ) => spike (gap p.1 (p.2 k)) := by unfold gap; fun_prop
    have e := (split_at i).lintegral_comp hm
    refine lt_of_eq_of_lt ?_ gap_spike
    refine Eq.trans e ?_
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun u => ?_
    exact (measurePreserving_eval (fun _ : Fin m => uniform) k).lintegral_comp
      (f := fun v => spike (gap u v)) (by unfold gap; fun_prop)

/-- The mean over the path, for given fractions. -/
theorem errBound_path {U : Fin (m+1) → ℝ} (hU : ∀ i, U i ∈ Ioo (0:ℝ) 1) (hl : 0 < l) :
    ∫⁻ W : Path, errBound W U l ∂wiener = 1 + ∑ i, (1 + ENNReal.ofReal (l^(3/4:ℝ)*2) * gaps U i) := by
  have ev (t : ℝ) : Measurable fun W : Path => W t := ContinuousMap.measurable_eval t
  have bm (u : ℝ) : Measurable fun W : Path => bump W 0 l u := by unfold bump; fun_prop
  have h0 := inc_sq le_rfl hl
  have hi (i) := bump_mean le_rfl (place_mem hl (hU i)).1 (place_mem hl (hU i)).2
  have hn (i) (W : Path) := bump_nonneg (w := W) (place_mem hl (hU i)).1 (place_mem hl (hU i)).2
  have hsum (i) : ∫⁻ W : Path, (ENNReal.ofReal (bump W 0 l (place 0 l (U i))) +
      ENNReal.ofReal (l^(3/4:ℝ) * (1+bump W 0 l (place 0 l (U i)))) * gaps U i) ∂wiener =
      1 + ENNReal.ofReal (l^(3/4:ℝ)*2) * gaps U i := by
    have i1 : Integrable (fun W : Path => l^(3/4:ℝ) * (1+bump W 0 l (place 0 l (U i)))) wiener :=
      ((integrable_const 1).add (hi i).1).const_mul _
    rw [lintegral_add_left ((bm _).ennreal_ofReal), lintegral_mul_const _ (by have := bm (place 0 l (U i)); fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal (hi i).1 (ae_of_all _ (hn i)), (hi i).2, ENNReal.ofReal_one,
      ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun W => by have := hn i W; positivity),
      integral_const_mul]
    congr 4
    refine (integral_add (integrable_const 1) (hi i).1).trans ?_
    rw [(hi i).2, integral_const, probReal_univ]; norm_num
  unfold errBound
  rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ fun i _ => by have := bm (place 0 l (U i)); fun_prop,
    ← ofReal_integral_eq_lintegral_ofReal h0.1 (ae_of_all _ fun W => by positivity), h0.2, ENNReal.ofReal_one]
  simp only [hsum]

theorem forced_meas (l : ℝ) : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => forced p.1 p.2 l := by
  have hr : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => p.2 [] := (measurable_pi_apply []).comp measurable_snd
  have hp (i) : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => place 0 l (p.2 [] i) := by
    have : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => p.2 [] i := (measurable_pi_apply i).comp hr
    unfold place; fun_prop
  exact atBest_meas (fun i => hr (mid_meas i)) (fun i =>
    (final_meas measurable_fst ((below_meas _).comp measurable_snd) measurable_const (hp i)).add
      (final_meas measurable_fst ((below_meas _).comp measurable_snd) (hp i) measurable_const)) measurable_const

/-- **The mean error.** -/
theorem forced_error (m : ℕ) : ∃ D : ℝ, ∀ l ≥ 1,
    ∫⁻ p, ENNReal.ofReal |final p.1 p.2 0 l - forced p.1 p.2 l| ∂wiener.prod (cutLaw (m+1)) ≤
      ENNReal.ofReal (D * l^(3/4:ℝ)) := by
  set σ := ∑ i : Fin (m+1), ∫⁻ U, gaps U i ∂fracs m
  have hσ : σ ≠ ∞ := (ENNReal.sum_lt_top.mpr fun i _ => gaps_mean i).ne
  refine ⟨1 + (m+1) + 2*σ.toReal, fun l hl => ?_⟩
  have l0 : 0 < l := by linarith
  have hm : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => ENNReal.ofReal |final p.1 p.2 0 l - forced p.1 p.2 l| :=
    (continuous_abs.measurable.comp ((final_meas measurable_fst measurable_snd measurable_const
      measurable_const).sub (forced_meas l))).ennreal_ofReal
  have root := measurePreserving_eval_infinitePi (fun _ : List Bool => fracs m) []
  rw [lintegral_prod_symm _ hm.aemeasurable]
  have gm : Measurable fun U : Fin (m+1) → ℝ => 1 + ∑ i, (1 + ENNReal.ofReal (l^(3/4:ℝ)*2) * gaps U i) := by
    have := gaps_meas (m := m)
    fun_prop
  calc _ ≤ ∫⁻ V, (1 + ∑ i, (1 + ENNReal.ofReal (l^(3/4:ℝ)*2) * gaps (V []) i)) ∂cutLaw (m+1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [inside_ae, root.quasiMeasurePreserving.ae exists_mid] with V hV ⟨i, hi⟩
        rw [← errBound_path (hV []) l0]
        exact lintegral_mono fun W => error_le hV l0 hi
    _ = ∫⁻ U, (1 + ∑ i, (1 + ENNReal.ofReal (l^(3/4:ℝ)*2) * gaps U i)) ∂fracs m := root.lintegral_comp gm
    _ = 1 + ((m+1:ℕ) + ENNReal.ofReal (l^(3/4:ℝ)*2) * σ) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun i _ => by have := gaps_meas (m := m); fun_prop]
        congr 1
        have (i : Fin (m+1)) : ∫⁻ U, (1 + ENNReal.ofReal (l^(3/4:ℝ)*2) * gaps U i) ∂fracs m =
            1 + ENNReal.ofReal (l^(3/4:ℝ)*2) * ∫⁻ U, gaps U i ∂fracs m := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ (gaps_meas i)]; simp
        simp only [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [σ]
    _ = ENNReal.ofReal (1 + ((m+1) + l^(3/4:ℝ)*2*σ.toReal)) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := l^(3/4:ℝ)*2) (by positivity), ENNReal.ofReal_toReal hσ, ENNReal.ofReal_one]
        congr 2
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ l^(3/4:ℝ) := Real.one_le_rpow hl (by norm_num)
        have : 1+((m:ℝ)+1) ≤ (1+((m:ℝ)+1)) * l^(3/4:ℝ) := le_mul_of_one_le_right (by positivity) h1
        linarith

end OracleCount.RandomCuts
