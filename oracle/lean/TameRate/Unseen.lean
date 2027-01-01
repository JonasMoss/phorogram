import TameRate.Floor

/-! # An interval with few observations

If n P([u,v]) ≤ Λ, then with probability at least e^(-2Λ) there is no observation in [u,v]. Then a histogram has at most
three values there, so it is constant on the first, the middle or the last third. Its loss is at least the bias of one
third (`unseen`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk

variable {f : ℝ → ℝ} {n : ℕ} {u v Λ β : ℝ}

/-- The mass of a bin. -/
theorem law_Ico (h : SDens f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (densLaw f).real (Ico u v) = prim f v - prim f u := by
  have h1 : (Ico u v ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc u v := by
    filter_upwards [Measure.ae_ne volume u, Measure.ae_ne volume v, Measure.ae_ne volume (0:ℝ)] with x a b c
    refine Iff.intro (fun hx : x ∈ Ico u v ∩ Ioc 0 1 => ?_) fun hx : x ∈ Ioc u v => ?_
    · exact ⟨hx.1.1.lt_of_ne (Ne.symm a), hx.1.2.le⟩
    · exact ⟨⟨hx.1.le, hx.2.lt_of_ne b⟩, hu.trans_lt hx.1, hx.2.trans hv⟩
  rw [measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    setLIntegral_congr h1, ← ofReal_integral_eq_lintegral_ofReal (h.int u v).1 (ae_of_all _ h.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg h.nonneg), ← intervalIntegral.integral_of_le huv, h.prim_sub]

/-- No observation in [u,v). -/
def Empty (n : ℕ) (u v : ℝ) : Set (Fin n → ℝ) := Set.pi univ fun _ => (Ico u v)ᶜ

theorem empty_meas : MeasurableSet (Empty n u v) := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico.compl

theorem empty_prob (h : SDens f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hP : prim f v - prim f u ≤ 1/2)
    (hΛ : n * (prim f v - prim f u) ≤ Λ) : Real.exp (-(2*Λ)) ≤ (iidLaw (densLaw f) n).real (Empty n u v) := by
  have := h.prob
  have h0 : 0 ≤ prim f v - prim f u := sub_nonneg.mpr (h.mono huv)
  set P := prim f v - prim f u
  have e : (iidLaw (densLaw f) n).real (Empty n u v) = (1-P)^n := by
    rw [measureReal_def, iidLaw, Empty, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Ico, law_Ico h hu huv hv]
  have h1 : Real.exp (-(2*P)) ≤ 1-P := by
    have h2 := Real.add_one_le_exp (2*P)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h2
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  rw [e]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 n)
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **An interval with few observations.** -/
theorem unseen (h : SDens f) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hP : prim f v - prim f u ≤ 1/2)
    (hΛ : n * (prim f v - prim f u) ≤ Λ) (hβ : 0 ≤ β) (h1 : β ≤ bias f u (u+(v-u)/3))
    (h2 : β ≤ bias f (u+(v-u)/3) (v-(v-u)/3)) (h3 : β ≤ bias f (v-(v-u)/3) v) :
    Floor f n u v (Real.exp (-(2*Λ))*β) := by
  have := h.prob
  have hw := sub_pos.mpr huv
  refine ⟨(Empty n u v).indicator fun _ => β, (integrable_const β).indicator empty_meas,
    ae_of_all _ fun X B hB => ?_, ?_⟩
  · refine indicator_apply_le' (fun hX => ?_) fun _ => part_nonneg huv.le
    rcases two_ends (X := X) (p := u+(v-u)/3) (q := v-(v-u)/3) h hB hu (by linarith) (by linarith) (by linarith) hv
      with h4 | ⟨s, hs, t, ht, k1, k2⟩
    · exact (le_min h1 h3).trans h4
    · exact h2.trans (knots_empty h hB hu hs.1.le hs.2.le (by linarith) ht.1.le ht.2.le hv k1 k2
        fun i => hX i (mem_univ i))
  · rw [integral_indicator_const _ empty_meas, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (empty_prob h hu huv.le hv hP hΛ) hβ

end OracleCount.TameRate
