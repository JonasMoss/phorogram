module
public import Penalised.FastScale
import Mathlib.Tactic

/-! Simultaneous prefix budgets at the minimum width and the long-bin cutoff. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter

variable {a A d L w x : ℝ} {f g : ℝ → ℝ} {n : ℕ}

theorem prefix_tail :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n : ℕ} {a A w x L d : ℝ},
    Dens f g → 2 ≤ n → Slopes f a A → 0 < a → 0 < A → 0 < w →
    1 ≤ x → x ≤ n*a*w/2 → 0 < d → 0 < L → exp (-x/2)/w ≤ d/L →
    (law (densLaw f) n).real {X | ¬ PrefixBudget (densLaw f) X w (longPrice a A x) d}
      ≤ 192*B*(4*A/a+1)/L := by
  obtain ⟨B,hB,h⟩ := prefix_bins
  refine ⟨B,hB,?_⟩
  intro f g n a A w x L d hf hn hs ha hA hw hx hv hd hl he
  have := hf.prob
  obtain ⟨R,hp,hi,hm,hall⟩ := h hf hn hs ha hA hw hx hv
  have hprob : (law (densLaw f) n).real {X | d ≤ R X} ≤ 192*B*(4*A/a+1)/L := by
    apply le_of_mul_le_mul_left _ hd
    refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hp) hi _).trans (hm.trans ?_)
    have hB' : 0 < B := by linarith
    have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ 192*B*(4*A/a+1) by positivity)
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [hu]
  refine le_trans ?_ hprob
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hall] with X hX hbad
  by_contra hnot
  apply hbad
  intro S hS hdis
  obtain ⟨Y,hy,hs,hb⟩ := hX S hS hdis
  exact ⟨Y,hy,hs.trans (le_of_not_ge hnot),hb⟩

private theorem short_exp (hd : 0 < d) (hl : 2 ≤ L) (hw : 0 < w)
    (he : d*exp (L/2)*w*L^(1/3:ℝ) = 1) : exp (-(6*L)/2)/w ≤ d/L := by
  have hl' : 0 < L := by linarith
  have h₁ : L ≤ exp L := by linarith [add_one_le_exp L]
  have h₂ : L^(1/3:ℝ) ≤ exp L :=
    (rpow_le_self_of_one_le (by linarith) (by norm_num : (1/3:ℝ) ≤ 1)).trans h₁
  have hu : exp (L/2)*L^(1/3:ℝ)*L ≤ exp (3*L) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) h₁ hl'.le
      (by positivity)).trans ?_
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  rw [show -(6*L)/2 = -(3*L) by ring,exp_neg,inv_eq_one_div]
  field_simp
  have hu' := mul_le_mul_of_nonneg_left hu (mul_pos hd hw).le
  linarith only [hu',congrArg (fun y => y*L) he]

def PrefixOK (f : ℝ → ℝ) (X : Fin n → ℝ) (a A w L d : ℝ) :=
  PrefixBudget (densLaw f) X w (longPrice a A (6*L)) d ∧
  PrefixBudget (densLaw f) X (splitAt d L) (longPrice a A (14*log L)) d

theorem Scales.prefix_bound {w L d : ℕ → ℝ} (h : Scales w L d) (hf : Dens f g)
    (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ PrefixOK f X a A (w n) (L n) (d n)} ≤ B/L n := by
  have := hf.prob
  obtain ⟨B,hB,hb⟩ := prefix_tail
  have hB' : 0 < B := by linarith
  let C := 192*B*(4*A/a+1)
  refine ⟨C+C,by unfold C; positivity,?_⟩
  filter_upwards [h.ready ha hA,h.identity,eventually_ge_atTop 2,
    (h.mass_ratio ha).eventually (eventually_ge_atTop 6)] with n hn hi hn' hv
  have hd := hn.1.count
  have hl : 0 < L n := by linarith [hn.1.large]
  have hw := hn.1.width
  have hs' := hb hf hn' hs ha hA hw (by linarith [hn.1.large] : 1 ≤ 6*L n)
    ((le_div_iff₀ hl).mp hv) hd hl (short_exp hd hn.1.large hw hi.2.2)
  have he : exp (-(14*log (L n))/2)/splitAt (d n) (L n) ≤ d n/L n := by
    rw [show -(14*log (L n))/2 = -((7:ℕ)*log (L n)) by push_cast; ring,
      exp_neg,exp_natCast_mul,exp_log hl]
    unfold splitAt
    field_simp
    norm_num
  have hl' := hb hf hn' hs ha hA (by unfold splitAt; positivity : 0 < splitAt (d n) (L n))
    hn.1.log_min hn.2 hd hl he
  rw [add_div]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hs' hl'))
  intro X hx
  exact or_iff_not_imp_left.mpr fun hn h' => hx ⟨not_not.mp hn,h'⟩

end OracleCount.Penalised.Extreme.Fast
