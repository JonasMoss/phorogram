module
public import Penalised.FastPlace
public import Penalised.FastEligible
public import Penalised.FastInsertedCost
public import Penalised.FastShortBase
public import Penalised.FastSubNoise
import Mathlib.Tactic

/-! Empirical comparison partitions below the critical price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M q s : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem Model.matching_shorts (h : Model f g α M) (hw : Dense w)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hq : 1/2 < q) (hq' : q < 1) : MatchingShorts f α w M q l := by
  have := h.dens.prob
  obtain ⟨C,hC,hbase⟩ := h.short_base hw hq hq'
  obtain ⟨Z,k,hmod⟩ := h.modulus
  obtain ⟨B,hB,hb⟩ := h.regular.residual_bound h.power hmod
  refine ⟨2*C+2,by positivity,?_⟩
  intro ε hε
  let e := min 1 (ε/10)
  have he : 0 < e := lt_min one_pos (by positivity)
  have he' : e ≤ ε/10 := min_le_right _ _
  have he1 : e ≤ 1 := min_le_left _ _
  let A := C*h.V+6*C
  have hV := h.V_nn
  have hA : 0 < A := by unfold A; positivity
  let δ := min (1/100) (e/A)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd' : δ ≤ 1/100 := min_le_left _ _
  have hbudget : δ*(C*h.V+6*C) ≤ e := (le_div_iff₀ hA).mp (min_le_right _ _)
  let Good := fun n (X : Fin n → ℝ) => ∃ D, Valid (w n) D ∧
    sizeTerm α f (d n) D ≤ 2*C+2 ∧
    proxy α q f X (d n) (Λ n) D ≤ Price.benchmark (M^3/12) q + ε
  apply Eventually.filter_mono hl
  change Tendsto (fun n => (μ n).real {X | ¬ Good n X}) atTop (𝓝 0)
  have ht := ((missRate_zero hd).comp hw.gap_top).div_const δ
  rw [zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hbase e he,hw.positive,hw.placement_errors (J := h.J) hB hC hV he hd,
    hw.many_hits h.dens h.means h.a_pos h.A_pos hd hd' hd] with n hp hv herr hhit
  obtain ⟨P,hP,hcard,hsize,hcost⟩ := hp
  obtain ⟨hdn,hl1,hj,herr'⟩ := herr
  have hL := zero_lt_one.trans_le hl1
  have hH : 0 ≤ window w n := by unfold window; positivity
  obtain ⟨K,h0,h1,hwin,hlen,hnum,hmiss⟩ := Bias.eligible hP hv hH (div_pos hL hdn)
  refine le_trans (measureReal_mono ?_) (hhit K hwin)
  intro X hbad hgood
  obtain ⟨G,hG,hfew,x,hx⟩ := hgood
  have hW : Bias.Windows P G x (w n) (window w n) (Λ n/d n) :=
    ⟨hP,hv,hH,fun hz => h0 (hG hz),fun hz => h1 (hG hz),
      fun t ht => ⟨(hx t ht).1,(hx t ht).2.1⟩,fun i hi ht => hlen i hi (hG ht)⟩
  obtain ⟨D,hD,hi⟩ := hW.insert
  obtain ⟨hshift,hskip⟩ := herr' _ (by positivity) hcard
  have hcount : ((P.filter fun i => i.1 ∉ G).card:ℝ) ≤ 1+1/(Λ n/d n)+δ*P.card := by
    refine (hmiss G hG).trans (add_le_add le_rfl (hfew.trans ?_))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnum) hd.le
  have hm := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcount hdn.le) hV).trans hskip
  obtain ⟨hs,hproxy⟩ := h.inserted_cost hW (D := D) hi hdn hL hq hq' hd hd' hB hb
    (X := X) (fun t ht => (hx t ht).2.2) hsize hshift hj hm
  exact hbad ⟨D,hD,by linarith only [hs,he1],
    by linarith only [hproxy,hcost,hbudget,he',hε]⟩

end OracleCount.Penalised.Extreme.Fast
