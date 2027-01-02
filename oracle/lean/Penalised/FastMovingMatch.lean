module
public import Penalised.FastPlace
public import Penalised.FastEligible
public import Penalised.FastInsertedCost
public import Penalised.FastMovingBase
public import Penalised.FastMovingWindow
public import Penalised.FastSubNoise
import Mathlib.Tactic

/-! Empirical comparison partitions below the critical price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M q s : ℝ} {w b : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem Model.moving_match (h : Model f g α M) (hw : Dense w) (hb : Margin w b)
    (hl : letI := h.dens.prob; l ≤ probFilter μ) : MovingMatch f α w b M l := by
  have := h.dens.prob
  obtain ⟨C,hC,hbase⟩ := h.moving_base hw hb
  obtain ⟨Z,k,hmod⟩ := h.modulus
  obtain ⟨B,hB,hres⟩ := h.regular.residual_bound h.power hmod
  refine ⟨2*C+2,by positivity,?_⟩
  intro ε hε
  have hV := h.V_nn
  let c := ε/(5+C*h.V+6*C)
  have hc : 0 < c := by unfold c; positivity
  let Good := fun n (X : Fin n → ℝ) => ∃ D, Valid (w n) D ∧
    sizeTerm α f (d n) D ≤ 2*C+2 ∧
    proxy α (1-b n) f X (d n) (Λ n) D ≤ 3*target M/2-2*b n*target M+ε*b n
  apply Eventually.filter_mono hl
  change Tendsto (fun n => (μ n).real {X | ¬ Good n X}) atTop (𝓝 0)
  have ht := tendsto_const_nhds (x := (5:ℝ)) |>.div_atTop hw.gap_top
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hbase,hw.positive,hb.moving_errors hw hB hC hV h.J_nn hc,
    hb.moving_hits hw h.dens h.means h.a_pos h.A_pos hc,hw.wide_slack,hw.wide_width,
    hb.small 2 hc,hb.pos,hb.zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hb.deficit hw hc] with n hp hw' herr hhit hslack hwide hsmall hb0 hb1 hdef
  let δ := c*b n
  have hd : 0 < δ := hdef.1
  have hd' : δ ≤ 1/100 := hdef.2.1
  have hbudget : δ*(5+C*h.V+6*C) = ε*b n := by
    unfold δ c
    field_simp
  have hq : 1/2 < 1-b n := by linarith
  have hq' : 1-b n < 1 := by linarith
  obtain ⟨P,hP',hcard,hsize,hcost⟩ := hp
  have hP : Valid (wide w n+window w n) P :=
    ⟨hP'.1,fun e he => hslack.trans (hP'.2 e he)⟩
  have hv := hw'.trans_le hwide.1
  obtain ⟨hdn,hl1,hj,herr'⟩ := herr
  have hL := zero_lt_one.trans_le hl1
  have hH : 0 ≤ window w n := by unfold window; positivity
  obtain ⟨K,h0,h1,hwin,hlen,hnum,hmiss⟩ := Bias.eligible hP hv hH (div_pos hL hdn)
  refine le_trans (measureReal_mono ?_) (hhit K hwin)
  intro X hbad hgood
  obtain ⟨G,hG,hfew,x,hx⟩ := hgood
  have hW : Bias.Windows P G x (wide w n) (window w n) (Λ n/d n) :=
    ⟨hP,hv,hH,fun hz => h0 (hG hz),fun hz => h1 (hG hz),
      fun t ht => ⟨(hx t ht).1,(hx t ht).2.1⟩,fun i hi ht => hlen i hi (hG ht)⟩
  obtain ⟨D,hD,hi⟩ := hW.insert
  obtain ⟨hshift,hskip⟩ := herr' _ (by positivity) hcard
  have hcount : ((P.filter fun i => i.1 ∉ G).card:ℝ) ≤ 1+1/(Λ n/d n)+δ*P.card := by
    refine (hmiss G hG).trans (add_le_add le_rfl (hfew.trans ?_))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnum) hd.le
  have hm := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcount hdn.le) hV).trans hskip
  obtain ⟨hs,hproxy⟩ := h.inserted_cost hW (D := D) hi hdn hL hq hq' hd hd' hB hres
    (X := X) (fun t ht => (hx t ht).2.2) hsize hshift hj hm
  exact hbad ⟨D,⟨hD.1,fun e he => hwide.1.trans (hD.2 e he)⟩,by linarith only [hs,hd'],
    by linarith only [hproxy,hcost,hbudget,hsmall]⟩

end OracleCount.Penalised.Extreme.Fast
