module
public import Penalised.FastWienerRare
import Mathlib.Tactic

/-! The dilation half of the Brownian endpoint trials. Use the original winner off the rigidity failure and a fixed narrow partition on it. See oracle/notes/response-dilation.md, Dilation and the observable. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerWide
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap WienerAffine RigidityHeight PressureDilation WienerStretch PressureSlope
open scoped Classical

variable {T t e : ℝ} {D : Path → Bins} {E : Set Path}

theorem modify (h : Rule T D) (hm : MeasurableSet E) (hr : wiener.real E < 1)
    (hn : ∀ W ∉ E, narrow (D W)) :
    ∃ C, Rule T C ∧ (∀ W, narrow (C W)) ∧ ∀ W ∉ E, D W = C W := by
  obtain ⟨V,hV⟩ : ∃ W, W ∉ E := by
    by_contra! he
    rw [show E = univ from eq_univ_of_forall he,probReal_univ] at hr
    exact lt_irrefl _ hr
  let C := fun W => if W ∈ E then D V else D W
  refine ⟨C,⟨h.large,?_,?_,?_⟩,?_,?_⟩
  · intro W
    unfold C
    split <;> exact h.valid _
  · obtain ⟨S,hS⟩ := h.finite
    refine ⟨S,fun W => ?_⟩
    unfold C
    split <;> exact hS _
  · intro P
    have he : {W | P (C W)} = (E ∩ {W | P (D V)}) ∪ (Eᶜ ∩ {W | P (D W)}) := by
      ext W
      by_cases hw : W ∈ E <;> simp [C,hw]
    rw [he]
    exact (hm.inter (MeasurableSet.const _)).union (hm.compl.inter (h.obs P))
  · intro W
    unfold C
    split
    · exact hn _ hV
    exact hn _ (by assumption)
  exact fun W hw => by simp [C,hw]

theorem wide (h : Rule T D) (hT : 2 ≤ T) (hm : MeasurableSet E)
    (hr : wiener.real E ≤ (e^3)^2) (hn : ∀ W ∉ E, narrow (D W)) (ht : |t| ≤ 1)
    (he : 0 < e) (he' : e ≤ 1/10) (hk : 128*(K+2)*e ≤ 1/2) :
    ∀ x, |x| = e → (1+x)^2 * (F pool t - e^2) ≤ scaled (tuple T D) t x := by
  intro x hx
  have hs : 1+x ∈ Icc (9/10:ℝ) (11/10) := by constructor <;> linarith [abs_le.mp hx.le]
  have hs' : |1+x| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hs.1,hs.2])
  have hu := pow_pos he 3
  have hr' : wiener.real E < 1 := hr.trans_lt
    (pow_lt_one₀ hu.le (pow_lt_one₀ he.le (by linarith) (by decide)) (by decide))
  obtain ⟨C,hc,hcn,ha⟩ := modify h hm hr' hn
  obtain ⟨hi,hb⟩ := WienerRare.expected h.large hu hm hr
  have ha' := integral_mono (WienerStretch.integrable hc (1+x) t)
    ((WienerStretch.integrable h _ _).add hi) (WienerRare.compare h hc hs' ht hu ha)
  have hh := (WienerStretch.lower hc hcn hT hs t).trans ha'
  simp only [Pi.add_apply] at hh
  rw [integral_add (WienerStretch.integrable h _ _) hi,WienerStretch.identity h] at hh
  have hc' : 128*(K+2)*e^3 ≤ (1+x)^2*e^2 := by
    have hb' : 128*(K+2)*e ≤ (1+x)^2 := by nlinarith [hs.1]
    linarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg e)]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.large)
  linarith only [hh,hb,mul_le_mul_of_nonneg_left hc' (by linarith : 0 ≤ T)]


theorem rare {p : ℝ} (hp : 1 ≤ p) : p^(-226:ℝ) ≤ ((pos p^4)^3)^2 := by
  have h₀ := zero_lt_one.trans_le hp
  have he : p*(pos p)^2 = 1 := PressureWindow.sq h₀
  have he' : p^12 * ((pos p^4)^3)^2 = 1 := by
    calc
      _ = (p*pos p^2)^12 := by ring
      _ = _ := by rw [he,one_pow]
  rw [rpow_neg h₀.le,rpow_ofNat]
  have hw : 0 ≤ ((pos p^4)^3)^2 := sq_nonneg _
  rw [inv_le_iff_one_le_mul₀ (by positivity),mul_comm _ (p^226)]
  exact he'.symm.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hp (by decide : 12 ≤ 226)) hw)

theorem eventual :
    ∀ᶠ p : ℝ in atTop, ∀ {m : ℕ} {G : Grid m}, RigidityTheorem.Experiment G p →
      ∀ t ∈ Icc (pos (p+2)) (pos (p-1)), ∀ x, |x| = pos p^4 →
        (1+x)^2 * (F pool t - (pos p^4)^2) ≤
          scaled (tuple (m*G.step) (pick G t)) t x := by
  have hz : Tendsto pos atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have he : Tendsto (fun p => pos p^4) atTop (𝓝 0) := by simpa using hz.pow 4
  have hk := he.const_mul (128*(K+2))
  rw [mul_zero] at hk
  filter_upwards [RigidityWinner.eventual,eventually_ge_atTop (125:ℝ),
    he.eventually (ge_mem_nhds (show (0:ℝ) < 1/10 by norm_num)),
    hk.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with p hi hp hu hb m G hg t ht
  obtain ⟨E,hm,hr,hn⟩ := hi hg
  have hT : 2 ≤ m*G.step := by linarith [hg.horizon,RigidityScale.large hp]
  have hl := SurvivalSample.law G
  have hf : wiener.real (SurvivalSample.sample G ⁻¹' E) ≤ ((pos p^4)^3)^2 := by
    rw [hl.measureReal_preimage hm.nullMeasurableSet]
    exact hr.trans (rare (by linarith))
  have ht' : |t| ≤ 1 := by
    obtain ⟨ha,_,_,_,hd,_⟩ := PressureWindow.window (p := p) (by linarith)
    rw [abs_of_pos (ha.trans_le ht.1)]
    exact ht.2.trans hd
  exact wide (picking hg.full (by linarith) t) hT (hl.measurable hm) hf
    (fun W hw => (hn _ hw t ht).widths) ht' (by unfold pos; positivity) hu hb

end OracleCount.Penalised.Extreme.Fast.WienerWide
