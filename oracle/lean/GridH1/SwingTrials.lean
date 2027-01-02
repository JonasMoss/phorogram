module

public import GridH1.ClockSwing

/-! A deterministic mask for each possible chord allows local slope and
drift tests before the repeated trials. The chosen chord can be random. -/
open Set Real MeasureTheory Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

abbrev ChordIndex := (ℕ × ℕ) × ℕ × ℕ

def chordLine (G : ℕ) (z : ChordIndex) :=
  edgeLine G G z.1.1 z.1.2 z.2.1 z.2.2

def SwingTests (τ : ℕ → ℝ) (n G Q k : ℕ) (H : ℝ)
    (S : ChordIndex → Finset ℕ) (w : Batch) : Prop :=
  ∀ l ≤ G, ∀ r ≤ G, ∀ a ≤ n, ∀ b ≤ n,
    let z := ((l,r),a,b)
    let E := clockProbe τ (2*H) (chordLine G z)
    (∀ i ∈ S z, w ∈ E i → w ∉ clockSwing τ n Q H i) →
    ((S z).filter fun i => w ∈ E i).card ≤ k*(2*Q)

theorem swing_tests_probability {f g : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf : Dens f g) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∃ q T : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ T ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ {G Q : ℕ} {τ : ℕ → ℝ} {H : ℝ}, Clock τ n G c₁ c₂ → G ≤ n^2 → 0 < Q →
    T ≤ H → H^2 = (n:ℝ)/G*Q → ∀ S : ChordIndex → Finset ℕ,
    (∀ z i, i ∈ S z → i+2*Q ≤ G) →
    (iidLaw (densLaw f) n).real {X | ¬ SwingTests τ n G Q (trialBudget q n) H S (times f X)} ≤ ε := by
  obtain ⟨q,T,hq,hq',hT,chance⟩ := clockSwing_chance h₁ h₂
  obtain ⟨M,hM,transfer⟩ := edge_union hf
  refine ⟨q,T,hq,hq',hT,fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (24*M/ε)] with n hn hN G Q τ H clk up hQ hh he S hs
  let k := trialBudget q n
  let U := clockSwing τ n Q H
  let F (z : ChordIndex) := clockProbe τ (2*H) (chordLine G z)
  let W (z : ChordIndex) := {w | k*(2*Q) < hitTotal (S z) (live (S z) (F z) U (2*Q)) w}
  have past (z : ChordIndex) (i : ℕ) (_ : i ∈ S z) :
      MeasurableSet[regionField (Ico (τ 0) (τ i))] (F z i) :=
    by
      rw [show Ico (τ 0) (τ i) = dirCell τ true 0 0 i by simp [dirCell]]
      exact clockProbe_past clk.mono le_rfl _
  have hm (z) : MeasurableSet (W z) := by
    refine measurableSet_lt measurable_const (measurable_hitTotal ?_)
    intro i hi
    exact region_le measurableSet_Ico _
      (live_past_clock clk.mono (past z) (fun j _ => clockSwing_meas clk.mono n Q j H) hi)
  have prob (z) : (poissonSample uniformTime n).real (W z) ≤ (1-q)^k :=
    live_tail_clock clk.mono (by positivity : 0 < 2*Q) hq' (past z)
      (fun j _ => clockSwing_meas clk.mono n Q j H)
      (fun i hi => chance clk (hs z i hi) hh he) k
  obtain ⟨E,_,p,ev⟩ := transfer n G hn _ W hm prob
  have := hf.prob
  refine le_trans (measureReal_mono (s₂ := Eᶜ) ?_) (p.trans
    (polynomial_slack (by linarith) hε hn hN up (trial_decay hq hq' hn)))
  intro X bad hX
  apply bad
  intro l hl r hr a ha b hb z E' no
  refine (Finset.card_le_card ?_).trans (le_of_not_gt (ev X hX l hl r hr a ha b (by omega)))
  intro i hi
  obtain ⟨hi,hit⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,hit,mem_iInter₂.mpr ?_⟩
  intro j hj h
  exact no j (Finset.mem_filter.mp hj).1 h.1 h.2

end OracleCount.GridH1
