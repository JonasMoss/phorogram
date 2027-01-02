import Greedy.StickBins

/-! # The chance of a useless third cut

With one candidate per bin, `stays` says what the first three cuts must do to leave a bad bin for ever, and
`good_chance` bounds the chance that they fall in the right places. -/

open MeasureTheory Set Filter OracleCount OracleCount.GeneralPilot
open scoped Topology ENNReal
noncomputable section
namespace GreedyCandidates
variable {n : ℕ} {f g : ℝ → ℝ} {a c r lo hi κ ε α β : ℝ}

/-- No constant fits a function that is not constant. -/
theorem fit_bad (hf : Continuous f) {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β) (h : f s ≠ f t) :
    ∃ κ > 0, ∀ m, κ ≤ ∫ x in α..β, (m - f x)^2 := by
  have hab : α < β := by
    by_contra hc
    have := not_lt.mp hc
    exact h (by rw [show s = t by linarith [hs.1, hs.2, ht.1, ht.2]])
  set I := ∫ x in α..β, f x
  set m₀ := I/(β-α)
  have p := sub_pos.mpr hab
  have e (m : ℝ) := GreedyStuck.bin_eq (hf.intervalIntegrable (μ := volume) α β) ((hf.pow 2).intervalIntegrable α β) m
  have hI : I = m₀*(β-α) := (div_mul_cancel₀ _ p.ne').symm
  refine ⟨∫ x in α..β, (m₀ - f x)^2, ?_, fun m => ?_⟩
  · have : ∃ y ∈ Icc α β, f y ≠ m₀ := by
      by_cases h1 : f s = m₀
      · exact ⟨t, ht, fun h2 => h (h1.trans h2.symm)⟩
      · exact ⟨s, hs, h1⟩
    obtain ⟨y, hy, hne⟩ := this
    exact intervalIntegral.integral_pos hab (by fun_prop) (fun x _ => sq_nonneg _)
      ⟨y, hy, by have := sub_ne_zero.mpr (Ne.symm hne); positivity⟩
  · rw [e, e]
    change _ + _ - 2*m₀*I ≤ _ + _ - 2*m*I
    rw [hI]
    nlinarith [mul_nonneg p.le (sq_nonneg (m - m₀))]

/-- The places of the first two cuts, if the second one is to the right, and of the third in between. -/
def spots (t : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a := t.1
  let c := a + (1-a)*t.2.1
  (a, a + (c-a)*t.2.2, c)

/-- The fractions that these cuts use. -/
def three (V : Cands 1) : ℝ × ℝ × ℝ := (V ([],0), V ([true],0), V ([true,false],0))

/-- If the third cut is useless, one bin contains [α,β] for ever. -/
theorem stays (X : Fin n → ℝ) {V : Cands 1} (hV : ∀ p, V p ∈ Icc (0:ℝ) 1)
    (hk : ∀ a c, 0 ≤ a → a ≤ α → β ≤ c → c ≤ 1 → κ ≤ cell f X a c)
    (h1 : (spots (three V)).1 ∈ Icc 0 α) (h2 : (spots (three V)).2.2 ∈ Icc β 1)
    (h : cell f X (spots (three V)).1 (spots (three V)).2.2 ≤
      after f X (spots (three V)).1 (spots (three V)).2.2 (spots (three V)).2.1) :
    κ ≤ finalLoss f X V := by
  set a := (spots (three V)).1
  set c := (spots (three V)).2.2
  set u := (spots (three V)).2.1
  have pa : place V 0 1 [] 0 = a := by change 0 + (1-0)*V ([],0) = V ([],0); ring
  have pc : place V a 1 [true] 0 = c := rfl
  have pu : place V a c [true,false] 0 = u := rfl
  have s3 (d) : κ ≤ greedy f X V d a c [true,false] := by
    have : greedy f X V d a c [true,false] = cell f X a c := by
      cases d with
      | zero => rfl
      | succ d =>
        refine dite_eq_right ?_
        rintro ⟨i, hi, -⟩
        rw [Subsingleton.elim i 0, pu] at hi
        exact absurd hi (not_lt.mpr h)
    rw [this]; exact hk a c h1.1 h1.2 h2.1 h2.2
  have s2 (d) : κ ≤ greedy f X V d a 1 [true] := by
    have hc := hk a 1 h1.1 h1.2 (h2.1.trans h2.2) le_rfl
    cases d with
    | zero => exact hc
    | succ d =>
      rw [greedy]
      split_ifs with hb
      · rw [Subsingleton.elim hb.choose 0, pc]
        exact (s3 d).trans (le_add_of_nonneg_right (greedy_nonneg f X hV d c 1 _ h2.2))
      · exact hc
  refine le_ciInf fun d => ?_
  have hc := hk 0 1 le_rfl (h1.1.trans h1.2) (h2.1.trans h2.2) le_rfl
  cases d with
  | zero => exact hc
  | succ d =>
    rw [greedy]
    split_ifs with hb
    · rw [Subsingleton.elim hb.choose 0, pa]
      exact (s2 d).trans (le_add_of_nonneg_left (greedy_nonneg f X hV d 0 a _ h1.1))
    · exact hc

/-- One uniform number. -/
abbrev unif : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

theorem three_law : MeasurePreserving three (candLaw 1) (unif.prod (unif.prod unif)) := by
  let e : Fin 3 → List Bool × Fin 1 := ![([],0), ([true],0), ([true,false],0)]
  have he : Function.Injective e := by decide
  have h1 : MeasurePreserving (fun (V : Cands 1) i => V (e i)) (candLaw 1) (Measure.pi fun _ : Fin 3 => unif) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply _, by
      have := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List Bool × Fin 1 => unif) he
      rw [Measure.infinitePi_eq_pi (ι := Fin 3)] at this
      exact this⟩
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => unif) 0
  have h3 := (MeasurePreserving.id unif).prod (measurePreserving_finTwoArrow unif)
  exact h3.comp (h2.comp h1)

/-- A uniform fraction of a bin falls into S with at least the chance vol S. -/
theorem hit {S : Set ℝ} (hS : S ⊆ Icc a c) (h : a < c) (h1 : c - a ≤ 1) :
    volume S ≤ unif {s | a + (c-a)*s ∈ S} := by
  have p := sub_pos.mpr h
  have sub : {s | a + (c-a)*s ∈ S} ⊆ Icc 0 1 := by
    intro s hs
    have := hS hs
    constructor
    · by_contra hc; nlinarith [this.1, not_le.mp hc]
    · by_contra hc; nlinarith [this.2, not_le.mp hc]
  rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.mpr sub]
  have e : {s | a + (c-a)*s ∈ S} = ((c-a) * ·) ⁻¹' ((a + ·) ⁻¹' S) := rfl
  rw [e, Real.volume_preimage_mul_left p.ne', measure_preimage_add]
  refine le_mul_of_one_le_left zero_le ?_
  rw [abs_of_pos (inv_pos.mpr p), ENNReal.one_le_ofReal]
  exact (one_le_inv₀ p).mpr h1

/-- The good places. -/
def Good (f : ℝ → ℝ) (a c r lo hi ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc (a-r) (a+r) ∧ p.2.2 ∈ Icc (c-r) (c+r) ∧ p.2.1 ∈ Icc lo hi ∧ |tilt f p.1 p.2.1 p.2.2| ≤ ε}

theorem good_meas (hf : Continuous f) : MeasurableSet (Good f a c r lo hi ε) := by
  have h := (tilt_cont hf).measurable
  exact (measurable_fst measurableSet_Icc).inter (((measurable_snd.comp measurable_snd) measurableSet_Icc).inter
    (((measurable_fst.comp measurable_snd) measurableSet_Icc).inter
      (measurableSet_le (continuous_abs.measurable.comp h) measurable_const)))

theorem spots_meas : Measurable spots := by unfold spots; fun_prop

theorem good_chance (hf : Continuous f) (h : Turn f a c r lo hi) : ∃ K > 0, ∀ ε, 0 ≤ ε → ε ≤ 1 →
    ENNReal.ofReal (K*ε) ≤ (unif.prod (unif.prod unif)) (spots ⁻¹' Good f a c r lo hi ε) := by
  have r0 := h.pos
  have := h.left; have := h.order; have := h.inl; have := h.inr; have := h.right
  obtain ⟨K, K0, hK⟩ := flat_places hf h.order (by linarith) (by linarith)
  refine ⟨(2*r)*((2*r)*K), by positivity, fun ε hε hε1 => ?_⟩
  have m := spots_meas (good_meas (a := a) (c := c) (r := r) (lo := lo) (hi := hi) (ε := ε) hf)
  rw [Measure.prod_apply m]
  -- the third candidate
  have third (a' c' : ℝ) (ha : a' ∈ Icc (a-r) (a+r)) (hc : c' ∈ Icc (c-r) (c+r)) :
      ENNReal.ofReal (K*ε) ≤ unif {s | (a', a'+(c'-a')*s, c') ∈ Good f a c r lo hi ε} := by
    have ha1 := ha.1; have ha2 := ha.2; have hc1 := hc.1; have hc2 := hc.2
    refine (hK a' c' (by linarith) (by linarith) (by linarith) (by linarith) (h.zero a' ha c' hc) ε hε hε1).trans ?_
    refine (hit (a := a') (c := c') (fun u hu => ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩) (by linarith)
      (by linarith)).trans (measure_mono fun s hs => ⟨ha, hc, hs.1, hs.2⟩)
  -- the second candidate
  have second (a' : ℝ) (ha : a' ∈ Icc (a-r) (a+r)) :
      ENNReal.ofReal (2*r) * ENNReal.ofReal (K*ε) ≤ (unif.prod unif) (Prod.mk a' ⁻¹' (spots ⁻¹' Good f a c r lo hi ε)) := by
    have ha1 := ha.1; have ha2 := ha.2
    rw [Measure.prod_apply (measurable_prodMk_left m)]
    have hS : MeasurableSet {q : ℝ | a'+(1-a')*q ∈ Icc (c-r) (c+r)} :=
      (show Measurable fun q : ℝ => a'+(1-a')*q by fun_prop) measurableSet_Icc
    calc _ ≤ unif {q : ℝ | a'+(1-a')*q ∈ Icc (c-r) (c+r)} * ENNReal.ofReal (K*ε) := by
          refine mul_le_mul_left (le_trans ?_ (hit (a := a') (c := 1) (S := Icc (c-r) (c+r))
            (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by linarith) (by linarith))) _
          rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ∫⁻ q in {q : ℝ | a'+(1-a')*q ∈ Icc (c-r) (c+r)}, ENNReal.ofReal (K*ε) ∂unif := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ q in {q : ℝ | a'+(1-a')*q ∈ Icc (c-r) (c+r)},
            unif (Prod.mk q ⁻¹' (Prod.mk a' ⁻¹' (spots ⁻¹' Good f a c r lo hi ε))) ∂unif :=
          setLIntegral_mono' hS fun q hq => third a' _ ha hq
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc _ = ENNReal.ofReal (2*r) * (ENNReal.ofReal (2*r) * ENNReal.ofReal (K*ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ unif (Icc (a-r) (a+r)) * (ENNReal.ofReal (2*r) * ENNReal.ofReal (K*ε)) := by
        refine mul_le_mul_left ?_ _
        rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc (by linarith) (by linarith)),
          Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ _ in Icc (a-r) (a+r), ENNReal.ofReal (2*r) * ENNReal.ofReal (K*ε) ∂unif := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ a' in Icc (a-r) (a+r), (unif.prod unif) (Prod.mk a' ⁻¹' (spots ⁻¹' Good f a c r lo hi ε)) ∂unif :=
        setLIntegral_mono' measurableSet_Icc second
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem mass_meas {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Fin n → ℝ} {s t : Ω → ℝ} (hY : Measurable Y)
    (hs : Measurable s) (ht : Measurable t) : Measurable fun o => mass (Y o) (s o) (t o) := by
  classical
  have e : (fun o => mass (Y o) (s o) (t o)) = fun o => (∑ i, if s o < Y o i ∧ Y o i ≤ t o then (1:ℝ) else 0)/n := by
    ext o; rw [mass, Finset.card_filter]; push_cast; rfl
  rw [e]
  refine (Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const).div_const _
  have hi : Measurable fun o => Y o i := (measurable_pi_apply i).comp hY
  exact (measurableSet_lt hs hi).inter (measurableSet_le hi ht)

theorem cands_ae : ∀ᵐ V ∂candLaw 1, ∀ p, V p ∈ Icc (0:ℝ) 1 :=
  ae_all_iff.mpr fun p => (measurePreserving_eval_infinitePi (fun _ : List Bool × Fin 1 => unif) p).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)

end GreedyCandidates
