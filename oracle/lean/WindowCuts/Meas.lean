import WindowCuts.Rule

/-! # The chosen cuts and the costs are measurable -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path)

variable {ε t : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- The nearest point of [x,y]. -/
def clip (x y q : ℝ) : ℝ := max x (min q y)

theorem clip_mem {x y : ℝ} (h : x ≤ y) (q : ℝ) : clip x y q ∈ Icc x y := ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clip_self {x y q : ℝ} (h : q ∈ Icc x y) : clip x y q = q := by
  rw [clip, min_eq_left h.2, max_eq_right h.1]

/-- A strict bound at one point holds at a rational point nearby. -/
theorem clip_dense {x y p v : ℝ} (hp : p ∈ Icc x y) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc x y)) (h : g p < v) :
    ∃ q : ℚ, g (clip x y q) < v := by
  have hxy := hp.1.trans hp.2
  have c : Continuous fun q => g (clip x y q) :=
    hg.comp_continuous (by unfold clip; fun_prop) fun q => clip_mem hxy q
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Iio.preimage c) ⟨p, by
    change g (clip x y p) < v; rwa [clip_self hp]⟩
  exact ⟨q, hq⟩

theorem first_le (h0 : 0 ≤ ε) {g : ℝ → ℝ} (hg : ContinuousOn g (win ε)) (ht : 1/2-ε ≤ t) :
    first ε g ≤ t ↔ ∀ (q : ℚ) (n : ℕ), ∃ q' : ℚ, g (clip (1/2-ε) (min t (1/2+ε)) q') < g (clip (1/2-ε) (1/2+ε) q) + 1/((n:ℝ)+1) := by
  have hw : (1/2-ε : ℝ) ≤ 1/2+ε := by linarith
  have hu : (1/2-ε : ℝ) ≤ min t (1/2+ε) := le_min ht hw
  have sub : Icc (1/2-ε) (min t (1/2+ε)) ⊆ win ε := Icc_subset_Icc_right (min_le_right _ _)
  constructor
  · intro h q n
    have hm := first_mem h0 hg
    refine clip_dense (p := first ε g) ⟨hm.1.1, le_min h hm.1.2⟩ (hg.mono sub) ?_
    have := hm.2 _ (clip_mem hw q)
    have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    linarith
  · intro h
    obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu) (hg.mono sub)
    have h1 (q : ℚ) : g p ≤ g (clip (1/2-ε) (1/2+ε) q) := by
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      obtain ⟨q', hq'⟩ := h q n
      have : g p ≤ _ := hmin (clip_mem hu q')
      linarith
    have h2 : ∀ x ∈ win ε, g p ≤ g x := by
      intro x hx
      by_contra hc
      obtain ⟨q, hq⟩ := clip_dense hx hg (not_le.mp hc)
      exact absurd (h1 q) (not_le.mpr hq)
    have h3 : first ε g ≤ p := csInf_le ⟨1/2-ε, fun y (hy : y ∈ win ε ∧ _) => hy.1.1⟩ ⟨sub hp, h2⟩
    exact h3.trans (hp.2.trans (min_le_left _ _))

theorem first_meas (h0 : 0 ≤ ε) {g : Ω → ℝ → ℝ} (hg : ∀ o, ContinuousOn (g o) (win ε))
    (hm : ∀ p ∈ win ε, Measurable fun o => g o p) : Measurable fun o => first ε (g o) := by
  have hw : (1/2-ε : ℝ) ≤ 1/2+ε := by linarith
  refine measurable_of_Iic fun t => ?_
  by_cases ht : 1/2-ε ≤ t
  · have e : (fun o => first ε (g o)) ⁻¹' Iic t = ⋂ (q : ℚ) (n : ℕ), ⋃ q' : ℚ, {o |
        g o (clip (1/2-ε) (min t (1/2+ε)) q') < g o (clip (1/2-ε) (1/2+ε) q) + 1/((n:ℝ)+1)} := by
      ext o
      simp only [mem_iInter, mem_iUnion]
      exact first_le h0 (hg o) ht
    rw [e]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q' => ?_
    have m1 := clip_mem (le_min ht hw) (q':ℝ)
    exact measurableSet_lt (hm _ ⟨m1.1, m1.2.trans (min_le_right _ _)⟩) ((hm _ (clip_mem hw q)).add_const _)
  · have e : (fun o => first ε (g o)) ⁻¹' Iic t = ∅ := eq_empty_of_forall_notMem fun o ho =>
      ht ((first_mem h0 (hg o)).1.1.trans ho)
    rw [e]; exact MeasurableSet.empty

variable {W : Ω → Path} {f g : Ω → ℝ}

theorem ev_meas (hW : Measurable W) (hf : Measurable f) : Measurable fun o => W o (f o) :=
  BrownianRange.eval_joint.comp (hf.prodMk hW)

theorem noi_meas (hW : Measurable W) (hf : Measurable f) (hg : Measurable g) {p : Ω → ℝ} (hp : Measurable p) :
    Measurable fun o => noi (W o) (f o) (g o) (p o) := by
  have hu : Measurable fun o => place (f o) (g o) (p o) := by unfold place; fun_prop
  have m1 := ev_meas hW hf
  have m2 := ev_meas hW hg
  have m3 := ev_meas hW hu
  unfold noi zed
  exact (((m3.sub m1).mul (hg.sub hu)).sub ((m2.sub m3).mul (hu.sub hf))).div
    (((hu.sub hf).mul (hg.sub hu)).mul (hg.sub hf)).sqrt

theorem half_meas (hf : Measurable f) (hg : Measurable g) {p : Ω → ℝ} (hp : Measurable p) :
    Measurable fun o => half (g o - f o) (p o) := by unfold half; fun_prop

variable (h0 : 0 ≤ ε) (h1 : ε < 1/2)
include h0 h1

theorem known_meas (hW : Measurable W) (hf : Measurable f) (hg : Measurable g) (h : ∀ o, f o < g o) :
    Measurable fun o => knownFrac ε (W o) (f o) (g o) := by
  have e : ∀ o, ∀ p ∈ win ε, after (W o) (f o) (g o) (place (f o) (g o) p) = _ := fun o p hp => after_noi (h o) (win_sub h1 hp)
  refine first_meas h0 (fun o => ?_) fun p hp => ?_
  · refine ContinuousOn.congr ?_ (e o)
    have h2 : Continuous fun p => half (g o - f o) p^2 := by unfold half; fun_prop
    exact (continuousOn_const.add ((noi_cont (W o).continuous (h o) h1).pow 2)).sub h2.continuousOn
  · simp only [fun o => e o p hp]
    exact ((cost_meas hW hf hg).add ((noi_meas hW hf hg measurable_const).pow_const 2)).sub
      ((half_meas hf hg measurable_const).pow_const 2)

theorem data_meas (hW : Measurable W) (hf : Measurable f) (hg : Measurable g) (h : ∀ o, f o < g o) :
    Measurable fun o => dataFrac ε (W o) (f o) (g o) := by
  have e : ∀ o, ∀ p ∈ win ε, -seen (W o) (f o) (g o) (place (f o) (g o) p) = _ :=
    fun o p hp => congrArg Neg.neg (seen_eq (h o) (win_sub h1 hp))
  refine first_meas h0 (fun o => ?_) fun p hp => ?_
  · refine ContinuousOn.congr ?_ (e o)
    have h2 : Continuous fun p => half (g o - f o) p := by unfold half; fun_prop
    exact (((noi_cont (W o).continuous (h o) h1).sub h2.continuousOn).pow 2).neg
  · simp only [fun o => e o p hp]
    exact (((noi_meas hW hf hg measurable_const).sub (half_meas hf hg measurable_const)).pow_const 2).neg

omit [MeasurableSpace Ω] in
theorem known_in (o : Ω) (h : f o < g o) : knownFrac ε (W o) (f o) (g o) ∈ Ioo (0:ℝ) 1 :=
  win_sub h1 (known_spec (W o).continuous h h0 h1).1

omit [MeasurableSpace Ω] in
theorem data_in (o : Ω) (h : f o < g o) : dataFrac ε (W o) (f o) (g o) ∈ Ioo (0:ℝ) 1 :=
  win_sub h1 (data_spec (W o).continuous h h0 h1).1

theorem slim_meas (d : ℕ) : ∀ {W : Ω → Path} {f g : Ω → ℝ}, Measurable W → Measurable f → Measurable g →
    (∀ o, f o < g o) → Measurable fun o => slim ε (W o) d (f o) (g o) := by
  induction d with
  | zero => intro W f g _ hf hg _; simp only [slim]; fun_prop
  | succ d ih =>
    intro W f g hW hf hg h
    have hp := known_meas h0 h1 hW hf hg h
    have hu : Measurable fun o => place (f o) (g o) (knownFrac ε (W o) (f o) (g o)) := by unfold place; fun_prop
    have in' o := place_mem (h o) (known_in h0 h1 (W := W) o (h o))
    simp only [slim]
    have mn := (noi_meas hW hf hg hp).pow_const 2
    exact Measurable.ite (measurableSet_lt mn ((half_meas hf hg hp).pow_const 2))
      ((mn.add (ih hW hf hu fun o => (in' o).1)).add (ih hW hu hg fun o => (in' o).2)) (by fun_prop)

theorem trim_meas (d : ℕ) : ∀ {W : Ω → Path} {f g : Ω → ℝ}, Measurable W → Measurable f → Measurable g →
    (∀ o, f o < g o) → Measurable fun o => trim ε (W o) d (f o) (g o) := by
  induction d with
  | zero => intro W f g _ hf hg _; simp only [trim]; fun_prop
  | succ d ih =>
    intro W f g hW hf hg h
    have hp := data_meas h0 h1 hW hf hg h
    have hu : Measurable fun o => place (f o) (g o) (dataFrac ε (W o) (f o) (g o)) := by unfold place; fun_prop
    have in' o := place_mem (h o) (data_in h0 h1 (W := W) o (h o))
    simp only [trim]
    have mn := (noi_meas hW hf hg hp).pow_const 2
    exact Measurable.min (by fun_prop) ((mn.add (ih hW hf hu fun o => (in' o).1)).add (ih hW hu hg fun o => (in' o).2))

end OracleCount.RandomCuts.WindowCuts
