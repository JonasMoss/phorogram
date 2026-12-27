module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One-sided survival for the cone estimate in oracle/notes/ratio-one-general.md,
section 3, Lemma 1, item 1. The increments need not have identical laws.
The two distributional inputs are a bound on the mean overshoot at one step
and an interval probability bound for sums. Both are in units of one step. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {C K y : ℝ}

/-- Surviving includes visits to zero. -/
def survives (X : ℕ → Ω → ℝ) (n : ℕ) := {ω | ∀ k ≤ n, 0 ≤ X k ω}

/-- The position with the cemetery state encoded as -1. -/
def killed (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  if ω ∈ survives X n then X n ω else -1

/-- Hypotheses for the first N steps. We need independence only between
the current killed position and a single future increment over a block.
The overshoot bound reads E[-a-D | D < -a] ≤ K when the event has
positive probability, where D is one increment. -/
structure SurvivalInputs (P : Measure Ω) (X : ℕ → Ω → ℝ) (N : ℕ) (y K C : ℝ) : Prop where
  start : ∀ ω, X 0 ω = y
  meas : ∀ n ≤ N, Measurable (X n)
  int : ∀ n ≤ N, Integrable (X n) P
  indep : ∀ m n, m < n → n ≤ N → IndepFun (killed X m) (X n - X m) P
  centered : ∀ n < N, ∫ ω, (X (n+1) - X n) ω ∂P = 0
  overshoot : ∀ n < N, ∀ a : ℝ, 0 ≤ a →
    0 ≤ ∫ ω in {ω | a + (X (n+1) - X n) ω < 0}, a + (X (n+1) - X n) ω + K ∂P
  small : ∀ m n, m < n → n ≤ N → ∀ a r : ℝ, 0 ≤ r →
    P.real {ω | a + (X n - X m) ω ∈ Icc 0 r} ≤ C * (1+r) / √((n-m : ℕ) : ℝ)

variable {N : ℕ}

omit [IsProbabilityMeasure P] in
theorem SurvivalInputs.meas_survives (h : SurvivalInputs P X N y K C)
    (n : ℕ) (hn : n ≤ N) : MeasurableSet (survives X n) := by
  simp only [survives, ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    measurableSet_le measurable_const (h.meas k (hk.trans hn))

omit [IsProbabilityMeasure P] in
theorem SurvivalInputs.meas_killed (h : SurvivalInputs P X N y K C)
    (n : ℕ) (hn : n ≤ N) : Measurable (killed X n) :=
  Measurable.ite (h.meas_survives n hn) (h.meas n hn) measurable_const

private theorem indep_le {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hAB : IndepFun A B P) (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun ω => f (A ω, B ω)) P) (hgi : Integrable (fun ω => g (A ω)) P)
    (hle : ∀ x, (∫ ω, f (x, B ω) ∂P) ≤ g x) :
    (∫ ω, f (A ω, B ω) ∂P) ≤ ∫ ω, g (A ω) ∂P := by
  have hprod := hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable
  have hp := (hA.prodMk hB).aemeasurable (μ := P)
  have hfi' : Integrable f ((P.map A).prod (P.map B)) := by
    rw [← hprod, integrable_map_measure hf.aestronglyMeasurable hp]
    exact hfi
  have hgi' : Integrable g (P.map A) :=
    (integrable_map_measure hg.aestronglyMeasurable hA.aemeasurable).mpr hgi
  rw [← integral_map hp hf.aestronglyMeasurable, hprod, integral_prod _ hfi',
    ← integral_map hA.aemeasurable hg.aestronglyMeasurable]
  refine integral_mono hfi'.integral_prod_left hgi' fun x => ?_
  have hm : Measurable (fun b => f (x,b)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  change (∫ b, f (x, b) ∂P.map B) ≤ g x
  rw [integral_map hB.aemeasurable hm.aestronglyMeasurable]
  exact hle x

private def mass (K a : ℝ) := if 0 ≤ a then a + K else 0

private theorem mass_meas : Measurable (mass K) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_id.add measurable_const) measurable_const

omit [MeasurableSpace Ω] in
private theorem mass_eq (K : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    (fun ω => mass K (killed X n ω)) =
      (survives X n).indicator (fun ω => X n ω + K) := by
  funext ω
  by_cases hw : ω ∈ survives X n
  · simp [mass, killed, hw, hw n le_rfl]
  · simp [mass, killed, hw]

private theorem mass_int (h : SurvivalInputs P X N y K C) (n : ℕ) (hn : n ≤ N) :
    Integrable (fun ω => mass K (killed X n ω)) P := by
  rw [mass_eq]
  exact ((h.int n hn).add (integrable_const K)).indicator (h.meas_survives n hn)


private theorem mass_step (h : SurvivalInputs P X N y K C) (n : ℕ) (hn : n < N)
    (a : ℝ) (ha : 0 ≤ a) :
    (∫ ω, mass K (a + (X (n+1) - X n) ω) ∂P) ≤ a + K := by
  let D := X (n+1) - X n
  let E := {ω | a + D ω < 0}
  have hD : Measurable D := (h.meas (n+1) hn).sub (h.meas n hn.le)
  have hDi : Integrable D P := (h.int (n+1) hn).sub (h.int n hn.le)
  have hi : Integrable (fun ω => a + D ω + K) P :=
    ((integrable_const a).add hDi).add (integrable_const K)
  have hE : MeasurableSet E := measurableSet_lt (measurable_const.add hD) measurable_const
  have heq : (fun ω => mass K (a + D ω)) =
      fun z => a + D z + K - E.indicator (fun ω => a + D ω + K) z := by
    funext ω
    by_cases hw : a + D ω < 0
    · simp [mass, not_le.mpr hw, E, hw]
    · simp [mass, le_of_not_gt hw, E, hw]
  change (∫ ω, mass K (a + D ω) ∂P) ≤ _
  rw [heq, integral_sub hi (hi.indicator hE), integral_indicator hE]
  refine le_trans (sub_le_self _ (h.overshoot n hn a ha)) ?_
  have hzero : ∫ ω, D ω ∂P = 0 := h.centered n hn
  have hDa : Integrable (fun ω => a + D ω) P := (integrable_const a).add hDi
  rw [integral_add hDa (integrable_const K),
    integral_add (integrable_const a) hDi, hzero]
  simp

private theorem mass_bound (h : SurvivalInputs P X N y K C) (hy : 0 ≤ y)
    (n : ℕ) (hn : n ≤ N) :
    (∫ ω, mass K (killed X n ω) ∂P) ≤ y + K := by
  induction n with
  | zero =>
    have heq : (fun ω => mass K (killed X 0 ω)) = fun _ => y + K := by
      funext ω
      simp [mass, killed, survives, h.start, hy]
    rw [heq]
    simp
  | succ n ih =>
    let F (p : ℝ × ℝ) := if 0 ≤ p.1 then mass K (p.1 + p.2) else 0
    have hF : Measurable F := Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (mass_meas.comp (measurable_fst.add measurable_snd)) measurable_const
    have heq : (fun ω => mass K (killed X (n+1) ω)) =
        fun ω => F (killed X n ω, (X (n+1) - X n) ω) := by
      funext ω
      have hiff : ω ∈ survives X (n+1) ↔ ω ∈ survives X n ∧ 0 ≤ X (n+1) ω := by
        refine ⟨fun hw => ⟨fun k hk => hw k (by omega), hw _ le_rfl⟩, ?_⟩
        rintro ⟨hw, hz⟩ k hk
        rcases eq_or_lt_of_le hk with rfl | hl
        · exact hz
        exact hw k (by omega)
      by_cases hw : ω ∈ survives X n
      · by_cases hz : 0 ≤ X (n+1) ω
        · simp [F, killed, hiff, hw, hz, hw n le_rfl]
        · simp [F, killed, hiff, hw, hz, hw n le_rfl, mass]
      · norm_num [F, killed, hiff, hw, mass]
    have hle := Nat.le_of_succ_le hn
    rw [heq]
    refine le_trans (indep_le (h.meas_killed n hle)
      ((h.meas _ hn).sub (h.meas n hle)) (h.indep n _ (by omega) hn)
      F (mass K) hF mass_meas ?_ (mass_int h n hle) ?_) (ih hle)
    · rw [← heq]
      exact mass_int h _ hn
    · intro a
      by_cases ha : 0 ≤ a
      · simpa only [F, ite_eq_left ha, show mass K a = a + K from ite_eq_left ha] using mass_step h n hn a ha
      · simp [F, ha, mass]


private theorem small_bound (h : SurvivalInputs P X N y K C)
    (m n : ℕ) (hm : m < n) (hn : n ≤ N) (r : ℝ) (hr : 0 ≤ r) :
    P.real (survives X m ∩ {ω | X n ω ∈ Icc 0 r}) ≤
      P.real (survives X m) * (C * (1+r) / √((n-m : ℕ) : ℝ)) := by
  let b := C * (1+r) / √((n-m : ℕ) : ℝ)
  let F := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 + p.2 ∈ Icc 0 r}.indicator (fun _ => (1:ℝ))
  let G := (Ici 0).indicator (fun _ : ℝ => b)
  have hF : Measurable F := measurable_const.indicator
    ((measurableSet_le measurable_const measurable_fst).inter
      ((measurable_fst.add measurable_snd) measurableSet_Icc))
  have hG : Measurable G := measurable_const.indicator measurableSet_Ici
  have eF : (fun ω => F (killed X m ω, (X n - X m) ω)) =
      (survives X m ∩ {ω | X n ω ∈ Icc 0 r}).indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases hw : ω ∈ survives X m
    · simp [F, killed, hw, hw m le_rfl, indicator]
    · norm_num [F, killed, hw, indicator]
  have eG : (fun ω => G (killed X m ω)) = (survives X m).indicator (fun _ => b) := by
    funext ω
    by_cases hw : ω ∈ survives X m
    · simp [G, killed, hw, hw m le_rfl, indicator]
    · norm_num [G, killed, hw, indicator]
  have hmn := hm.le.trans hn
  have hD := (h.meas n hn).sub (h.meas m hmn)
  have hs := h.meas_survives m hmn
  have ht : MeasurableSet (survives X m ∩ {ω | X n ω ∈ Icc 0 r}) :=
    hs.inter (h.meas n hn measurableSet_Icc)
  have hfi : Integrable (fun ω => F (killed X m ω, (X n - X m) ω)) P := by
    rw [eF]
    exact (integrable_const _).indicator ht
  have hgi : Integrable (fun ω => G (killed X m ω)) P := by
    rw [eG]
    exact (integrable_const _).indicator hs
  have hle : ∀ x, (∫ ω, F (x, (X n - X m) ω) ∂P) ≤ G x := by
    intro x
    by_cases hx : 0 ≤ x
    · have heq : (fun ω => F (x, (X n - X m) ω)) =
          {ω | x + (X n - X m) ω ∈ Icc 0 r}.indicator (fun _ => (1:ℝ)) := by
        funext ω
        simp [F, hx, indicator]
      have hE : MeasurableSet {ω | x + (X n - X m) ω ∈ Icc 0 r} :=
        ((measurable_const (a := x)).add hD) measurableSet_Icc
      rw [heq, integral_indicator_const _ hE]
      simpa [G, hx, b] using h.small m n hm hn x r hr
    · simp [F, G, hx]
  have hmain := indep_le (h.meas_killed m hmn) hD (h.indep m n hm hn) F G hF hG hfi hgi hle
  rw [eF, eG, integral_indicator_const _ ht, integral_indicator_const _ hs] at hmain
  simpa [b] using hmain


/-- The low endpoint term uses independence at m. For high endpoints, the
surviving first moment at n is bounded by a killed supermartingale. -/
theorem SurvivalInputs.split_bound (h : SurvivalInputs P X N y K C)
    (hy : 0 ≤ y) (hK : 0 ≤ K)
    (m n : ℕ) (hm : m < n) (hn : n ≤ N) (r : ℝ) (hr : 0 ≤ r) :
    P.real (survives X n) * r ≤ y + K +
      P.real (survives X m) * (C * (1+r) / √((n-m : ℕ) : ℝ)) * r := by
  let S := survives X m ∩ {ω | X n ω ∈ Icc 0 r}
  have hS : MeasurableSet S :=
    (h.meas_survives m (hm.le.trans hn)).inter (h.meas n hn measurableSet_Icc)
  have hbound : (survives X n).indicator (fun _ => r) ≤
      (fun ω => mass K (killed X n ω) + S.indicator (fun _ => r) ω) := by
    intro ω
    dsimp only
    have hs : 0 ≤ S.indicator (fun _ => r) ω := indicator_nonneg (fun _ _ => hr) _
    by_cases hw : ω ∈ survives X n
    · have hx := hw n le_rfl
      rw [indicator_of_mem hw]
      have he : mass K (killed X n ω) = X n ω + K := by simp [mass, killed, hw, hx]
      rw [he]
      by_cases hrx : X n ω ≤ r
      · have ha : ω ∈ S := ⟨fun k hk => hw k (by omega), hx, hrx⟩
        rw [indicator_of_mem ha]
        linarith
      · linarith
    · rw [indicator_of_notMem hw]
      have he : mass K (killed X n ω) = 0 := by norm_num [mass, killed, hw]
      rwa [he, zero_add]
  have hineq := integral_mono ((integrable_const r).indicator (h.meas_survives n hn))
    ((mass_int h n hn).add ((integrable_const r).indicator hS)) hbound
  rw [integral_add' (mass_int h n hn) ((integrable_const r).indicator hS),
    integral_indicator_const _ (h.meas_survives n hn), integral_indicator_const _ hS] at hineq
  exact hineq.trans (add_le_add (mass_bound h hy n hn)
    (mul_le_mul_of_nonneg_right (small_bound h m n hm hn r hr) hr))


/-- Uniform one-sided survival estimate, including a possibly nonzero start.
See oracle/notes/ratio-one-general.md, Lemma 1. -/
theorem SurvivalInputs.survival_bound (h : SurvivalInputs P X N y K C)
    (hy : 0 ≤ y) (hK : 1 ≤ K) (hC : 1 ≤ C) (n : ℕ) (hn : n ≤ N) :
    √((n:ℝ)+1) * P.real (survives X n) ≤ 32*C*(y+K) := by
  have hC' : 0 < C := by linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : √((n:ℝ)+1) ≤ 16*C
    · have hb : 1 ≤ y+K := by linarith
      exact (mul_le_mul hsmall measureReal_le_one measureReal_nonneg (by positivity)).trans
        (by nlinarith)
    let m := n/2
    have hn0 : 0 < n := by
      by_contra! hzero
      have hz : n = 0 := by omega
      apply hsmall
      rw [hz]
      norm_num
      linarith
    have hm : m < n := by unfold m; omega
    have hs : √((n:ℝ)+1) ≤ 2*√((m:ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
      have hmn : n + 1 ≤ 4 * (m + 1) := by unfold m; omega
      norm_num
      exact_mod_cast hmn
    have hd : √((n:ℝ)+1) ≤ 2*√((n-m : ℕ) : ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
      have hmn : n + 1 ≤ 4 * (n-m) := by unfold m; omega
      norm_num
      exact_mod_cast hmn
    let r := √((n:ℝ)+1)/(16*C)
    have hr1 : 1 ≤ r := by
      unfold r
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hr : 0 ≤ r := by linarith
    have he : 16*C*r = √((n:ℝ)+1) := mul_div_cancel₀ _ (by positivity)
    have hscale : C * (1+r) / √((n-m : ℕ) : ℝ) ≤ 1/4 := by
      have hp : 0 < n-m := by omega
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hineq := (h.split_bound hy (by linarith) m n hm hn r hr).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale measureReal_nonneg) hr))
    have hrec := ih m hm (by omega)
    have hhalf := (mul_le_mul_of_nonneg_right hs
      (measureReal_nonneg (μ := P) (s := survives X m)))
    have htotal := mul_le_mul_of_nonneg_left hineq (show 0 ≤ 16*C by positivity)
    rw [← he] at hhalf ⊢
    linarith only [htotal, hhalf, hrec]

end OracleCount.GridCone
