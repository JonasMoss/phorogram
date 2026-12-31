module
public import FactorFour.Limit
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! The limit constant is positive. Uniqueness of the best cuts already implies that
neighbouring heights differ. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC.Linear Penalised.Local
variable {k : ℕ} {w η : ℝ} {s : Fin (k+1) → ℝ} {f : ℝ → ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ}

/-- Moving a cut between two bins of equal height does not change the histogram. -/
theorem step_move {j : Fin (k+1)} {c : Fin k → ℝ} {t : Fin (k+1) → ℝ} (hs : Monotone s)
    (ht : Monotone t) (h : ∀ i, i ≠ j → t i = s i)
    (hc : ∀ i i' : Fin k, i.succ = j → i'.castSucc = j → c i = c i')
    (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) : step t c = step s c := by
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr h0
  obtain ⟨i',hi'⟩ := Fin.exists_castSucc_eq.mpr h1
  have hne : i ≠ i' := by
    rintro rfl
    exact absurd hi' (Fin.castSucc_lt_succ (i := i)).ne
  have hcc := hc i i' rfl hi'
  funext x
  -- the two bins next to the cut together form one interval
  have two {r : Fin (k+1) → ℝ} (hr : Monotone r) :
      (Ico (r i.castSucc) (r i.succ)).indicator (fun _ => c i) x +
        (Ico (r i'.castSucc) (r i'.succ)).indicator (fun _ => c i') x =
      (Ico (r i.castSucc) (r i'.succ)).indicator (fun _ => c i) x := by
    rw [hi',← hcc]
    have a : r i.castSucc ≤ r i.succ := hr (Fin.castSucc_le_succ i)
    have b : r i.succ ≤ r i'.succ := by rw [← hi']; exact hr (Fin.castSucc_le_succ i')
    by_cases h1 : x < r i.succ <;> by_cases h2 : r i.castSucc ≤ x <;>
      by_cases h3 : x < r i'.succ <;> simp [indicator,h1,h2,h3] <;> intros <;> linarith
  have hsp {r : Fin (k+1) → ℝ} : step r c x =
      ((Ico (r i.castSucc) (r i.succ)).indicator (fun _ => c i) x +
        (Ico (r i'.castSucc) (r i'.succ)).indicator (fun _ => c i') x) +
      ∑ l ∈ (Finset.univ.erase i).erase i',
        (Ico (r l.castSucc) (r l.succ)).indicator (fun _ => c l) x := by
    let g := fun l : Fin k => (Ico (r l.castSucc) (r l.succ)).indicator (fun _ => c l) x
    have e1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
    have e2 := Finset.add_sum_erase (Finset.univ.erase i) g
      (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ i'⟩)
    change ∑ l, g l = g i + g i' + ∑ l ∈ _, g l
    linarith
  rw [hsp,hsp,two hs,two ht,h i.castSucc (Fin.castSucc_lt_succ (i := i)).ne,
    h i'.succ (by rw [← hi']; exact (Fin.castSucc_lt_succ (i := i')).ne')]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have h2 : l ≠ i' := (Finset.mem_erase.mp hl).1
  have h3 : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  rw [h l.castSucc (fun e => h2 (Fin.castSucc_injective _ (e.trans hi'.symm))),
    h l.succ (fun e => h3 (Fin.succ_injective _ e))]

/-- Uniqueness of the best cuts forces a jump at every interior cut, for any loss L that the bin
averages minimize. -/
theorem jump_ne {L : (ℝ → ℝ) → ℝ} (hw : 0 < w) (hb : BestFor (fun t => L (average f t)) w s)
    (hL : ∀ t ∈ Cuts k w, step t (height f s) = step s (height f s) →
      L (average f t) ≤ L (step t (height f s))) (hη : Room k w s η)
    {j : Fin (k+1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) : jump (height f s) j ≠ 0 := by
  intro hz
  let v : Fin (k+1) → ℝ := Pi.single j η
  have hv : Moves v := ⟨Pi.single_eq_of_ne h0.symm _,Pi.single_eq_of_ne h1.symm _⟩
  have hn : ‖v‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη.pos.le).mpr fun i => ?_
    by_cases h : i = j
    · subst h; simp [v,abs_of_pos hη.pos]
    · simp [v,Pi.single_eq_of_ne h,hη.pos.le]
  have ht := hη.mem v hv hn
  have hne : s + v ≠ s := fun h => by
    have := congrFun h j
    simp [v,hη.pos.ne'] at this
  have hstep : step (s+v) (height f s) = step s (height f s) := by
    refine step_move (mono hw.le hb.mem) (mono hw.le ht)
      (fun i hi => by simp [v,Pi.single_eq_of_ne hi]) (fun i i' hi hi' => ?_) h0 h1
    have := hz
    unfold jump at this
    have a : (Fin.cons 0 (height f s) : Fin (k+1) → ℝ) j = height f s i := by rw [← hi]; simp
    have b : (Fin.snoc (height f s) 0 : Fin (k+1) → ℝ) j = height f s i' := by rw [← hi']; simp
    rw [a,b] at this
    linarith
  have h2 := hL _ ht hstep
  rw [hstep] at h2
  exact absurd (hb.unique _ ht hne) (not_lt.mpr h2)

theorem coef_ne (hf : Density f) (hw : 0 < w) (hb : BestCuts f k w s) (hη : Room k w s η)
    {j : Fin (k+1)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last k) : (squares f s).coef j ≠ 0 :=
  mul_ne_zero two_ne_zero (jump_ne hw hb (fun _ ht _ => average_best hw ht hf _) hη h0 h1)

theorem peak_int (hf : Density P.f) (hD : ContinuousOn P.D (Cuts k w)) (hη : Room k w P.s η)
    (hQ : Approx P Q) {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d) (hE : Integrable E (paths k))
    (ht : ∀ᵐ p ∂paths k, Tame P η d (E p) p) : Integrable (peak P Q) (paths k) := by
  have hm : AEStronglyMeasurable (peak P Q) (paths k) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => (window_meas (n:ℝ)).aestronglyMeasurable)
      (ht.mono fun _ h => (window_limit hf hD hη hQ h hd).comp tendsto_natCast_atTop_atTop)
  refine hE.mono' hm (ht.mono fun p h => ?_)
  have : Nonempty {u : Fin (k+1) → ℝ // Moves u} := ⟨⟨0,rfl,rfl⟩⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (peak_nonneg hf hQ hη.pos h hd)]
  exact ciSup_le fun u => limit_le hf hQ hη.pos h hd u.2

/-- Brownian motion at a positive time is not bounded above. -/
theorem B_unbounded (b : ℝ) : ¬ ∀ᵐ q ∂law, B q 1 ≤ b := by
  intro ha
  have hf : MeasurePreserving Prod.fst law wiener := measurePreserving_fst
  have h : HasLaw (fun p : Pair => p.1 1 - p.1 0) (gaussianReal 0 1) law := by
    have hj := (wiener_brownian.toIsPreBrownianReal.hasLaw_sub 1 0).comp hf.hasLaw
    simpa [Function.comp_def,Pi.sub_def] using hj
  have hb : ∀ᵐ x ∂gaussianReal 0 1, x ≤ b := by
    apply (h.ae_iff (p := fun x => x ≤ b) (by fun_prop)).mp
    filter_upwards [ha] with p hp
    norm_num [B,W] at hp
    linarith
  have hv : ∀ᵐ x : ℝ, x ≤ b := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hb
  rw [ae_iff] at hv
  simp only [not_le] at hv
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ)
    (show (Ioi b).Nonempty from nonempty_Ioi)).ne' hv

theorem B_unbounded_neg (b : ℝ) : ¬ ∀ᵐ q ∂law, -B q 1 ≤ b := by
  intro ha
  have hf : MeasurePreserving Prod.fst law wiener := measurePreserving_fst
  have h : HasLaw (fun p : Pair => p.1 0 - p.1 1) (gaussianReal 0 1) law := by
    have hj := (wiener_brownian.toIsPreBrownianReal.hasLaw_sub 0 1).comp hf.hasLaw
    simpa [Function.comp_def,Pi.sub_def] using hj
  have hb : ∀ᵐ x ∂gaussianReal 0 1, x ≤ b := by
    apply (h.ae_iff (p := fun x => x ≤ b) (by fun_prop)).mp
    filter_upwards [ha] with p hp
    norm_num [B,W] at hp
    linarith
  have hv : ∀ᵐ x : ℝ, x ≤ b := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hb
  rw [ae_iff] at hv
  simp only [not_le] at hv
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ)
    (show (Ioi b).Nonempty from nonempty_Ioi)).ne' hv

theorem constant_pos (hf : Density P.f) (hD : ContinuousOn P.D (Cuts k w)) (hw : 0 < w)
    (hk : 2 ≤ k) (hs : P.s ∈ Cuts k w) (hc : ∀ j, j ≠ 0 → j ≠ Fin.last k → P.coef j ≠ 0)
    (hη : Room k w P.s η) (hQ : Approx P Q) {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d)
    (hE : Integrable E (paths k)) (ht : ∀ᵐ p ∂paths k, Tame P η d (E p) p) :
    0 < constant P Q := by
  have hn : 0 ≤ᵐ[paths k] peak P Q := ht.mono fun p h => peak_nonneg hf hQ hη.pos h hd
  refine (integral_nonneg_of_ae hn).lt_of_ne fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn
    (peak_int hf hD hη hQ hd hE ht)).mp he.symm
  let j : Fin (k+1) := ⟨1,by omega⟩
  have h0 : j ≠ 0 := fun h => by simpa [j] using congrArg Fin.val h
  have h1 : j ≠ Fin.last k := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
  have hg : 0 < ext P.f (P.s j) := by
    have := mem01 hw.le hs j
    rw [ext_eq this]; exact hf.pos _ this
  let u : Fin (k+1) → ℝ := Pi.single j (ext P.f (P.s j))⁻¹
  have hu : Moves u := ⟨Pi.single_eq_of_ne h0.symm _,Pi.single_eq_of_ne h1.symm _⟩
  have hc := hc j h0 h1
  have hall : ∀ᵐ p ∂paths k, P.coef j * B (p j) 1 ≤ Q u := by
    filter_upwards [hz,ht] with p hp h
    have := peak_ge hf hQ hη.pos h hd hu
    rw [hp] at this
    have hs : ∑ i, P.coef i * B (p i) (ext P.f (P.s i) * u i) = P.coef j * B (p j) 1 := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [u,hg.ne']
      · intro i _ hi
        simp [u,Pi.single_eq_of_ne hi]
    rw [limitValue,hs] at this
    simpa using this
  have hall' : ∀ᵐ q ∂law, P.coef j * B q 1 ≤ Q u := by
    rw [← (eval_mp (k := k) j).map_eq]
    exact (ae_map_iff (eval_mp j).measurable.aemeasurable
      (measurableSet_le ((B_meas 1).const_mul _) measurable_const)).mpr hall
  rcases lt_or_gt_of_ne hc with h | h
  · refine B_unbounded_neg (Q u / -P.coef j) (hall'.mono fun q hq => ?_)
    rw [le_div_iff₀ (by linarith)]; linarith
  · refine B_unbounded (Q u / P.coef j) (hall'.mono fun q hq => ?_)
    rw [le_div_iff₀ h]; linarith

end OracleCount.FactorFour
