module
public import RegularSecond.AIC.Upper
public import RegularSecond.AIC.LogExpansion

/-! # Relative errors of all empirical cell masses on the integer menu
See oracle/notes/regular-ranking.md section 13.2. -/
open Filter MeasureTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {n m : ℕ} {c : ℝ}

def relative (n : ℕ) := (n:ℝ)^(-(7/24):ℝ)

def close (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  ∀ j ∈ range m, |masses (data m X) j - pr f m j| ≤ relative n * pr f m j

theorem pr_lower (hf : UnitH1 f f') (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    (hm : 0 < m) {j : ℕ} (hj : j ∈ range m) : c/m ≤ pr f m j := by
  have e : (∫ _ in ucell m j, c) = c/m := by
    rw [setIntegral_const,volume_ucell hm,smul_eq_mul]; ring
  rw [← e]
  exact setIntegral_mono_on (integrableOn_const (volume_ucell_ne m j))
    hf.integrable.integrableOn (measurableSet_ucell _ _) fun x hx =>
      hb x (ucell_subset hm (mem_range.mp hj) hx)

theorem rel_small : ∀ᶠ n : ℕ in atTop, relative n ≤ 1/2 := by
  filter_upwards [(tendsto_natCast_rpow (by norm_num : (0:ℝ)<7/24)).eventually_ge_atTop 2,
    eventually_gt_atTop 0] with n h hn
  rw [relative,rpow_neg (by positivity),← one_div]
  gcongr

theorem bridge_budget (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ j ∈ range m,
      2*(D*log n) ≤ relative n ^ 2 * (n*pr f m j) := by
  filter_upwards [eventually_log_le 2 (by norm_num : (0:ℝ)<1/12)
    (by positivity : 0 < c/(2*D)),menu_pos,eventually_gt_atTop 1] with n h p hn m hm j hj
  have a : (1:ℝ) < n := by exact_mod_cast hn
  have b : 0 < (n:ℝ) := by linarith
  have u : 0 < (m:ℝ) := by exact_mod_cast p m hm
  have l := log_pos a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pr_lower hf hb (p m hm) hj) b.le) (sq_nonneg _))
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ u]
  refine (mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ 2*(D*log n))).trans ?_
  rw [rpow_two] at h
  calc
    _ = (2*D)*(n:ℝ)^(1/3:ℝ)*log n^2 := by ring
    _ ≤ (2*D)*(n:ℝ)^(1/3:ℝ)*(c/(2*D)*(n:ℝ)^(1/12:ℝ)) := by gcongr
    _ = _ := by
      have e : relative n ^ 2 * n = (n:ℝ)^(1/3:ℝ)* (n:ℝ)^(1/12:ℝ) := by
        rw [relative,← rpow_natCast,← rpow_mul b.le,← rpow_add_one b.ne',← rpow_add b]
        congr 1; push_cast; ring
      rw [← mul_assoc (relative n ^ 2),e]; field_simp

theorem cell_budget (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ j ∈ range m,
      4*(20*log n) ≤ relative n ^ 2 * (n*pr f m j) := by
  filter_upwards [bridge_budget hf hc hb (D := 40) (by norm_num)] with n h m hm j hj
  exact le_trans (by ring_nf; exact le_rfl) (h m hm j hj)

theorem all_close (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∀ᶠ n : ℕ in atTop, (sampleLaw f n).real {X | ∃ m ∈ menu n, ¬close f m X} ≤
      2/(n:ℝ)^18 := by
  filter_upwards [cell_budget hf hc hb,menu_le,menu_pos,rel_small,eventually_gt_atTop 1]
    with n b l p s hn
  have := hf.isProbability_sample n
  have a : (1:ℝ) < n := by exact_mod_cast hn
  have r : 0 < (n:ℝ) := by linarith
  let x := 20*log n
  have hx : 0 < x := mul_pos (by norm_num) (log_pos a)
  let E := fun m j => {X : Fin n → ℝ | m ∈ menu n ∧ j ∈ range m ∧
    relative n * pr f m j < |masses (data m X) j - pr f m j|}
  have bound (m j : ℕ) : (sampleLaw f n).real (E m j) ≤ 2*exp (-x) := by
    by_cases h : m ∈ menu n ∧ j ∈ range m
    swap
    · have e : E m j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ w => h ⟨w.1,w.2.1⟩
      rw [e,measureReal_empty]; positivity
    let v := n*pr f m j
    have hv : 0 ≤ v := mul_nonneg r.le (hf.pr_nonneg _ _)
    have u : 4*x ≤ relative n ^ 2*v := b m h.1 j h.2
    have t : 4*x ≤ v := u.trans (mul_le_of_le_one_left hv
      (by nlinarith [show 0 ≤ relative n by unfold relative; positivity]))
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (single_cell hf (p m h.1) hx t j le_rfl)
    intro X w
    have e : masses (data m X) j - pr f m j = xi f m X j/n := by
      simp only [masses,data,dite_eq_left (mem_range.mp h.2),xi]
      field_simp
    have q := w.2.2
    rw [e,abs_div,Nat.abs_cast,lt_div_iff₀ r] at q
    have z : relative n * v ≤ |xi f m X j| := by unfold v; linarith
    change 4*v*x ≤ xi f m X j ^ 2
    rw [← sq_abs]
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold relative; positivity) z 2)
    linarith only [mul_le_mul_of_nonneg_right u hv]
  refine (measureReal_mono (s₂ := ⋃ m ∈ Icc 1 n, ⋃ j ∈ range n, E m j)
    ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      ((sum_le_sum fun m _ => (measureReal_biUnion_finset_le _ _).trans
        (sum_le_sum fun j _ => bound m j)).trans_eq ?_))
  · rintro X ⟨m,hm,w⟩
    unfold close at w
    push Not at w
    obtain ⟨j,hj,e⟩ := w
    exact Set.mem_iUnion₂.mpr ⟨m,mem_Icc.mpr ⟨p m hm,l m hm⟩,Set.mem_iUnion₂.mpr
      ⟨j,range_mono (l m hm) hj,hm,hj,e⟩⟩
  · simp only [sum_const,card_range,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    rw [exp_neg,show x = log ((n:ℝ)^20) by rw [log_pow]; norm_num [x],exp_log (by positivity)]
    field_simp

end OracleCount.RegularSecond.AIC.LogScore
