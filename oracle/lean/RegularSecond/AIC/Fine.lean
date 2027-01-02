module
public import RegularSecond.AIC.Envelope

/-! # Tilted comparison with one bin on grids finer than n^4
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Filter Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {n m : ℕ} {S : Contrast}

def EitherScore (f : ℝ → ℝ) (S : Contrast) :=
  (∀ {n : ℕ} m (X : Fin n → ℝ), S m X = lscv m X) ∨
  (∀ {n : ℕ} m (X : Fin n → ℝ), S m X = exactScore f m X)

theorem energy_le (m : ℕ) (X : Fin n → ℝ) (hn : 0 < n) : energy m X ≤ m := by
  have a : ∑ j ∈ range m, cells m X j ^ 2 ≤ (n:ℝ)^2 := by
    change ∑ j ∈ range m, ((#(hits m X j):ℕ):ℝ)^2 ≤ (n:ℝ)^2
    exact_mod_cast (sum_le_sum (s := range m) (fun j _ =>
      show (#(hits m X j))^2 ≤ #(hits m X j) * n by
        rw [sq]; exact Nat.mul_le_mul_left _ (count_le _ _ X _))).trans
      (by rw [← sum_mul, sq]; exact Nat.mul_le_mul_right _ (hits_total m X))
  exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (m:ℝ)/n^2)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem energy_sparse (hn : 8192 ≤ n) (hm : n^4 < m) {X : Fin n → ℝ}
    (hx : X ∉ crowded 8 m n) : energy m X ≤ 5/4*((m:ℝ)/n) := by
  have hm8 : 8 ≤ m := by have := Nat.le_self_pow (by decide : 4 ≠ 0) n; omega
  have h : ∑ j ∈ range m, cells m X j ^ 2 ≤ (n:ℝ)+2048 := by
    change ∑ j ∈ range m, ((#(hits m X j):ℕ):ℝ)^2 ≤ (n:ℝ)+2048
    exact_mod_cast (show ∑ j ∈ range m, (#(hits m X j))^2 ≤ n+2048 from
      sparse (by decide) hm8 hx)
  have hn' : (8192:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 < (n:ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)/n^2)).trans ?_
  field_simp
  nlinarith [(show 0 ≤ (m:ℝ) by positivity)]

theorem loss_energy (hf : UnitH1 f f') (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → ℝ} (hx : Inside X) :
    lossAt f m X ≤ energy m X + ∫ x, f x ^ 2 := by
  have h : ∑ j ∈ range m, xi f m X j ^ 2 ≤
      ∑ j ∈ range m, (cells m X j ^ 2 + (n:ℝ)^2 * pr f m j ^ 2) := by
    refine sum_le_sum fun j _ => ?_
    unfold xi cells
    nlinarith [mul_nonneg (by positivity :
      0 ≤ (count (1/m) 0 X (j:ℤ):ℝ)) (mul_nonneg (Nat.cast_nonneg n) (hf.pr_nonneg m j))]
  rw [lossAt_eq hf hm hn hx]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (m:ℝ)/n^2)) _).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, mul_add, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), sum_pr_sq hf hm, energy]
  ring

theorem score_bounds (hf : UnitH1 f f') (hs : EitherScore f S)
    (hn : 21 ≤ n) (hm : 0 < m) (X : Fin n → ℝ) :
    S 1 X ≤ 2 ∧ 2*(m:ℝ)/n - 11/10*energy m X - 2*(∫ x, f x ^ 2) ≤ S m X := by
  have hn' : (21:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 < (n:ℝ) := by linarith
  have b : 0 < (n:ℝ)-1 := by linarith
  have c (j : ℕ) : 0 ≤ energy j X := by unfold energy; positivity
  have d : 0 ≤ ∫ x, f x ^ 2 := by positivity
  rcases hs with h|h
  · have e (j : ℕ) : S j X = lscv j X := h j X
    rw [e 1, e m, lscv, lscv, penalty, penalty, Nat.cast_one]
    have u : 2*(1-energy 1 X)/((n:ℝ)-1) ≤ 2 :=
      (div_le_iff₀ b).mpr (by linarith [c 1])
    have v : 2*(m:ℝ)/n ≤ 2*(m:ℝ)/((n:ℝ)-1) := by gcongr; linarith
    have w : 2*energy m X/((n:ℝ)-1) ≤ energy m X/10 :=
      (div_le_iff₀ b).mpr (by nlinarith [c m])
    rw [mul_sub (2:ℝ) (m:ℝ),sub_div]
    constructor <;> linarith [c 1,c m]
  · have e (j : ℕ) : S j X = exactScore f j X := h j X
    rw [e 1,e m,exactScore,exactScore,perfect,perfect,Nat.cast_one]
    have u : 0 ≤ population f 1 := by unfold population; positivity
    have v : 2*(1-population f 1)/n ≤ 2 := (div_le_iff₀ a).mpr (by linarith)
    have w : 2*population f m/n ≤ 2*(∫ x, f x ^ 2) := by
      rw [div_le_iff₀ a, population, sum_pr_sq hf hm]
      nlinarith [bias_nonneg f (1/m) 0]
    rw [mul_sub (2:ℝ) (m:ℝ),sub_div]
    constructor <;> linarith [c 1,c m]

theorem fine_comparison (hf : UnitH1 f f') (hs : EitherScore f S) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n^4 < m → ∀ X : Fin n → ℝ, Inside X →
    ∀ t : ℝ, |t| ≤ 1/10 →
      S 1 X - S m X + t * (lossAt f m X - lossAt f 1 X) ≤ 2*m ∧
      (X ∉ crowded 8 m n →
        S 1 X - S m X + t * (lossAt f m X - lossAt f 1 X) < 0) := by
  let B := ∫ x, f x ^ 2
  have hb : 0 ≤ B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop 8192,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (10+10*B)] with n hn h m hm X hx t ht
  have hmn : n ≤ m := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans hm.le
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hmn
  have a : (n:ℝ) < (m:ℝ)/n := by
    rw [lt_div_iff₀ (by positivity), ← sq]
    exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_right hn' (by decide : 2 ≤ 4)) hm
  obtain ⟨u,v⟩ := score_bounds hf hs (by omega : 21 ≤ n) hm' X
  have l := loss_energy hf hn' hm' hx
  have l1 := loss_energy hf hn' one_pos hx
  have e1 := energy_le 1 X hn'
  rw [Nat.cast_one] at e1
  have p : 0 ≤ lossAt f m X := loss_nonneg _ _ _ _
  have q : 0 ≤ lossAt f 1 X := loss_nonneg _ _ _ _
  have w : t * (lossAt f m X - lossAt f 1 X) ≤
      (energy m X + 1 + 2*B)/10 := by
    unfold B
    nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  change 10+10*B ≤ (n:ℝ) at h
  unfold B at *
  rw [mul_div_assoc] at v
  constructor
  · linarith [energy_le m X hn']
  · intro bad
    linarith [energy_sparse hn hm bad]

/-- Every count competitive with one bin lies below a common integrable cap. -/
theorem competitive (hf : UnitH1 f f') (hs : EitherScore f S) :
    ∀ᶠ n : ℕ in atTop, ∃ H : (Fin n → ℝ) → ℝ, Integrable H (sampleLaw f n) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ m : ℕ, S m X ≤ S 1 X → (m:ℝ) ≤ H X := by
  obtain ⟨C,_,h⟩ := fine_envelope hf
  filter_upwards [fine_comparison hf hs, eventually_gt_atTop 0] with n b hn
  have := hf.isProbability_sample n
  obtain ⟨D,i,p,a,_⟩ := h n hn
  refine ⟨fun X => D X + (n:ℝ)^4,i.add (integrable_const _),?_⟩
  filter_upwards [a,hf.ae_mem n] with X hx hin m hm
  rcases le_or_gt m (n^4) with h|h
  · exact (show (m:ℝ) ≤ (n:ℝ)^4 by exact_mod_cast h).trans (le_add_of_nonneg_left (p X))
  · refine (hx m h ?_).trans (le_add_of_nonneg_right (by positivity))
    by_contra bad
    linarith [(b m h X hin 0 (by norm_num)).2 bad]

theorem winners (hf : UnitH1 f f') (hs : EitherScore f S) :
    ∀ᶠ n : ℕ in atTop, (∀ᵐ X ∂sampleLaw f n, ∃ m, Wins S X m) ∧
      ∀ p : (Fin n → ℝ) → ℕ, (∀ᵐ X ∂sampleLaw f n, Wins S X (p X)) →
      AEStronglyMeasurable (fun X => lossAt f (p X) X) (sampleLaw f n) →
      Integrable (fun X => lossAt f (p X) X) (sampleLaw f n) := by
  filter_upwards [competitive hf hs, eventually_gt_atTop 0] with n h hn
  obtain ⟨H,i,b⟩ := h
  have := hf.isProbability_sample n
  constructor
  · filter_upwards [b] with X hx
    let I := Icc 1 ⌊H X⌋₊
    have h1 : 1 ∈ I := mem_Icc.mpr ⟨le_rfl,Nat.le_floor (hx 1 le_rfl)⟩
    obtain ⟨m,hm,w⟩ := exists_min_image I (fun j => S j X) ⟨1,h1⟩
    refine ⟨m,(mem_Icc.mp hm).1,fun k hk => ?_⟩
    rcases le_total (S k X) (S 1 X) with a|a
    · exact w k (mem_Icc.mpr ⟨hk,Nat.le_floor (hx k a)⟩)
    · exact (w 1 h1).trans a
  · intro p hw hmeas
    refine (i.add (integrable_const (∫ x, f x ^ 2))).mono' hmeas ?_
    filter_upwards [b,hw,hf.ae_mem n] with X hx w hin
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ lossAt f (p X) X from loss_nonneg _ _ _ _)]
    exact (loss_energy hf hn w.1 hin).trans
      (add_le_add_left ((energy_le _ X hn).trans (hx _ (w.2 1 one_pos))) _)

theorem unrestricted_lower (hf : UnitDensity f f') {c : ℝ} (hc : 0 < c)
    (hc' : c < 1 / deviation f f') :
    ∀ᶠ n : ℕ in atTop, ∀ p : (Fin n → ℝ) → ℕ,
      ((∀ᵐ X ∂sampleLaw f n, Wins (@lscv) X (p X)) ∨
       (∀ᵐ X ∂sampleLaw f n, Wins (fun {n} => @exactScore n f) X (p X))) →
      AEStronglyMeasurable (fun X => lossAt f (p X) X) (sampleLaw f n) →
      unitRisk f n + c * unitGain f n ≤
        ∫ X, lossAt f (p X) X ∂sampleLaw f n := by
  have a : EitherScore f (@lscv) := .inl fun _ _ => rfl
  have b : EitherScore f (fun {n} => @exactScore n f) := .inr fun _ _ => rfl
  filter_upwards [both_costs hf hc hc', winners hf.toUnitH1 a, winners hf.toUnitH1 b]
    with n bound cv perf p hw hm
  exact bound p hw (hw.elim (fun w => cv.2 p w hm) (fun w => perf.2 p w hm))

end OracleCount.RegularSecond.AIC
