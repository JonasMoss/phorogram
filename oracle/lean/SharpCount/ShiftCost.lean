module

public import SharpCount.Shift
public import SharpCount.LocalBins

/-! # The shift argument

Step 1 of the rigidity lemma. Adding a slope t on one cell of the mesh changes the cost of a
partition by 2t times the integral of its slope over the cell, up to t². So the slopes of two nearly
optimal partitions agree on the cell, up to a second difference of the least cost
(`slope_compare`). The mean of the second difference is of order t² (`second_mean`), because the
shifted Gaussian law is close to the original one. The constant does not depend on the length of the
chain. The ends of the chain may be random, if they do not depend on the increments in the cell. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- The path that has slope one on the cells y, …, y+H-1 and is constant elsewhere. -/
def ramp (δ : ℝ) (y H x : ℕ) : ℝ :=
  ∑ l ∈ Finset.range x, if l ∈ Finset.Ico y (y+H) then δ else 0

/-- The path W with slope t added on the cell. -/
def bend (δ : ℝ) (W : ℕ → ℝ) (t : ℝ) (y H x : ℕ) : ℝ := W x + t * ramp δ y H x

section
variable {δ t : ℝ} {W V : ℕ → ℝ} {π π' : Finset ℕ} {p q m y H x i j : ℕ}

theorem path_shift (hδ : 0 < δ) (g : ℕ → ℝ) (t : ℝ) (y H : ℕ) :
    path δ (shift (t*√δ) (Finset.Ico y (y+H)) g) = bend δ (path δ g) t y H := by
  ext x
  have h : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  unfold path shift bend ramp
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · linear_combination t*h
  · simp

theorem ramp_sub (δ : ℝ) (y H : ℕ) (h : i ≤ j) : ramp δ y H j - ramp δ y H i =
    ∑ l ∈ Finset.Ico i j, if l ∈ Finset.Ico y (y+H) then δ else 0 := by
  rw [Finset.sum_Ico_eq_sub _ h]; rfl

theorem ramp_mono (hδ : 0 < δ) (h : i ≤ j) : 0 ≤ ramp δ y H j - ramp δ y H i := by
  rw [ramp_sub δ y H h]; positivity

theorem ramp_le (hδ : 0 < δ) (h : i ≤ j) : ramp δ y H j - ramp δ y H i ≤ wid δ i j := by
  rw [ramp_sub δ y H h, ← mul_one (wid δ i j), ← sum_const_cells h]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs <;> linarith

theorem ramp_le_cell (hδ : 0 < δ) (h : i ≤ j) : ramp δ y H j - ramp δ y H i ≤ H*δ := by
  rw [ramp_sub δ y H h, ← Finset.sum_filter]
  calc _ ≤ ∑ _l ∈ Finset.Ico y (y+H), δ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
          fun _ _ _ => hδ.le
    _ = _ := by rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]

/-- The slope of V may be averaged over the bins against the slope of A. -/
theorem slope_average (hδ : 0 < δ) (A V : ℕ → ℝ) (hp : p ∈ π) (hq : q ∈ π) (hpq : p ≤ q) :
    ∑ x ∈ Finset.Ico p q, δ * (Slp δ A π x * Slp δ V π x) =
      ∑ x ∈ Finset.Ico p q, Slp δ A π x * (V (x+1) - V x) := by
  refine chain_induct (P := fun q => ∑ x ∈ Finset.Ico p q, δ * (Slp δ A π x * Slp δ V π x) =
    ∑ x ∈ Finset.Ico p q, Slp δ A π x * (V (x+1) - V x)) hp (by simp)
    (fun s e hs he h1 h2 h3 ih => ?_) q hq hpq
  rw [← Finset.sum_Ico_consecutive _ h1 h2.le, ← Finset.sum_Ico_consecutive _ h1 h2.le, ih]
  congr 1
  have h4 : ∀ x ∈ Finset.Ico s e, lo π x = s ∧ hi π x = e := fun x hx => by
    rw [Finset.mem_Ico] at hx
    exact ⟨lo_eq hs hx.1 hx.2 h3, hi_eq he hx.1 hx.2 h3⟩
  have h5 : ∑ x ∈ Finset.Ico s e, δ * (Slp δ A π x * Slp δ V π x) =
      ∑ _x ∈ Finset.Ico s e, δ * (slp δ A s e * slp δ V s e) :=
    Finset.sum_congr rfl fun x hx => by rw [Slp, Slp, (h4 x hx).1, (h4 x hx).2]
  have h6 : ∑ x ∈ Finset.Ico s e, Slp δ A π x * (V (x+1) - V x) =
      ∑ x ∈ Finset.Ico s e, slp δ A s e * (V (x+1) - V x) :=
    Finset.sum_congr rfl fun x hx => by rw [Slp, (h4 x hx).1, (h4 x hx).2]
  have h7 := (wid_pos hδ h2).ne'
  have h8 : V e - V s = wid δ s e * slp δ V s e := by rw [slp]; field_simp
  rw [h5, h6, sum_const_cells h2.le, ← Finset.mul_sum, Finset.sum_Ico_sub V h2.le, h8]
  ring

/-- Integral of the slope over the cell. -/
def cellSlope (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (y H : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico y (y+H), δ * Slp δ W π x

theorem ramp_sum (F : ℕ → ℝ) (h1 : p ≤ y) (h2 : y+H ≤ q) :
    ∑ x ∈ Finset.Ico p q, F x * (ramp δ y H (x+1) - ramp δ y H x) =
      ∑ x ∈ Finset.Ico y (y+H), δ * F x := by
  have e (x : ℕ) : F x * (ramp δ y H (x+1) - ramp δ y H x) =
      if x ∈ Finset.Ico y (y+H) then δ * F x else 0 := by
    rw [ramp, ramp, Finset.sum_range_succ, add_sub_cancel_left]
    split_ifs <;> ring
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

/-- The cost for the bent path. -/
theorem cost_bend (hδ : 0 < δ) (hp : p ∈ π) (hq : q ∈ π) (h1 : p ≤ y) (h2 : y+H ≤ q) (t : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ H*δ ∧ tot (cst δ (bend δ W t y H)) π p q =
      tot (cst δ W) π p q + 2*t*cellSlope δ W π y H + t^2*r := by
  have hpq : p ≤ q := by omega
  set E := ramp δ y H
  have hs (x : ℕ) : Slp δ (bend δ W t y H) π x = Slp δ W π x + t * Slp δ E π x := by
    unfold Slp slp bend; ring
  have e1 := slope_average hδ W E hp hq hpq
  have e2 := slope_average hδ E E hp hq hpq
  rw [ramp_sum _ h1 h2] at e1 e2
  refine ⟨∑ x ∈ Finset.Ico y (y+H), δ * Slp δ E π x, ?_, ?_, ?_⟩
  · rw [← e2]
    exact Finset.sum_nonneg fun x _ => mul_nonneg hδ.le (mul_self_nonneg _)
  · have h3 : ∀ x ∈ Finset.Ico y (y+H), δ * Slp δ E π x ≤ δ * 1 := fun x hx => by
      rw [Finset.mem_Ico] at hx
      have h4 := lo_le π x
      have h5 := lt_hi hq (show x < q by omega)
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      rw [Slp, slp, div_le_one (wid_pos hδ (by omega))]
      exact ramp_le hδ (by omega)
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
  · rw [tot_cst, tot_cst, cellSlope, ← e1, ← e2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hs]; ring

/-- Second difference of the least cost, plus a term that makes it nonnegative. -/
def second (δ : ℝ) (W : ℕ → ℝ) (t : ℝ) (y H p q : ℕ) : ℝ :=
  2 * best (cst δ W) p q - best (cst δ (bend δ W t y H)) p q -
    best (cst δ (bend δ W (-t) y H)) p q + 2*(H*δ)*t^2

/-- **The slopes of two nearly optimal partitions**, (4.7) in the note. -/
theorem slope_compare (hδ : 0 < δ) (hp : p ∈ π) (hq : q ∈ π) (hp' : p ∈ π') (hq' : q ∈ π')
    (h1 : p ≤ y) (h2 : y+H ≤ q) {z z' : ℝ} (hz : tot (cst δ W) π p q ≤ best (cst δ W) p q + z)
    (hz' : tot (cst δ W) π' p q ≤ best (cst δ W) p q + z') (t : ℝ) :
    2*t*(cellSlope δ W π y H - cellSlope δ W π' y H) ≤ second δ W t y H p q + z + z' := by
  have hpq : p ≤ q := by omega
  obtain ⟨r, -, r1, e⟩ := cost_bend (W := W) hδ hp hq h1 h2 (-t)
  obtain ⟨r', -, r1', e'⟩ := cost_bend (W := W) hδ hp' hq' h1 h2 t
  have b := best_le_tot (G := cst δ (bend δ W (-t) y H)) hp hq hpq
  have b' := best_le_tot (G := cst δ (bend δ W t y H)) hp' hq' hpq
  have c : t^2*r ≤ t^2*(H*δ) := by gcongr
  have c' : t^2*r' ≤ t^2*(H*δ) := by gcongr
  rw [neg_sq] at e
  unfold second
  linarith

theorem second_nonneg (hδ : 0 < δ) (h1 : p ≤ y) (h2 : y+H ≤ q) (t : ℝ) :
    0 ≤ second δ W t y H p q := by
  obtain ⟨π, hp, hq, h⟩ := exists_best (cst δ W) (show p ≤ q by omega)
  have := slope_compare (W := W) hδ hp hq hp hq h1 h2 (z := 0) (z' := 0) (by rw [h, add_zero])
    (by rw [h, add_zero]) t
  simpa using this

/-! ### The size of a first difference -/

theorem Grow.bent {Y : ℝ} (hg : Grow δ W m y Y) (hδ : 0 < δ) (hr : H*δ ≤ 1) (ht : |t| ≤ 1) :
    Grow δ (bend δ W t y H) m y (Y+1) := by
  intro x hx
  have h1 : |ramp δ y H x - ramp δ y H y| ≤ 1 := by
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (ramp_mono hδ h)]; exact (ramp_le_cell hδ h).trans hr
    · rw [abs_of_nonneg (ramp_mono hδ h)]; exact (ramp_le_cell hδ h).trans hr
  have h2 : bend δ W t y H x - bend δ W t y H y = (W x - W y) +
      t * (ramp δ y H x - ramp δ y H y) := by unfold Mesh.bend; ring
  have h3 : |t * (ramp δ y H x - ramp δ y H y)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (ramp δ y H x - ramp δ y H y)]
  have h4 : 0 ≤ |(x:ℝ) - y| * δ := by positivity
  rw [h2]
  linarith [abs_add_le (W x - W y) (t * (ramp δ y H x - ramp δ y H y)), hg x hx]

theorem cellSlope_le {Y : ℝ} (hg : Grow δ W m y Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 0 ≤ Y)
    (hH : 0 < H) (hr : H*δ ≤ 1) (hp : p ∈ π) (hq : q ∈ π) (hqm : q ≤ m) (h1 : p ≤ y)
    (h2 : y+H ≤ q) (hex : tot (cst δ W) π p q = best (cst δ W) p q) :
    |cellSlope δ W π y H| ≤ 2000*(1+Y)^2 := by
  have h := cell_slope hg hδ hδ1 hY hH hr hp hq hqm h1 h2 (by linarith)
  have h3 : ∑ x ∈ Finset.Ico y (y+H), δ * |Slp δ W π x| ≤ 2000*(1+Y)^2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (h.trans (le_of_eq ?_))
    ring
  refine le_trans ?_ h3
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_pos hδ]

/-- A first difference of the least cost is at most a multiple of t. -/
theorem first_diff {Y : ℝ} (hg : Grow δ W m y Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 0 ≤ Y)
    (hH : 0 < H) (hr : H*δ ≤ 1) (hqm : q ≤ m) (h1 : p ≤ y) (h2 : y+H ≤ q) (ht : |t| ≤ 1) :
    |best (cst δ W) p q - best (cst δ (bend δ W t y H)) p q| ≤ 4001*|t| * (2+Y)^2 := by
  have hpq : p ≤ q := by omega
  have hY1 : (1+Y)^2 ≤ (2+Y)^2 := by gcongr; linarith
  have hY2 : 1 ≤ (2+Y)^2 := one_le_pow₀ (by linarith)
  have ht2 : t^2 ≤ |t| := by
    rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg t) ht
  have back : bend δ (bend δ W t y H) (-t) y H = W := by ext x; unfold Mesh.bend; ring
  have aux {V : ℕ → ℝ} {u Z : ℝ} (hu : |u| = |t|) (hg : Grow δ V m y Z) (hZ : 0 ≤ Z)
      (hZY : 1+Z ≤ 2+Y) :
      best (cst δ (bend δ V u y H)) p q - best (cst δ V) p q ≤ 4001*|t| * (2+Y)^2 := by
    obtain ⟨π, hp, hq, h⟩ := exists_best (cst δ V) hpq
    obtain ⟨r, r0, r1, e⟩ := cost_bend (W := V) hδ hp hq h1 h2 u
    have b := best_le_tot (G := cst δ (bend δ V u y H)) hp hq hpq
    have s := cellSlope_le hg hδ hδ1 hZ hH hr hp hq hqm h1 h2 h
    have s1 : u * cellSlope δ V π y H ≤ |t| * (2000*(2+Y)^2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hu]
      gcongr
      exact s.trans (by gcongr)
    have s2 : u^2*r ≤ |t| * (2+Y)^2 := by
      have : u^2 = t^2 := by rw [← sq_abs, hu, sq_abs]
      rw [this]
      calc t^2*r ≤ t^2*1 := by gcongr; exact r1.trans hr
        _ ≤ |t| * 1 := by linarith
        _ ≤ _ := by gcongr
    linarith
  have a1 := aux (u := t) rfl hg hY (by linarith)
  have a2 := aux (u := -t) (abs_neg t) (hg.bent hδ hr ht) (by linarith) (by linarith)
  rw [back] at a2
  rw [abs_le]
  constructor <;> linarith

end

/-! ### The mean of the second difference -/

/-- A functional with random parameters is measurable. -/
theorem random_measurable {P Q : (ℕ → ℝ) → ℕ} (hP : Measurable P) (hQ : Measurable Q)
    {f : ℕ → ℕ → (ℕ → ℝ) → ℝ} (hf : ∀ p q, Measurable (f p q)) :
    Measurable fun g => f (P g) (Q g) g := by
  have h : Measurable fun x : (ℕ × ℕ) × (ℕ → ℝ) => f x.1.1 x.1.2 x.2 :=
    measurable_from_prod_countable_right fun x => hf x.1 x.2
  exact h.comp ((hP.prodMk hQ).prodMk measurable_id)

/-- The least cost between random ends is measurable. -/
theorem best_random_measurable {P Q : (ℕ → ℝ) → ℕ} (hP : Measurable P) (hQ : Measurable Q)
    {F : (ℕ → ℝ) → ℕ → ℝ} (hF : Continuous F) (δ : ℝ) :
    Measurable fun g => best (cst δ (F g)) (P g) (Q g) :=
  random_measurable (f := fun p q g => best (cst δ (F g)) p q) hP hQ fun p q =>
    ((best_cst_continuous δ p q).comp hF).measurable

theorem bend_continuous (δ t : ℝ) (y H : ℕ) : Continuous fun g => bend δ (path δ g) t y H := by
  refine continuous_pi fun x => ?_
  unfold bend
  exact (path_continuous δ x).add continuous_const

/-- **The second difference has mean of order t²**, uniformly in the mesh and in the chain. -/
theorem second_mean : ∃ C : ℝ, 0 < C ∧ ∀ (δ t : ℝ) (y H m : ℕ), 0 < δ → δ ≤ 1 → 0 < H →
    H*δ ≤ 1 → 0 < t → t ≤ 1 → ∀ P Q : (ℕ → ℝ) → ℕ, Measurable P → Measurable Q →
    (∀ g, P g ≤ y) → (∀ g, y+H ≤ Q g) → (∀ g, Q g ≤ m) →
    (∀ g θ, P (shift θ (Finset.Ico y (y+H)) g) = P g) →
    (∀ g θ, Q (shift θ (Finset.Ico y (y+H)) g) = Q g) →
    Integrable (fun g => second δ (path δ g) t y H (P g) (Q g)) gaussLaw ∧
      ∫ g, second δ (path δ g) t y H (P g) (Q g) ∂gaussLaw ≤ C*t^2 := by
  obtain ⟨C, hC, hgrow⟩ := exists_growth
  refine ⟨4001^2*(8*(16+C))/2 + 3, by positivity,
    fun δ t y H m hδ hδ1 hH hr ht ht1 P Q hP hQ hPy hQy hQm hPs hQs => ?_⟩
  obtain ⟨Y, hYm, hY0, hYi, hYe, hg⟩ := hgrow δ hδ hδ1 y m
  set e := Finset.Ico y (y+H)
  let F (g : ℕ → ℝ) : ℝ := best (cst δ (path δ g)) (P g) (Q g) -
    best (cst δ (bend δ (path δ g) (-t) y H)) (P g) (Q g)
  have hFm : Measurable F := (best_random_measurable hP hQ (path_cont δ) δ).sub
    (best_random_measurable hP hQ (bend_continuous δ (-t) y H) δ)
  have ht' : |(-t)| ≤ 1 := by rwa [abs_neg, abs_of_pos ht]
  have hF2 (g : ℕ → ℝ) : F g ^ 2 ≤ 4001^2*t^2*(8*(16 + Y g ^ 4)) := by
    have h := first_diff (hg g) hδ hδ1 (hY0 g) hH hr (hQm g) (hPy g) (hQy g) ht'
    rw [abs_neg, abs_of_pos ht] at h
    have h1 : (2 + Y g)^4 ≤ 8*(16 + Y g ^ 4) := by
      have h2 : (2 + Y g)^2 ≤ 2*(4 + Y g ^ 2) := by nlinarith [sq_nonneg (Y g - 2)]
      calc (2 + Y g)^4 = ((2 + Y g)^2)^2 := by ring
        _ ≤ (2*(4 + Y g ^ 2))^2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (Y g ^ 2 - 4)]
    calc F g ^ 2 = |F g|^2 := (sq_abs _).symm
      _ ≤ (4001*t*(2+Y g)^2)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 4001^2*t^2*(2+Y g)^4 := by ring
      _ ≤ _ := by gcongr
  have hbi : Integrable (fun g => 4001^2*t^2*(8*(16 + Y g ^ 4))) gaussLaw :=
    (((integrable_const 16).add hYi).const_mul 8).const_mul _
  have hFi : Integrable (fun g => F g ^ 2) gaussLaw :=
    hbi.mono' (hFm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hF2 g)
  have hFe : ∫ g, F g ^ 2 ∂gaussLaw ≤ 4001^2*t^2*(8*(16+C)) := by
    refine (integral_mono hFi hbi hF2).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_add (integrable_const 16) hYi]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
  have hcard : (e.card:ℝ)*(t*√δ)^2 = t^2*(H*δ) := by
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, mul_pow, Real.sq_sqrt hδ.le]; ring
  have ht2 : t^2*(H*δ) ≤ t^2 := mul_le_of_le_one_right (sq_nonneg t) hr
  obtain ⟨i1, i2⟩ := shift_diff (t*√δ) e (by rw [hcard]; exact ht2.trans (pow_le_one₀ ht.le ht1))
    hFm hFi
  have hsh (g : ℕ → ℝ) : F (shift (t*√δ) e g) = best (cst δ (bend δ (path δ g) t y H)) (P g) (Q g) -
      best (cst δ (path δ g)) (P g) (Q g) := by
    have back : bend δ (bend δ (path δ g) t y H) (-t) y H = path δ g := by
      ext x; unfold bend; ring
    simp only [F]
    rw [hPs, hQs, path_shift hδ g t y H, back]
  have heq (g : ℕ → ℝ) : second δ (path δ g) t y H (P g) (Q g) =
      (F g - F (shift (t*√δ) e g)) + 2*(H*δ)*t^2 := by
    rw [hsh]; unfold second F; ring
  simp only [heq]
  refine ⟨i1.add (integrable_const _), ?_⟩
  rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hcard] at i2
  linarith

end OracleCount.SharpCount.Mesh
