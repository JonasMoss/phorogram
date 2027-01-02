module
public import RegularSecond.AIC.LogTilt
public import RegularSecond.Noise.MenuTransfer

/-! # Likelihood on a common cumulative grid
See oracle/notes/regular-ranking.md sections 13.2 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

def grid (f : ℝ → ℝ) (n M m : ℕ) (H : ℕ → ℝ) (j : ℕ) :=
  pr f m j + inc H (M/m) j / n

theorem grid_data (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hd : m ∣ M) (X : Fin n → ℝ) {j : ℕ} (hj : j ∈ range m) :
    grid f n M m (ecum f M X) j = masses (data m X) j := by
  obtain ⟨r,rfl⟩ := hd
  have hr : 0 < r := Nat.pos_of_mul_pos_left hM
  rw [grid,Nat.mul_div_cancel_left _ hm,← xi_eq_inc hf hm hr X (mem_range.mp hj)]
  simp only [xi,masses,data,dite_eq_left (mem_range.mp hj)]
  field_simp
  ring

private theorem log_diff {x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |log x - log y| ≤ |x-y|/c := by
  have aux (a b : ℝ) (ha : c ≤ a) (hb : c ≤ b) : log a - log b ≤ |a-b|/c := by
    have u := hc.trans_le ha
    have v := hc.trans_le hb
    rw [← log_div u.ne' v.ne']
    refine (log_le_sub_one_of_pos (div_pos u v)).trans ?_
    rw [div_sub_one v.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) v.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hb)
  exact abs_sub_le_iff.mpr ⟨aux x y hx hy,by rw [abs_sub_comm x y]; exact aux y x hy hx⟩

theorem linear_bridge (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m n M : ℕ} {H K : ℕ → ℝ} {d : ℝ},
      0 < m → 0 ≤ d → (∀ k, |H k - K k| ≤ d) →
      |empirical m (grid f n M m H) (pr f m) -
       empirical m (grid f n M m K) (pr f m)| ≤ C*d/n := by
  obtain ⟨F,hF,hbound⟩ := hf.bounded
  obtain ⟨s,hs,hp⟩ := hf.slopeData
  obtain ⟨B,hB,hjump⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ∑ j ∈ range m,
      |pr f (m+1) (j+1) - pr f (m+1) j| ≤ B / (m+1 : ℕ) :=
    ⟨_,by have := hs.energy_nonneg; positivity,fun m => hs.sum_jump hp m⟩
  let A := |log c| + |log F|
  refine ⟨2*A+B/c,by unfold A; positivity,fun {m n M H K d} hm hd h => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let q : ℝ := (m+1 : ℕ)
  have hq : 0 < q := by unfold q; positivity
  let p := pr f (m+1)
  let a := fun j => log (q*p j)
  let e := fun j => H (j*(M/(m+1))) - K (j*(M/(m+1)))
  have he (j) : |e j| ≤ d := h _
  have lo (j) (hj : j < m+1) : c ≤ q*p j := by
    rw [mul_comm]; exact (div_le_iff₀ hq).mp (pr_lower hf hb m.succ_pos (mem_range.mpr hj))
  have bd (j) (hj : j < m+1) : |a j| ≤ A := by
    have u : q*p j ≤ F := by
      rw [mul_comm]; exact (le_div_iff₀ hq).mp (hf.pr_le m.succ_pos hbound j)
    unfold a A
    exact abs_le.mpr ⟨by linarith [log_le_log hc (lo j hj),neg_le_abs (log c),abs_nonneg (log F)],
      by linarith [log_le_log (hc.trans_le (lo j hj)) u,le_abs_self (log F),abs_nonneg (log c)]⟩
  have jumps : ∑ j ∈ range m, |a (j+1)-a j| ≤ B/c := by
    refine le_trans (b := ∑ j ∈ range m, q*|p (j+1)-p j|/c) (sum_le_sum fun j hj => ?_) ?_
    · have := mem_range.mp hj
      exact (log_diff hc (lo (j+1) (by omega)) (lo j (by omega))).trans_eq
        (by rw [← mul_sub,abs_mul,abs_of_pos hq])
    rw [← sum_div,← mul_sum]
    apply div_le_div_of_nonneg_right _ hc.le
    rw [mul_comm]; exact (le_div_iff₀ hq).mp (hjump m)
  have eq : empirical (m+1) (grid f n M (m+1) H) p -
      empirical (m+1) (grid f n M (m+1) K) p =
      (∑ j ∈ range (m+1), a j * (e (j+1)-e j))/n := by
    rw [empirical,empirical,← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun j _ => by unfold grid inc a q e p; ring
  rw [eq,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [parts]
  have b (j) (hj : j < m+1) (i) := mul_le_mul (bd j hj) (he i) (abs_nonneg _) (by unfold A; positivity)
  have t : |∑ j ∈ range m, (a (j+1)-a j)*e (j+1)| ≤ B/c*d := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right jumps hd))
    rw [sum_mul]
    exact sum_le_sum fun j _ => by rw [abs_mul]; gcongr; apply he
  refine (abs_sub _ _).trans ?_
  apply le_trans (add_le_add (abs_sub _ _) t)
  rw [abs_mul,abs_mul]
  linarith [b m m.lt_succ_self (m+1),b 0 m.succ_pos 0]

private theorem stability {p u v δ : ℝ} (hp : 0 < p) (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (h : |u-p| ≤ δ*p) (e : |u-v| ≤ δ^2*p) :
    |pearson p u - pearson p v| ≤ 2*δ^3*p := by
  have a : |u-p+(v-p)| ≤ 3*δ*p := by
    have z := abs_le.mp h
    have y := abs_le.mp e
    have b : δ^2*p ≤ δ*p := mul_le_mul_of_nonneg_right (by nlinarith) hp.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [pearson,pearson,← sub_div,show (u-p)^2-(v-p)^2 = (u-p+(v-p))*(u-v) by ring]
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*p),div_le_iff₀ (by positivity)]
  rw [abs_mul]
  nlinarith only [mul_le_mul a e (abs_nonneg _) (by positivity),
    show 0 ≤ δ^3*p^2 by positivity]

theorem quadratic_bridge (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hd : m ∣ M) (hs : relative n ≤ 1/2)
    (hbudget : ∀ j ∈ range m, 2*d ≤ relative n ^ 2 * (n*pr f m j))
    {X : Fin n → ℝ} (h : close f m X) {H : ℕ → ℝ}
    (he : ∀ k, |ecum f M X k - H k| ≤ d) :
    |quadratic f m X - ∑ j ∈ range m, pearson (pr f m j) (grid f n M m H j)| ≤
      2*(n:ℝ)^(-(7/8):ℝ) := by
  have t : relative n ^ 3 = (n:ℝ)^(-(7/8):ℝ) := by
    rw [relative,← rpow_natCast,← rpow_mul (by positivity)]
    norm_num
  rw [quadratic,← sum_sub_distrib,← t]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ j ∈ range m, 2*relative n^3*pr f m j) (sum_le_sum fun j hj => ?_) ?_)
  · have hp := lt_of_lt_of_le (by positivity : 0 < c/m) (pr_lower hf hb hm hj)
    apply stability hp (by unfold relative; positivity) hs (h j hj)
    rw [← grid_data hf hm hn hM hd X hj,grid,grid,add_sub_add_left_eq_sub,← sub_div,
      abs_div,Nat.abs_cast,div_le_iff₀ (by positivity)]
    refine le_trans (b := 2*d) ?_ (by linarith only [hbudget j hj])
    let i := (j+1)*(M/m)
    let k := j*(M/m)
    unfold inc
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (he i)).1,(abs_le.mp (he k)).2],
      by linarith [(abs_le.mp (he i)).2,(abs_le.mp (he k)).1]⟩
  · rw [← mul_sum,hf.sum_pr hm,mul_one]

end OracleCount.RegularSecond.AIC.LogScore
