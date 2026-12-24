module
public import SharpRisk.Squares
import Mathlib.Tactic

/-! Empirical interval trees. Node costs are in units of n times integrated
loss. The clipped band ignores terminal bias and the noise in the root. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

inductive Tree where
  | leaf
  | split (t : ℝ) (L R : Tree)

def Tree.Valid (η l r : ℝ) : Tree → Prop
  | .leaf => l < r
  | .split t L R => l < t ∧ t < r ∧ η*(r-l) ≤ t-l ∧ η*(r-l) ≤ r-t ∧
      L.Valid η l t ∧ R.Valid η t r

def Tree.fold (s : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (l r : ℝ) : Tree → ℝ
  | .leaf => d l r
  | .split t L R => s l t r + L.fold s d l t + R.fold s d t r

def trueEnergy (f : ℝ → ℝ) (n : ℕ) (l t r : ℝ) : ℝ :=
  n * (bias f l r - bias f l t - bias f t r)

def noiseEnergy (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (l t r : ℝ) : ℝ :=
  n * (massErr f X l t ^2 / (t-l) + massErr f X t r ^2 / (r-t) - massErr f X l r ^2 / (r-l))

def nodeScore (f : ℝ → ℝ) (m a b M : ℝ) {n : ℕ} (X : Fin n → ℝ) (l t r : ℝ) : ℝ :=
  if a ≤ m*(r-l) ∧ m*(r-l) ≤ b then
    min (trueEnergy f n l t r) (min (noiseEnergy f X l t r) M)
  else 0

def Tree.score (f : ℝ → ℝ) (m a b M : ℝ) {n : ℕ} (X : Fin n → ℝ) (l r : ℝ) (T : Tree) :=
  T.fold (nodeScore f m a b M X) (fun _ _ => 0) l r

def Tree.loss (T : Tree) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (l r : ℝ) :=
  T.fold (fun _ _ _ => 0) (binLossOf f X) l r

inductive Prunes : Tree → Tree → Prop where
  | stop (T : Tree) : Prunes .leaf T
  | keep {L R L' R' : Tree} (t : ℝ) (hL : Prunes L' L) (hR : Prunes R' R) :
      Prunes (.split t L' R') (.split t L R)

def hit (x l r : ℝ) : ℝ := if l ≤ x ∧ x < r then 1 else 0

variable {f : ℝ → ℝ} {η l r t m a b M : ℝ} {T U : Tree}
    {n : ℕ} {X Y : Fin n → ℝ}

theorem hit_nonneg (x l r : ℝ) : 0 ≤ hit x l r := by unfold hit; split <;> norm_num

theorem hit_add (hl : l < t) (hr : t < r) (x : ℝ) :
    hit x l t + hit x t r = hit x l r := by
  unfold hit
  split_ifs <;> grind

theorem Tree.Valid.lt (hv : T.Valid η l r) : l < r := by
  cases T <;> rw [Tree.Valid] at hv
  · exact hv
  exact hv.1.trans hv.2.1

theorem score_measurable (f : ℝ → ℝ) (m a b M : ℝ) (n : ℕ) (l r : ℝ) (T : Tree) :
    Measurable fun X : Fin n → ℝ => T.score f m a b M X l r := by
  have h (u v : ℝ) : Measurable (fun X : Fin n → ℝ => massErr f X u v) :=
    (measurable_sampleMass n u v).sub_const _
  unfold Tree.score
  induction T generalizing l r with
  | leaf => simp only [Tree.fold]; exact measurable_const
  | split t L R ih jh =>
    simp only [Tree.fold]
    refine Measurable.add (Measurable.add ?_ (ih l t)) (jh t r)
    unfold nodeScore
    by_cases h' : a ≤ m*(r-l) ∧ m*(r-l) ≤ b
    · simp only [ite_eq_left h', noiseEnergy]
      fun_prop
    · simp only [ite_eq_right h']; exact measurable_const

private theorem sq_gain {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    x^2/u + y^2/v - (x+y)^2/(u+v) = (v*x-u*y)^2/(u*v*(u+v)) := by
  field_simp
  ring

theorem trueEnergy_eq (hf : Continuous f) (n : ℕ) (hl : l < t) (hr : t < r) :
    trueEnergy f n l t r =
      n * (((r-t)*(prim f t - prim f l)-(t-l)*(prim f r - prim f t))^2 /
        ((t-l)*(r-t)*(r-l))) := by
  have hb {u v : ℝ} (h : u < v) : bias f u v =
      (∫ x in u..v, (f x - 0)^2) - (prim f v - prim f u)^2/(v-u) := by
    have h1 := loss_centered hf (X := (fun _ : Fin 1 => 0)) h 0
    rw [binLossOf_bias hf _ h, zero_mul, sub_zero] at h1
    linarith
  have hcont : Continuous (fun x => (f x - 0)^2) := by fun_prop
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable l t) (hcont.intervalIntegrable t r)
  rw [trueEnergy, hb hl, hb hr, hb (hl.trans hr), ← hj, show r-l = (t-l)+(r-t) by ring,
    ← sq_gain (sub_pos.mpr hl) (sub_pos.mpr hr),
    show prim f t - prim f l + (prim f r - prim f t) = prim f r - prim f l by ring]
  ring

theorem noiseEnergy_eq (f : ℝ → ℝ) (X : Fin n → ℝ) (hl : l < t) (hr : t < r) :
    noiseEnergy f X l t r =
      n * (((r-t)*massErr f X l t-(t-l)*massErr f X t r)^2 /
        ((t-l)*(r-t)*(r-l))) := by
  have he : massErr f X l r = massErr f X l t + massErr f X t r := by
    unfold massErr; rw [← sampleMass_split X hl.le hr.le]; ring
  rw [noiseEnergy, he, show r-l = (t-l)+(r-t) by ring, sq_gain (sub_pos.mpr hl) (sub_pos.mpr hr)]

theorem trueEnergy_nonneg (hf : Continuous f) (n : ℕ) (hl : l < t) (hr : t < r) :
    0 ≤ trueEnergy f n l t r := by
  rw [trueEnergy_eq hf n hl hr]
  have := sub_pos.mpr hl
  have := sub_pos.mpr hr
  have := sub_pos.mpr (hl.trans hr)
  positivity

theorem noiseEnergy_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (hl : l < t) (hr : t < r) :
    0 ≤ noiseEnergy f X l t r := by
  rw [noiseEnergy_eq f X hl hr]
  have := sub_pos.mpr hl
  have := sub_pos.mpr hr
  have := sub_pos.mpr (hl.trans hr)
  positivity

theorem score_nonneg (hf : Continuous f) (hv : T.Valid η l r) (hM : 0 ≤ M) :
    0 ≤ T.score f m a b M X l r := by
  unfold Tree.score
  induction T generalizing l r with
  | leaf => simp [Tree.fold]
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    rw [Tree.fold]
    refine add_nonneg (add_nonneg ?_ (ih hL)) (jh hR)
    unfold nodeScore
    split
    · exact le_min (trueEnergy_nonneg hf _ hl hr) (le_min (noiseEnergy_nonneg f X hl hr) hM)
    exact le_rfl

/-- Terminal bias plus the selected node scores is at most the total approximation error. -/
theorem fold_le_bias (hf : Continuous f) (hv : T.Valid η l r) :
    T.fold (nodeScore f m a b M X) (fun u v => n * bias f u v) l r ≤ n * bias f l r := by
  induction T generalizing l r with
  | leaf => simp [Tree.fold]
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    have h : nodeScore f m a b M X l t r ≤ trueEnergy f n l t r := by
      unfold nodeScore
      split
      · exact min_le_left _ _
      exact trueEnergy_nonneg hf _ hl hr
    rw [Tree.fold]
    unfold trueEnergy at h
    linarith [ih hL, jh hR]

/-- A pruning must pay at least the terminal bias, all retained band costs
and the unaltered noise of the root. -/
theorem fold_le_loss (hf : Continuous f) (hv : T.Valid η l r) (hp : Prunes U T) :
    T.fold (nodeScore f m a b M X) (fun u v => n * bias f u v) l r +
      n * (massErr f X l r ^ 2 / (r-l)) ≤ n * U.loss f X l r := by
  unfold Tree.loss
  induction hp generalizing l r with
  | stop T =>
    rw [Tree.fold, binLossOf_bias hf X hv.lt, mul_add]
    exact add_le_add_left (fold_le_bias hf hv) _
  | keep t hL hR ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hvL,hvR⟩ := hv
    have h : nodeScore f m a b M X l t r ≤ noiseEnergy f X l t r := by
      unfold nodeScore
      split
      · exact (min_le_right _ _).trans (min_le_left _ _)
      exact noiseEnergy_nonneg _ _ hl hr
    rw [Tree.fold, Tree.fold]
    unfold noiseEnergy at h
    linarith [ih hvL, jh hvR]

theorem score_le_loss (hf : Continuous f) (hv : T.Valid η l r) (hp : Prunes U T) :
    T.score f m a b M X l r ≤ n * U.loss f X l r := by
  refine le_trans ?_ (fold_le_loss (X := X) (a := a) (b := b) (m := m) (M := M) hf hv hp)
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg n) (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.lt.le))))
  clear hp
  unfold Tree.score
  induction T generalizing l r with
  | leaf =>
    rw [Tree.fold, Tree.fold]
    exact mul_nonneg (Nat.cast_nonneg n) (bias_nonneg hv.lt.le)
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨_,_,_,_,hL,hR⟩ := hv
    rw [Tree.fold, Tree.fold]
    exact add_le_add (add_le_add le_rfl (ih hL)) (jh hR)

private theorem score_budget (hv : T.Valid η l r) (hη : 0 < η) (hm : 0 < m)
    (ha : 0 < a) (hM : 0 ≤ M) :
    T.score f m a b M X l r ≤ M * max 0 (m*(r-l)/(η*a) - 1) := by
  let F (u v : ℝ) := m*(v-u)/(η*a)
  change _ ≤ M * max 0 (F l r - 1)
  unfold Tree.score
  induction T generalizing l r with
  | leaf => rw [Tree.fold]; exact mul_nonneg hM (le_max_left _ _)
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,h1,h2,hL,hR⟩ := hv
    have hsum : F l r = F l t + F t r := by unfold F; ring
    have hu : 0 ≤ F l t := by unfold F; have := sub_pos.mpr hl; positivity
    have hv : 0 ≤ F t r := by unfold F; have := sub_pos.mpr hr; positivity
    rw [Tree.fold]
    by_cases h : a ≤ m*(r-l) ∧ m*(r-l) ≤ b
    · have hu' : 1 ≤ F l t := (one_le_div (by positivity : 0 < η*a)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_le_mul_of_nonneg_left h.1 hη.le])
      have hv' : 1 ≤ F t r := (one_le_div (by positivity : 0 < η*a)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left h2 hm.le, mul_le_mul_of_nonneg_left h.1 hη.le])
      have ht : nodeScore f m a b M X l t r ≤ M := by
        rw [nodeScore, ite_eq_left h]
        exact (min_le_right _ _).trans (min_le_right _ _)
      refine (add_le_add (add_le_add ht (ih hL)) (jh hR)).trans ?_
      rw [max_eq_right (sub_nonneg.mpr hu'), max_eq_right (sub_nonneg.mpr hv'), hsum,
        max_eq_right (by linarith : 0 ≤ F l t + F t r - 1)]
      exact le_of_eq (by ring)
    rw [nodeScore, ite_eq_right h, zero_add]
    refine (add_le_add (ih hL) (jh hR)).trans ?_
    rw [← mul_add, hsum]
    apply mul_le_mul_of_nonneg_left _ hM
    grind

theorem score_upper (hv : T.Valid η l r) (hη : 0 < η) (hm : 0 < m)
    (ha : 0 < a) (hM : 0 ≤ M) :
    T.score f m a b M X l r ≤ M * (m*(r-l)/(η*a)) := by
  refine (score_budget hv hη hm ha hM).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hM)
  · have := sub_pos.mpr hv.lt; positivity
  exact sub_le_self _ zero_le_one
private theorem clipped_diff {a x y : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    min (a + x^2) M - min (a + y^2) M ≤ 2 * Real.sqrt M * |x-y| := by
  rcases le_total M (a+y^2) with h | h
  · rw [min_eq_right h]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans (by positivity)
  rw [min_eq_left h]
  have hs := Real.sq_sqrt hM
  by_cases h' : |x| + |y| ≤ 2 * Real.sqrt M
  · have h1 : |x| - |y| ≤ |x-y| := by
      linarith [abs_add_le (x-y) y, show |x-y+y| = |x| by ring_nf]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ |x|+|y| by positivity)
    have h3 := mul_le_mul_of_nonneg_left h' (abs_nonneg (x-y))
    nlinarith [sq_abs x, sq_abs y, min_le_left (a+x^2) M]
  · have h1 : |x| - |y| ≤ |x-y| := by
      linarith [abs_add_le (x-y) y, show |x-y+y| = |x| by ring_nf]
    have h2 : Real.sqrt M - |y| ≤ |x-y| := by linarith [abs_nonneg (x-y)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg M),
      sq_nonneg (Real.sqrt M - |y|), sq_abs y, min_le_right (a+x^2) M]


private def zval (f : ℝ → ℝ) (X : Fin n → ℝ) (l t r : ℝ) :=
  Real.sqrt ((n:ℝ)/((t-l)*(r-t)*(r-l))) *
    ((r-t)*massErr f X l t - (t-l)*massErr f X t r)

private theorem z_sq (f : ℝ → ℝ) (X : Fin n → ℝ) (hl : l < t) (hr : t < r) :
    noiseEnergy f X l t r = zval f X l t r ^2 := by
  have := sub_pos.mpr hl
  have := sub_pos.mpr hr
  have := sub_pos.mpr (hl.trans hr)
  rw [noiseEnergy_eq f X hl hr, zval, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem mass_change (f : ℝ → ℝ) (l r : ℝ) (i : Fin n)
    (hXY : ∀ j, j ≠ i → X j = Y j) :
    |massErr f X l r - massErr f Y l r| ≤ (hit (X i) l r + hit (Y i) l r)/n := by
  unfold massErr sampleMass
  rw [sub_sub_sub_cancel_right, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    change |hit (X i) l r - hit (Y i) l r| ≤ _
    unfold hit
    split <;> split <;> norm_num
  · intro j _ hji
    rw [hXY j hji, sub_self]

private theorem z_change (hl : l < t) (hr : t < r) (h1 : η*(r-l) ≤ t-l) (h2 : η*(r-l) ≤ r-t)
    (hw : a ≤ m*(r-l)) (hη : 0 < η) (hm : 0 < m) (ha : 0 < a) (hscale : m^3 = n)
    (i : Fin n) (hXY : ∀ j, j ≠ i → X j = Y j) :
    |zval f X l t r - zval f Y l t r| ≤
      Real.sqrt (2/(η*a))/m * (hit (X i) l r + hit (Y i) l r) := by
  have hu := sub_pos.mpr hl
  have hv := sub_pos.mpr hr
  have hd := sub_pos.mpr (hl.trans hr)
  have hn : (0:ℝ) < n := hscale ▸ pow_pos hm _
  have hu' : 1/(t-l) ≤ m/(η*a) := by
    rw [div_le_div_iff₀ hu (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_le_mul_of_nonneg_left hw hη.le]
  have hv' : 1/(r-t) ≤ m/(η*a) := by
    rw [div_le_div_iff₀ hv (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 hm.le, mul_le_mul_of_nonneg_left hw hη.le]
  let c := Real.sqrt ((n:ℝ)/((t-l)*(r-t)*(r-l)))
  have hc : c * (r-l) / n ≤ Real.sqrt (2/(η*a))/m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, mul_pow, div_pow, show c^2 = (n:ℝ)/((t-l)*(r-t)*(r-l)) from
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc
      _ = (1/(t-l) + 1/(r-t))/n := by field_simp; ring
      _ ≤ (m/(η*a) + m/(η*a))/n := by gcongr
      _ = _ := by rw [← hscale]; field_simp; ring
  have hcx := hit_nonneg (X i) l r
  have hcy := hit_nonneg (Y i) l r
  unfold zval
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    show ((r-t)*massErr f X l t - (t-l)*massErr f X t r) -
      ((r-t)*massErr f Y l t - (t-l)*massErr f Y t r) =
      (r-t)*(massErr f X l t-massErr f Y l t) -
      (t-l)*(massErr f X t r-massErr f Y t r) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (add_nonneg hcx hcy))
  rw [show c * (r-l) / n * (hit (X i) l r + hit (Y i) l r) =
    c * ((r-l) * ((hit (X i) l t + hit (Y i) l t)/n) +
        (r-l) * ((hit (X i) t r + hit (Y i) t r)/n)) by
          rw [← hit_add hl hr (X i), ← hit_add hl hr (Y i)]; ring]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hu]
  exact add_le_add
    (mul_le_mul (by linarith) (mass_change f l t i hXY) (abs_nonneg _) hd.le)
    (mul_le_mul (by linarith) (mass_change f t r i hXY) (abs_nonneg _) hd.le)

theorem score_change (hv : T.Valid η l r) (hη : 0 < η) (hm : 0 < m) (ha : 0 < a)
    (hb : 0 < b) (hM : 0 ≤ M) (hscale : m^3 = n)
    (i : Fin n) (hXY : ∀ j, j ≠ i → X j = Y j) :
    |T.score f m a b M X l r - T.score f m a b M Y l r| ≤
      (2 * Real.sqrt M * Real.sqrt (2/(η*a)) / m) * (b / (η*a)) *
        (hit (X i) l r + hit (Y i) l r) := by
  let c := 2 * Real.sqrt M * Real.sqrt (2/(η*a)) / m
  let w (l r : ℝ) := min b (m*(r-l)) / (η*a)
  let p (l r : ℝ) := hit (X i) l r + hit (Y i) l r
  have hc : 0 ≤ c := by unfold c; positivity
  have hp (l r : ℝ) : 0 ≤ p l r := add_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _)
  refine le_trans (b := c * w l r * p l r) ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left _ _)
      (by positivity)) hc) (hp l r))
  unfold Tree.score
  induction T generalizing l r with
  | leaf =>
    have h := sub_pos.mpr hv.lt
    have hw : 0 ≤ w l r := by unfold w; positivity
    rw [Tree.fold, Tree.fold, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hc hw) (hp l r)
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,h1,h2,hL,hR⟩ := hv
    have hsum : p l t + p t r = p l r := by
      unfold p; rw [← hit_add hl hr (X i), ← hit_add hl hr (Y i)]; ring
    let d : ℝ := if a ≤ m*(r-l) ∧ m*(r-l) ≤ b then 1 else 0
    have hnode : |nodeScore f m a b M X l t r - nodeScore f m a b M Y l t r| ≤
        c * d * p l r := by
      unfold nodeScore d
      split
      next h =>
        rw [mul_one]
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
        · rw [sub_self, abs_zero]; exact mul_nonneg hc (hp l r)
        rw [z_sq f X hl hr, z_sq f Y hl hr]
        have hclip (x y : ℝ) : min (x^2) M - min (y^2) M ≤ 2 * Real.sqrt M * |x-y| := by
          simpa only [zero_add] using clipped_diff (x := x) (y := y) le_rfl hM
        have he (x y : ℝ) : |min (x^2) M - min (y^2) M| ≤ 2 * Real.sqrt M * |x-y| := by
          exact abs_sub_le_iff.mpr ⟨hclip _ _, by rw [abs_sub_comm x]; exact hclip _ _⟩
        refine (he _ _).trans ((mul_le_mul_of_nonneg_left
          (z_change hl hr h1 h2 h.1 hη hm ha hscale i hXY) (by positivity)).trans_eq ?_)
        unfold c p; ring
      · simp
    have hchild (u v : ℝ) (hshort : η*(r-l) ≤ (r-l)-(v-u)) :
        w u v ≤ w l r - d := by
      unfold w d
      split
      next h =>
        rw [min_eq_right h.2, le_sub_iff_add_le]
        have hsub : m*(v-u) + η*a ≤ m*(r-l) := by
          nlinarith [mul_le_mul_of_nonneg_left hshort hm.le, mul_le_mul_of_nonneg_left h.1 hη.le]
        have he : 0 < η*a := by positivity
        rw [← div_self he.ne', ← add_div]
        exact div_le_div_of_nonneg_right ((add_le_add_left (min_le_right _ _) _).trans hsub) he.le
      · rw [sub_zero]
        exact div_le_div_of_nonneg_right (min_le_min le_rfl (mul_le_mul_of_nonneg_left
          (by linarith [mul_pos hη (sub_pos.mpr (hl.trans hr))]) hm.le)) (by positivity)
    have hleft := (ih hL).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hchild l t (by linarith)) hc) (hp l t))
    have hright := (jh hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hchild t r (by linarith)) hc) (hp t r))
    rw [Tree.fold, Tree.fold, add_sub_add_comm, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hnode hleft)) hright).trans_eq ?_)
    rw [← hsum]
    ring

end OracleCount.HaarRisk
