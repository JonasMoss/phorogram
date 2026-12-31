import OneFraction.Few
import NoFloor.Law
import Mathlib.Tactic

/-! # Sums over all cells down to a depth

`whole F j l r` is the tree with every prescribed cut in j generations. A sum of nonnegative terms over the
narrow cuts of any tree is at most the sum over the narrow cuts of the whole tree. -/
open Real MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised

variable {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {η l r τ : ℝ} {t : CutTree} {φ : ℝ → ℝ → ℝ → ℝ} {j : ℕ}

def whole (F : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → CutTree
  | 0, _, _ => leaf
  | j+1, l, r => node (F l r) (whole F j l (cut F l r)) (whole F j (cut F l r) r)

theorem whole_uses (F : ℝ → ℝ → ℝ) (j : ℕ) (l r : ℝ) : (whole F j l r).Uses (one F) l r := by
  induction j generalizing l r with
  | zero => trivial
  | succ j ih => exact ⟨rfl, ih _ _, ih _ _⟩

theorem nodeSum_nonneg (h : ∀ x c y, 0 ≤ φ x c y) (t : CutTree) (l r : ℝ) : 0 ≤ nodeSum φ t l r := by
  induction t generalizing l r with
  | leaf => exact le_rfl
  | node p t u iht ihu => exact add_nonneg (h _ _ _) (add_nonneg (iht _ _) (ihu _ _))

theorem lowSum_nonneg (h : ∀ x c y, 0 ≤ φ x c y) (τ : ℝ) (t : CutTree) (l r : ℝ) : 0 ≤ lowSum τ φ t l r := by
  induction t generalizing l r with
  | leaf => exact le_rfl
  | node p t u iht ihu =>
    unfold lowSum; split_ifs
    · exact nodeSum_nonneg h _ _ _
    · exact add_nonneg (iht _ _) (ihu _ _)

theorem nodeSum_whole (h : ∀ x c y, 0 ≤ φ x c y) (ht : t.Uses (one F) l r) (hj : depth t ≤ j) :
    nodeSum φ t l r ≤ nodeSum φ (whole F j l r) l r := by
  induction j generalizing t l r with
  | zero =>
    cases t with
    | leaf => exact le_rfl
    | node p t u => simp [depth] at hj
  | succ j ih =>
    cases t with
    | leaf => exact nodeSum_nonneg h _ _ _
    | node p t u =>
      have hp : p = F l r := ht.1
      subst hp
      simp only [depth, Nat.add_le_add_iff_right, max_le_iff] at hj
      exact add_le_add le_rfl (add_le_add (ih ht.2.1 hj.1) (ih ht.2.2 hj.2))

theorem lowSum_whole (h : ∀ x c y, 0 ≤ φ x c y) (ht : t.Uses (one F) l r) (hj : depth t ≤ j) :
    lowSum τ φ t l r ≤ lowSum τ φ (whole F j l r) l r := by
  induction j generalizing t l r with
  | zero =>
    cases t with
    | leaf => exact le_rfl
    | node p t u => simp [depth] at hj
  | succ j ih =>
    cases t with
    | leaf => exact lowSum_nonneg h _ _ _ _
    | node p t u =>
      have hn := nodeSum_whole (j := j+1) h ht hj
      have hp : p = F l r := ht.1
      subst hp
      simp only [depth, Nat.add_le_add_iff_right, max_le_iff] at hj
      change lowSum τ φ _ l r ≤ lowSum τ φ (node (F l r) (whole F j l (cut F l r)) (whole F j (cut F l r) r)) l r
      unfold lowSum
      split_ifs
      · exact hn
      · exact add_le_add (ih ht.2.1 hj.1) (ih ht.2.2 hj.2)

/-- The mean of a sum over cuts. -/
theorem nodeSum_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ℝ → ℝ → ℝ → ℝ}
    (hG : ∀ x c y, Integrable (fun X => G X x c y) P) (t : CutTree) (l r : ℝ) :
    Integrable (fun X => nodeSum (G X) t l r) P ∧
      ∫ X, nodeSum (G X) t l r ∂P = nodeSum (fun x c y => ∫ X, G X x c y ∂P) t l r := by
  induction t generalizing l r with
  | leaf => simp [nodeSum]
  | node p t u iht ihu =>
    have a := (iht l (l+p*(r-l))).1.add (ihu (l+p*(r-l)) r).1
    refine ⟨(hG _ _ _).add a, ?_⟩
    simp only [nodeSum]
    refine (integral_add (hG _ _ _) a).trans ?_
    congr 1
    exact (integral_add (iht _ _).1 (ihu _ _).1).trans (by rw [(iht _ _).2, (ihu _ _).2])

theorem lowSum_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ℝ → ℝ → ℝ → ℝ}
    (hG : ∀ x c y, Integrable (fun X => G X x c y) P) (τ : ℝ) (t : CutTree) (l r : ℝ) :
    Integrable (fun X => lowSum τ (G X) t l r) P ∧
      ∫ X, lowSum τ (G X) t l r ∂P = lowSum τ (fun x c y => ∫ X, G X x c y ∂P) t l r := by
  induction t generalizing l r with
  | leaf => simp [lowSum]
  | node p t u iht ihu =>
    unfold lowSum; split_ifs
    · exact nodeSum_int hG _ _ _
    · exact ⟨(iht _ _).1.add (ihu _ _).1, by rw [integral_add (iht _ _).1 (ihu _ _).1, (iht _ _).2, (ihu _ _).2]⟩

/-- The largest change of the density in a bin, bounded by its slope. -/
def swing (g : ℝ → ℝ) (x y : ℝ) : ℝ := √((y-x)*∫ s in x..y, g s^2)

theorem swing_nonneg (g : ℝ → ℝ) (x y : ℝ) : 0 ≤ swing g x y := sqrt_nonneg _

/-- In one generation the swings add up to at most the swing of the root. -/
theorem swing_add (hf : Dens f g) {c : ℝ} (h1 : l < c) (h2 : c < r) : swing g l c + swing g c r ≤ swing g l r := by
  have nn (l r : ℝ) (h : l < r) : 0 ≤ ∫ x in l..r, g x^2 :=
    intervalIntegral.integral_nonneg_of_forall h.le fun _ => sq_nonneg _
  have e := intervalIntegral.integral_add_adjacent_intervals (hf.sq l c) (hf.sq c r)
  unfold swing
  rw [← e]
  set A := ∫ x in l..c, g x^2
  set B := ∫ x in c..r, g x^2
  have A0 : 0 ≤ A := nn _ _ h1
  have B0 : 0 ≤ B := nn _ _ h2
  have a0 := sub_pos.2 h1
  have b0 := sub_pos.2 h2
  refine le_sqrt_of_sq_le ?_
  have s1 := sq_sqrt (mul_nonneg a0.le A0)
  have s2 := sq_sqrt (mul_nonneg b0.le B0)
  have s3 : 2*(√((c-l)*A)*√((r-c)*B)) ≤ (c-l)*B + (r-c)*A := by
    rw [← sqrt_mul (mul_nonneg a0.le A0)]
    have : √((c-l)*A*((r-c)*B)) ≤ ((c-l)*B + (r-c)*A)/2 := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg ((c-l)*B - (r-c)*A)]
    linarith
  rw [add_sq, s1, s2]
  nlinarith

theorem swing_whole (hf : Dens f g) (hF : Away F η) (hlr : l < r) :
    lowSum τ (fun x _ y => swing g x y) (whole F j l r) l r ≤ j*swing g l r := by
  have key (j : ℕ) {l r : ℝ} (hlr : l < r) :
      nodeSum (fun x _ y => swing g x y) (whole F j l r) l r ≤ j*swing g l r := by
    induction j generalizing l r with
    | zero => simp [whole, nodeSum]
    | succ j ih =>
      obtain ⟨h1, h2, -⟩ := hF.halves hlr
      have := mul_le_mul_of_nonneg_left (swing_add hf h1 h2) (Nat.cast_nonneg (α := ℝ) j)
      have a := ih h1
      have b := ih h2
      change swing g l r + (nodeSum _ (whole F j l (cut F l r)) l (cut F l r) +
        nodeSum _ (whole F j (cut F l r) r) (cut F l r) r) ≤ _
      push_cast; linarith
  induction j generalizing l r with
  | zero => simp [whole, lowSum]
  | succ j ih =>
    by_cases hc : r-l ≤ τ
    · have := key (j+1) hlr
      simpa only [whole, lowSum, hc, ite_true] using this
    · obtain ⟨h1, h2, -⟩ := hF.halves hlr
      have := mul_le_mul_of_nonneg_left (swing_add hf h1 h2) (Nat.cast_nonneg (α := ℝ) j)
      have a := ih h1
      have b := ih h2
      have e : lowSum τ (fun x _ y => swing g x y) (whole F (j+1) l r) l r =
          lowSum τ (fun x _ y => swing g x y) (whole F j l (cut F l r)) l (cut F l r) +
          lowSum τ (fun x _ y => swing g x y) (whole F j (cut F l r) r) (cut F l r) r := by
        simp only [whole, lowSum, hc, ite_false]; rfl
      rw [e]
      have := swing_nonneg g l r
      push_cast; linarith

/-- The mean densities of the two parts of a bin differ by at most twice the swing. -/
theorem swing_avg (hf : Dens f g) (h0 : 0 ≤ l) {c : ℝ} (h1 : l < c) (h2 : c < r) (hr : r ≤ 1) :
    |Penalised.Extreme.Fast.Bias.avg f (l,c) - Penalised.Extreme.Fast.Bias.avg f (c,r)| ≤ 2*swing g l r := by
  obtain ⟨x, hx, ex⟩ := Penalised.Extreme.Fast.Bias.avg_attained hf.cont (e := (l,c)) ⟨h0, h1, h2.le.trans hr⟩
  obtain ⟨y, hy, ey⟩ := Penalised.Extreme.Fast.Bias.avg_attained hf.cont (e := (c,r)) ⟨h0.trans h1.le, h2, hr⟩
  have o (x : ℝ) (a : l ≤ x) (b : x ≤ r) : |f x - f l| ≤ swing g l r := by
    refine abs_le_sqrt ?_
    rw [hf.ftc l x]
    rcases a.eq_or_lt with rfl | a
    · simp only [intervalIntegral.integral_same]
      have : 0 ≤ ∫ s in l..r, g s^2 := intervalIntegral.integral_nonneg_of_forall (h1.trans h2).le fun _ => sq_nonneg _
      have := mul_nonneg (sub_pos.2 (h1.trans h2)).le this
      simpa using this
    refine (integral_cauchy a (hf.int l x) (hf.sq l x)).trans ?_
    have e := intervalIntegral.integral_add_adjacent_intervals (hf.sq l x) (hf.sq x r)
    have p : 0 ≤ ∫ s in x..r, g s^2 := intervalIntegral.integral_nonneg_of_forall b fun _ => sq_nonneg _
    have p' : 0 ≤ ∫ s in l..x, g s^2 := intervalIntegral.integral_nonneg_of_forall a.le fun _ => sq_nonneg _
    rw [← e]
    exact mul_le_mul (by linarith) (by linarith) p' (by linarith)
  have a := abs_le.1 (o x hx.1.le (hx.2.le.trans h2.le))
  have b := abs_le.1 (o y (h1.le.trans hy.1.le) hy.2.le)
  rw [← ex, ← ey, abs_le]
  constructor <;> linarith

/-- A tree with wide bins is not deep. -/
theorem depth_wide {w : ℝ} (hF : Away F η) (ht : t.Uses (one F) l r) (hlr : l < r) (hw : ∀ e ∈ t.bins l r, w ≤ e.2-e.1) :
    w ≤ (1-η)^depth t*(r-l) := by
  have q : 0 ≤ 1-η := by linarith [hF.lt_one]
  have q1 : 1-η ≤ 1 := by linarith [hF.pos]
  induction t generalizing l r with
  | leaf => simpa [depth] using hw (l,r) (Finset.mem_singleton_self _)
  | node p t u iht ihu =>
    have hp : p = F l r := ht.1
    subst hp
    obtain ⟨h1, h2, -, -, h5, h6⟩ := hF.halves hlr
    have a := iht ht.2.1 h1 fun e he => hw e (Finset.mem_union_left _ he)
    have b := ihu ht.2.2 h2 fun e he => hw e (Finset.mem_union_right _ he)
    rw [depth, pow_succ, mul_assoc]
    rcases le_total (depth t) (depth u) with h | h
    · rw [max_eq_right h]; exact b.trans (mul_le_mul_of_nonneg_left h6 (pow_nonneg q _))
    · rw [max_eq_left h]; exact a.trans (mul_le_mul_of_nonneg_left h5 (pow_nonneg q _))
end OracleCount.OneFraction
