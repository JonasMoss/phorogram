module

public import GridH1.VisitCoarse
public import SharpRisk.Squares
import Mathlib.Tactic

/-! # Calm cells

A dyadic cell of length w is calm for h if w ≤ h and w^2 ∫ f'^2 ≤ h^3 over the cell. One bin in a
calm cell costs at most h^3. The share of the other cells falls like 8^-N with the depth N. A set of
knots with at most two points in each calm cell is counted by the visited cells that are not calm
(`rough_knots`). -/

open MeasureTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
variable {f g : ℝ → ℝ} {w : ℝ} {N : ℕ}

def Calm (g : ℝ → ℝ) (w : ℝ) (N j : ℕ) : Prop :=
  width N ≤ w ∧ width N^2 * ∫ x in left N j..left N (j+1), g x ^ 2 ≤ w^3

def roughCells (g : ℝ → ℝ) (w : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (2^N)).filter fun j => ¬ Calm g w N j

/-- An interval inside a calm cell. -/
def InCalm (g : ℝ → ℝ) (w l r : ℝ) : Prop := ∃ N j, Calm g w N j ∧ left N j ≤ l ∧ r ≤ right N j

theorem InCalm.mono {l r l' r' : ℝ} (h : InCalm g w l r) (h1 : l ≤ l') (h2 : r' ≤ r) :
    InCalm g w l' r' := by
  obtain ⟨N, j, h3, h4, h5⟩ := h
  exact ⟨N, j, h3, h4.trans h1, h2.trans h5⟩

theorem InCalm.bias_le (hD : Dens f g) {l r : ℝ} (h : InCalm g w l r) (hlr : l < r) :
    SharpRisk.bias f l r ≤ w^3 := by
  obtain ⟨N, j, ⟨-, h3⟩, h4, h5⟩ := h
  refine (SharpRisk.bias_le_energy hD hlr.le).trans (le_trans ?_ h3)
  have h6 := right_sub_left N j
  refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    (intervalIntegral.integral_mono_interval h4 hlr.le h5
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _))
    (intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _) (by positivity)

/-- The cells of depth N that are not calm have share at most C h^-3 8^-N. -/
theorem rough_card (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    (N : ℕ) : ((roughCells g w N).card:ℝ) ≤
      min 1 (((∫ x in (0:ℝ)..1, g x ^ 2) + 1)/w^3/8^N)*2^N := by
  set Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hW := width_pos N
  have h1 : ((roughCells g w N).card:ℝ) ≤ 2^N := by
    have := Finset.card_le_card (Finset.filter_subset (fun j => ¬ Calm g w N j)
      (Finset.range (2^N)))
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hw8 : width N^3*8^N = 1 := by
    unfold width; rw [← pow_mul, mul_comm N 3, pow_mul, ← mul_pow]; norm_num
  rw [min_mul_of_nonneg _ _ (by positivity), one_mul]
  refine le_min h1 ?_
  rcases lt_or_ge w (width N) with h | h
  · refine h1.trans (le_mul_of_one_le_left (by positivity) ?_)
    rw [div_div, le_div_iff₀ (by positivity), one_mul]
    calc w^3*8^N ≤ width N^3*8^N := by gcongr
      _ = 1 := hw8
      _ ≤ _ := by linarith
  · let I (j : ℕ) : ℝ := ∫ x in left N j..left N (j+1), g x ^ 2
    have h2 : ((roughCells g w N).card:ℝ)*w^3 ≤ ∑ j ∈ roughCells g w N, width N^2*I j := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
      have h3 := (Finset.mem_filter.mp hj).2
      exact (not_le.mp fun h4 => h3 ⟨h, h4⟩).le
    have h3 : ∑ j ∈ roughCells g w N, width N^2*I j ≤ width N^2*Γ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
        intervalIntegral.integral_nonneg_of_forall (left_lt_right N j).le
          fun _ => sq_nonneg _).trans (le_of_eq ?_)
      have e := intervalIntegral.sum_integral_adjacent_intervals (n := 2^N) (a := left N)
        (f := fun x => g x ^ 2) (μ := volume) fun i _ => hg _ _
      refine e.trans ?_
      have e0 : left N 0 = 0 := by simp [left]
      have e1 : left N (2^N) = 1 := width_mul N
      rw [e0, e1]
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h4 : (width N^2*Γ)*8^N = Γ*2^N := by
      have : width N^2*8^N = 2^N := by
        unfold width; rw [← pow_mul, mul_comm N 2, pow_mul, ← mul_pow]; norm_num
      rw [mul_right_comm, this, mul_comm]
    calc _ = (roughCells g w N).card*w^3*8^N := by ring
      _ ≤ width N^2*Γ*8^N := mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      _ = Γ*2^N := h4
      _ ≤ _ := by gcongr; linarith

/-- **Knots counted by visited cells that are not calm.** -/
theorem rough_knots {P : Finset ℝ} (hP : ∀ x ∈ P, 0 < x ∧ x ≤ 1)
    (hC : ∀ N j, Calm g w N j → ∀ S ⊆ P, (∀ x ∈ S, cellOf N x = j) → S.card ≤ 2) (Q : ℕ) :
    P.card ≤ 2 + 4*∑ N ∈ Finset.range Q, (P.image (cellOf N) ∩ roughCells g w N).card +
      (P.filter fun x => cellOf Q x ∈ roughCells g w Q).card := by
  have hr (N) (x) (hx : x ∈ P) (h : cellOf N x ∉ roughCells g w N) : Calm g w N (cellOf N x) := by
    by_contra h1
    exact h (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (cellOf_lt (hP x hx).1 (hP x hx).2), h1⟩)
  induction Q with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      ← Finset.card_filter_add_card_filter_not (s := P) (fun x => cellOf 0 x ∈ roughCells g w 0),
      add_comm]
    refine Nat.add_le_add_right ?_ _
    rcases (P.filter fun x => cellOf 0 x ∉ roughCells g w 0).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · rw [h0]; simp
    · obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have h0 (x) (hx : x ∈ P) : cellOf 0 x = 0 := by
        have := cellOf_lt (N := 0) (hP x hx).1 (hP x hx).2
        simpa using this
      refine hC 0 _ (hr 0 y hy hy') _ (Finset.filter_subset _ _) fun x hx => ?_
      rw [h0 x (Finset.mem_filter.mp hx).1, h0 y hy]
  | succ Q ih =>
    refine ih.trans ?_
    rw [Finset.sum_range_succ, mul_add]
    set A := P.filter fun x => cellOf Q x ∈ roughCells g w Q
    have h1 : A.card ≤ 4*(P.image (cellOf Q) ∩ roughCells g w Q).card +
        (P.filter fun x => cellOf (Q+1) x ∈ roughCells g w (Q+1)).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := A)
        (fun x => cellOf (Q+1) x ∈ roughCells g w (Q+1)), add_comm]
      refine Nat.add_le_add ?_ (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      set E := A.filter fun x => cellOf (Q+1) x ∉ roughCells g w (Q+1)
      have hE (x) (hx : x ∈ E) : x ∈ P ∧ cellOf Q x ∈ roughCells g w Q ∧
          cellOf (Q+1) x ∉ roughCells g w (Q+1) := by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨h4, h5⟩ := Finset.mem_filter.mp h2
        exact ⟨h4, h5, h3⟩
      have h2 : E.card ≤ 2*(E.image (cellOf (Q+1))).card := by
        refine Finset.card_le_mul_card_image _ 2 fun k hk => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        exact hC (Q+1) _ (hr (Q+1) y (hE y hy).1 (hE y hy).2.2) _
          (fun x hx => (hE x (Finset.mem_filter.mp hx).1).1) fun x hx => (Finset.mem_filter.mp hx).2
      have h3 : (E.image (cellOf (Q+1))).card ≤
          2*((E.image (cellOf (Q+1))).image fun i => i/2).card := by
        refine Finset.card_le_mul_card_image _ 2 fun k _ => ?_
        refine (Finset.card_le_card (t := {2*k, 2*k+1}) fun i hi => ?_).trans Finset.card_le_two
        have := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h4 : (E.image (cellOf (Q+1))).image (fun i => i/2) ⊆
          P.image (cellOf Q) ∩ roughCells g w Q := by
        intro i hi
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        have h5 := cellOf_div (N := Q+1) (j := 1) (by omega) (hP x (hE x hx).1).1
        rw [Nat.add_sub_cancel, pow_one] at h5
        rw [h5]
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (hE x hx).1, (hE x hx).2.1⟩
      have h5 := Finset.card_le_card h4
      omega
    omega

/-! ### The sum of the shares -/

def tailSum : ℝ := ∑' i : ℕ, ((1/2:ℝ)^(1/100:ℝ))^i

theorem tail_summable : Summable fun i : ℕ => ((1/2:ℝ)^(1/100:ℝ))^i :=
  summable_geometric_of_lt_one (by positivity)
    (rpow_lt_one (by norm_num) (by norm_num) (by norm_num))

theorem tailSum_nonneg : 0 ≤ tailSum := tsum_nonneg fun _ => by positivity

theorem sum_tail (k : ℕ) : ∑ i ∈ Finset.range k, (1/2:ℝ)^((i:ℝ)/100) ≤ tailSum := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (tail_summable.sum_le_tsum (Finset.range k) fun _ _ => by positivity)
  rw [show (i:ℝ)/100 = (1/100)*i by ring, rpow_mul (by norm_num), rpow_natCast]

/-- The sum over the cell sizes. -/
theorem rough_sum {M : ℝ} (hM : 0 < M) (Q : ℕ) :
    ∑ N ∈ Finset.range Q, √((2:ℝ)^N)*(min 1 (M/8^N))^(17/100:ℝ) ≤ (6+tailSum)*M^(1/6:ℝ) := by
  let a := M^(1/3:ℝ)
  have ha : 0 < a := by positivity
  have ha3 : a^3 = M := by
    simp only [a]; rw [← rpow_natCast, ← rpow_mul hM.le]; norm_num
  have hsa : √a = M^(1/6:ℝ) := by
    simp only [a]; rw [sqrt_eq_rpow, ← rpow_mul hM.le]; norm_num
  rw [← hsa]
  have hex : ∃ N : ℕ, a ≤ 2^N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt a (show (1:ℝ) < 2 by norm_num)
    exact ⟨N, hN.le⟩
  classical
  let R := Nat.find hex
  have hR : a ≤ 2^R := Nat.find_spec hex
  have hle : ∑ N ∈ Finset.range Q, √((2:ℝ)^N)*(min 1 (M/8^N))^(17/100:ℝ) ≤
      ∑ N ∈ Finset.range (R+Q), √((2:ℝ)^N)*(min 1 (M/8^N))^(17/100:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun N _ _ => by positivity
  refine hle.trans ?_
  rw [Finset.sum_range_add]
  have h1 : ∑ N ∈ Finset.range R, √((2:ℝ)^N)*(min 1 (M/8^N))^(17/100:ℝ) ≤ 6*√a := by
    refine (Finset.sum_le_sum (g := fun N => √((2:ℝ)^N)) fun N _ =>
      mul_le_of_le_one_right (sqrt_nonneg _)
        (rpow_le_one (by positivity) (min_le_left _ _) (by norm_num))).trans ?_
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0]; simp
    · have h2 : (2:ℝ)^(R-1) < a := not_le.mp (Nat.find_min hex (by omega : R-1 < R))
      have h3 : (2:ℝ)^R = 2*2^(R-1) := by
        rw [← pow_succ']; congr 1; omega
      have h4 : √((2:ℝ)^R) ≤ 2*√a := by
        rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt ha.le, h3]; linarith
      linarith [geometric_sqrt R]
  have h2 : ∑ i ∈ Finset.range Q, √((2:ℝ)^(R+i))*(min 1 (M/8^(R+i)))^(17/100:ℝ) ≤ tailSum*√a := by
    have key (i : ℕ) : √((2:ℝ)^(R+i))*(min 1 (M/8^(R+i)))^(17/100:ℝ) ≤
        √a*(1/2:ℝ)^((i:ℝ)/100) := by
      set x : ℝ := 2^(R+i) with hx
      have hx0 : 0 < x := by positivity
      have hax : a*2^i ≤ x := by rw [hx, pow_add]; gcongr
      have e1 : M/8^(R+i) = (a/x)^3 := by
        rw [div_pow, ha3, hx, ← pow_mul, mul_comm (R+i) 3, pow_mul]; norm_num
      have h3 : (min 1 (M/8^(R+i)))^(17/100:ℝ) ≤ (a/x)^(51/100:ℝ) := by
        refine (rpow_le_rpow (by positivity) (min_le_right _ _) (by norm_num)).trans
          (le_of_eq ?_)
        rw [e1, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
      have h4 : √x*(a/x)^(51/100:ℝ) = √a*(a/x)^(1/100:ℝ) := by
        have h5 : (a/x)^(51/100:ℝ) = √(a/x)*(a/x)^(1/100:ℝ) := by
          rw [sqrt_eq_rpow, ← rpow_add (by positivity)]; norm_num
        rw [h5, ← mul_assoc, ← sqrt_mul hx0.le, mul_div_cancel₀ _ hx0.ne']
      have h6 : a/x ≤ (1/2)^i := by
        rw [div_le_iff₀ hx0]
        calc a = (1/2)^i*(a*2^i) := by rw [mul_left_comm, ← mul_pow]; norm_num
          _ ≤ _ := by gcongr
      calc _ ≤ √x*(a/x)^(51/100:ℝ) := by gcongr
        _ = √a*(a/x)^(1/100:ℝ) := h4
        _ ≤ √a*((1/2:ℝ)^i)^(1/100:ℝ) := by gcongr
        _ = _ := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
    refine (Finset.sum_le_sum fun i _ => key i).trans ?_
    rw [← Finset.mul_sum, mul_comm tailSum]
    exact mul_le_mul_of_nonneg_left (sum_tail Q) (sqrt_nonneg _)
  linarith

end OracleCount.Tolerance
