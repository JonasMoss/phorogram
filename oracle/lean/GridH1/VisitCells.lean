module

public import GridH1.CurveCells
public import GridH1.VisitGood
public import GridH1.VisitRare

/-! # Visited cells of a small fixed set

Let S₀ be a set of dyadic cells of depth N with share at most μ. For all curves of bounded energy at
once, the number of cells of S₀ that contain a knot is at most A √(T 2^N) μ^(1/8) in mean, up to a
logarithm. Quiet cells are counted by the time in the tube. The number of the other cells is at most
a small multiple of the number of ancestors. The r levels next to the leaves have at most r times
the number of leaves as ancestors, and the levels above them are small because r is about
log(1/μ). -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lam : ℝ}

/-- The curve v agrees with the centered count at the points of P. -/
def Knots (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (v : ℝ → ℝ) (P : Finset ℝ) : Prop :=
  ∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧ √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y

theorem image_cell_lt {P : Finset ℝ} (hP : ∀ y ∈ P, 0 < y ∧ y ≤ 1) (N : ℕ) :
    P.image (cellOf N) ⊆ Finset.range (2^N) := fun k hk => by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr (cellOf_lt (hP y hy).1 (hP y hy).2)

theorem geometric_sqrt (k : ℕ) : ∑ i ∈ Finset.range k, √((2:ℝ)^i) ≤ 3*√((2:ℝ)^k) := by
  have hs : (4/3:ℝ) ≤ √2 := by apply le_sqrt_of_sq_le; norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ, sqrt_mul (by positivity)]
    nlinarith [sqrt_nonneg ((2:ℝ)^k)]

/-- Agreement up to the noise scale at depth i in probability time. -/
def NearHits (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (v : ℝ → ℝ) (P : Finset ℝ) (i : ℕ) : Prop :=
  ∀ y ∈ P, (0 < y ∧ y ≤ 1) ∧
    |before (times f X) y - n*y - √(n:ℝ)*v y| ≤ √(n*width i)

/-- Visited cells of every depth up to d+J, with one bound for all depths. -/
theorem curve_cells_all_near {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∃ H : ℕ → (Fin n → ℝ) → ℝ, (∀ i ≤ d+J, Integrable (H i) (iidLaw (densLaw f) n) ∧
      (∀ X, 0 ≤ H i X) ∧ ∫ X, H i X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^i))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        ∀ i ≤ d+J, NearHits f X v P i → ((P.image (cellOf i)).card:ℝ) ≤ H i X := by
  obtain ⟨A, hA, h⟩ := curve_cells_near A₀ hA₀
  refine ⟨A+2, by positivity, fun n T d J hT hTd hs {f g lam} hf D hD hD0 hDi hDm => ?_⟩
  have := hf.prob
  have hT' : 0 < T := by linarith
  have key (i : ℕ) (hi : i ≤ d+J) : ∃ V : (Fin n → ℝ) → ℝ,
      Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ (A+2)*(√T*√((2:ℝ)^i)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        NearHits f X v P i → ((P.image (cellOf i)).card:ℝ) ≤ V X := by
    have hp : 0 ≤ √T*√((2:ℝ)^i) := by positivity
    rcases lt_or_ge i d with hid | hid
    · refine ⟨fun _ => 2^i, integrable_const _, fun _ => by positivity, ?_, ?_⟩
      · rw [integral_const, probReal_univ, one_smul]
        have h1 : (2:ℝ)^i ≤ 2*(√T*√((2:ℝ)^i)) := by
          have h2 : √((2:ℝ)^i) ≤ 2*√T := by
            rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hT'.le]
            have : (2:ℝ)^i ≤ 2^d := pow_le_pow_right₀ (by norm_num) hid.le
            linarith [hs.root]
          calc (2:ℝ)^i = √((2:ℝ)^i)*√((2:ℝ)^i) := (mul_self_sqrt (by positivity)).symm
            _ ≤ 2*√T*√((2:ℝ)^i) := by gcongr
            _ = _ := by ring
        nlinarith
      · refine ae_of_all _ fun X v _ P hP => ?_
        have := Finset.card_le_card (image_cell_lt (fun y hy => (hP y hy).1) i)
        rw [Finset.card_range] at this
        change _ ≤ (2:ℝ)^i
        exact_mod_cast this
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hid
      obtain ⟨V, h1, h2, h3, h4⟩ := h n T d J hT hs hf D hD hD0 hDi hDm m (by omega)
      refine ⟨V, h1, h2, h3.trans ?_, h4⟩
      have h5 : T*√((2:ℝ)^m) ≤ √T*√((2:ℝ)^(d+m)) := by
        rw [pow_add, sqrt_mul (by positivity), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
        calc T = √T*√T := (mul_self_sqrt hT'.le).symm
          _ ≤ _ := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left h5 hA]
  choose! H hH using key
  refine ⟨H, fun i hi => ⟨(hH i hi).1, (hH i hi).2.1, (hH i hi).2.2.1⟩, ?_⟩
  have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, i ≤ d+J → ∀ v : ℝ → ℝ,
      HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ, NearHits f X v P i →
      ((P.image (cellOf i)).card:ℝ) ≤ H i X := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ≤ d+J
    · filter_upwards [(hH i hi).2.2.2] with X hX _ using hX
    · exact ae_of_all _ fun X h => (hi h).elim
  filter_upwards [hall] with X hX v hv P i hi hP using hX i hi v hv P hP

/-- Visited cells of every depth up to d+J, with one bound for all depths. -/
theorem curve_cells_all {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∃ H : ℕ → (Fin n → ℝ) → ℝ, (∀ i ≤ d+J, Integrable (H i) (iidLaw (densLaw f) n) ∧
      (∀ X, 0 ≤ H i X) ∧ ∫ X, H i X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^i))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → ∀ i ≤ d+J, ((P.image (cellOf i)).card:ℝ) ≤ H i X := by
  obtain ⟨A,ha,h⟩ := curve_cells_all_near hA₀
  refine ⟨A,ha,fun n T d J ht htd hs {f g lam} hf D hd hp hi he => ?_⟩
  obtain ⟨H,b,u⟩ := h n T d J ht htd hs hf D hd hp hi he
  refine ⟨H,b,?_⟩
  filter_upwards [u] with X hu v hv P hP i hi
  apply hu v hv P i hi
  intro y hy
  obtain ⟨loc,hit⟩ := hP y hy
  exact ⟨loc,by rw [← hit,sub_self,abs_zero]; exact sqrt_nonneg _⟩

private theorem nodes_by_level {N : ℕ} {W : Finset ℕ} {H : ℕ → ℝ}
    (hH0 : ∀ i ≤ N, 0 ≤ H i)
    (h2 : ∀ j ≤ N, ((W.image fun l => l/2^j).card:ℝ) ≤ H (N-j)) (r : ℕ) :
    (nodes N W:ℝ) ≤ r*(W.card:ℝ) + ∑ i ∈ Finset.range (N+1-r), H i := by
  have h1 (j : ℕ) : ((W.image fun l => l/2^j).card:ℝ) ≤ W.card := by
    exact_mod_cast Finset.card_image_le
  unfold nodes
  push_cast
  rcases le_total r (N+1) with hr | hr
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
    rw [show N+1-r = k by omega, hk, Finset.sum_range_add]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
      simp
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      refine (h2 (r+(k-1-i)) (by omega)).trans (le_of_eq ?_)
      congr 1; omega
  · refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    have h3 : 0 ≤ ∑ i ∈ Finset.range (N+1-r), H i := Finset.sum_nonneg fun i hi =>
      hH0 i (by have := Finset.mem_range.mp hi; omega)
    have h4 : ((N+1:ℕ):ℝ) ≤ r := by exact_mod_cast hr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) W.card]

/-- The ancestors of a subset W of the visited cells. -/
theorem nodes_split_le {P : Finset ℝ} (hP : ∀ y ∈ P, 0 < y) {N : ℕ} {W : Finset ℕ}
    (hW : W ⊆ P.image (cellOf N)) {H : ℕ → ℝ} (hH0 : ∀ i ≤ N, 0 ≤ H i)
    (hH : ∀ i ≤ N, ((P.image (cellOf i)).card:ℝ) ≤ H i) (r : ℕ) :
    (nodes N W:ℝ) ≤ r*(W.card:ℝ) + ∑ i ∈ Finset.range (N+1-r), H i := by
  refine nodes_by_level hH0 ?_ r
  intro j hj
  refine le_trans ?_ (hH (N-j) (by omega))
  refine Nat.cast_le.mpr (Finset.card_le_card fun k hk => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hW hl)
  exact Finset.mem_image.mpr ⟨y, hy, (cellOf_div hj (hP y hy)).symm⟩

private theorem div_near {u v c d : ℕ} (hd : 0 < d) (h : u ≤ v+c) :
    u/d ≤ v/d+c := by
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hd]
  have t : v < (v/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have s : c ≤ c*d := Nat.le_mul_of_pos_right _ hd
  rw [Nat.succ_eq_add_one, show v/d+c+1 = v/d+1+c by omega, Nat.add_mul]
  omega

/-- A leaf may be up to c indices away from a visited leaf. At each coarser
level each occupied ancestor still covers at most 2c+1 possible indices. -/
theorem nodes_near_le {P : Finset ℝ} (hP : ∀ y ∈ P, 0 < y) {N c : ℕ} {W : Finset ℕ}
    (hW : ∀ l ∈ W, ∃ y ∈ P, l ≤ cellOf N y+c ∧ cellOf N y ≤ l+c)
    {H : ℕ → ℝ} (hH0 : ∀ i ≤ N, 0 ≤ H i)
    (hH : ∀ i ≤ N, ((P.image (cellOf i)).card:ℝ) ≤ H i) (r : ℕ) :
    (nodes N W:ℝ) ≤ r*(W.card:ℝ) + (2*(c:ℝ)+1)*∑ i ∈ Finset.range (N+1-r), H i := by
  rw [Finset.mul_sum]
  refine nodes_by_level (H := fun i => (2*(c:ℝ)+1)*H i)
    (fun i hi => mul_nonneg (by positivity) (hH0 i hi)) ?_ r
  intro j hj
  let S := P.image (cellOf (N-j))
  let B := Finset.range (2*c+1)
  have sub : (W.image fun l => l/2^j) ⊆
      (B ×ˢ S).image (fun z => z.2+z.1-c) := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨y,hy,h1,h2⟩ := hW l hl
    have a := div_near (show 0 < 2^j by positivity) h1
    have b := div_near (show 0 < 2^j by positivity) h2
    let t := cellOf N y / 2^j
    have ht : t ∈ S := Finset.mem_image.mpr ⟨y,hy,(cellOf_div hj (hP y hy)).symm⟩
    refine Finset.mem_image.mpr ⟨(l/2^j+c-t,t), Finset.mem_product.mpr ⟨?_,ht⟩,?_⟩
    · apply Finset.mem_range.mpr
      unfold t
      omega
    · dsimp [t]
      rw [Nat.add_sub_of_le b, Nat.add_sub_cancel]
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product, show B.card = 2*c+1 from Finset.card_range _] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hH (N-j) (by omega)) (by positivity))
  exact_mod_cast h

/-- The number of levels that are treated by their number of leaves. -/
def skip (μ : ℝ) : ℕ := ⌈log (1/μ)⌉₊

theorem skip_small {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) : (1/2:ℝ)^(skip μ) ≤ μ^(1/4:ℝ) := by
  have h2 : log (1/μ) ≤ skip μ := Nat.le_ceil _
  have h3 : 0 ≤ log (1/μ) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  rw [← rpow_natCast, rpow_def_of_pos (by norm_num), rpow_def_of_pos h0, exp_le_exp, one_div,
    log_inv]
  rw [one_div, log_inv] at h2 h3
  nlinarith [log_two_gt_d9]

theorem skip_le {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) :
    ((skip μ:ℝ)+1)*μ^(3/20:ℝ) ≤ 42*μ^(1/8:ℝ) := by
  have h3 : 0 ≤ log (1/μ) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have h2 : (skip μ:ℝ) ≤ log (1/μ)+1 := (Nat.ceil_lt_add_one h3).le
  have h4 := log_le_rpow_div (x := 1/μ) (by positivity) (show (0:ℝ) < 1/40 by norm_num)
  have h5 : (1:ℝ) ≤ (1/μ)^(1/40:ℝ) :=
    one_le_rpow (by rw [le_div_iff₀ h0]; linarith) (by norm_num)
  have h6 : (skip μ:ℝ)+1 ≤ 42*(1/μ)^(1/40:ℝ) := by linarith
  have h7 : (1/μ)^(1/40:ℝ)*μ^(3/20:ℝ) = μ^(1/8:ℝ) := by
    rw [one_div, inv_rpow h0.le, ← rpow_neg h0.le, ← rpow_add h0]; norm_num
  calc _ ≤ 42*(1/μ)^(1/40:ℝ)*μ^(3/20:ℝ) := by gcongr
    _ = _ := by rw [mul_assoc, h7]

end OracleCount.GridH1
