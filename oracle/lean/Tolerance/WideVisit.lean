module

public import GridH1.VisitSmall
public import Tolerance.WideGood
import Mathlib.Tactic

/-! # Visited cells of a small fixed set, with the exponent 17/100

`visited_in` of `GridH1/VisitSmall.lean` with `wide_good`. The exponent is above 1/6. This is needed
if only ∫ f'^2 is known to be finite. -/

open MeasureTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

theorem wide_levels {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1-skip (μ^2)), √((2:ℝ)^i) ≤ 6*(√((2:ℝ)^N)*μ^(17/100:ℝ)) := by
  refine (upper_levels (by positivity) (pow_le_one₀ h0.le h1) N).trans ?_
  have h2 : (μ^2)^(1/8:ℝ) ≤ μ^(17/100:ℝ) := by
    rw [← rpow_natCast, ← rpow_mul h0.le]
    exact rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
  gcongr

theorem wide_skip {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) :
    ((skip (μ^2):ℝ)+1)*μ^(11/50:ℝ) ≤ 42*μ^(17/100:ℝ) := by
  have h2 := skip_le (μ := μ^2) (by positivity) (pow_le_one₀ h0.le h1)
  have e1 : (μ^2)^(3/20:ℝ) = μ^(11/50:ℝ)*μ^(2/25:ℝ) := by
    rw [← rpow_natCast, ← rpow_mul h0.le, ← rpow_add h0]; norm_num
  have e2 : (μ^2)^(1/8:ℝ) = μ^(17/100:ℝ)*μ^(2/25:ℝ) := by
    rw [← rpow_natCast, ← rpow_mul h0.le, ← rpow_add h0]; norm_num
  rw [e1, e2, ← mul_assoc, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- **Visited cells of a small set S₀**, for all curves of bounded energy at once: at most
A √(T 2^N) μ^(17/100) in mean, up to a logarithm. The same variable bounds the number of ancestors,
up to a factor of the order log(1/μ). -/
theorem wide_visit {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ N ≤ d+J, ∀ (S₀ : Finset ℕ) (μ : ℝ), 0 < μ → μ ≤ 1 → (S₀.card:ℝ) ≤ μ*2^N →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^N)*μ^(17/100:ℝ) + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → ((P.image (cellOf N) ∩ S₀).card:ℝ) ≤ V X ∧
        (d ≤ N → (nodes N (P.image (cellOf N) ∩ S₀):ℝ) ≤ (skip (μ^2)+1)*V X) := by
  obtain ⟨A, hA, hall⟩ := curve_cells_all hA₀
  obtain ⟨A', hA', hgood⟩ := wide_good hA₀
  obtain ⟨R, hR, hrare⟩ := rare_leaves_at
  refine ⟨2+84*A'+R+6*A, by positivity, ?_⟩
  intro n T d J hT hTd hs f g lam hf D hD hD0 hDi hDm N hN S₀ μ hμ hμ1 hS₀
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hμ8 : 0 < μ^(17/100:ℝ) := by positivity
  set Q := √T*√((2:ℝ)^N)*μ^(17/100:ℝ) with hQdef
  have hQ : 0 ≤ Q := by positivity
  rcases lt_or_ge N d with hNd | hNd
  · refine ⟨fun _ => S₀.card, integrable_const _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      have h1 : (S₀.card:ℝ) ≤ 2*Q := by
        have h2 : √((2:ℝ)^N) ≤ 2*√T := by
          rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hT'.le]
          have : (2:ℝ)^N ≤ 2^d := pow_le_pow_right₀ (by norm_num) hNd.le
          linarith [hs.root]
        have h3 : μ ≤ μ^(17/100:ℝ) := by
          have := rpow_le_rpow_of_exponent_ge hμ hμ1 (show (17/100:ℝ) ≤ 1 by norm_num)
          rwa [rpow_one] at this
        calc (S₀.card:ℝ) ≤ μ*2^N := hS₀
          _ = μ*(√((2:ℝ)^N)*√((2:ℝ)^N)) := by rw [mul_self_sqrt (by positivity)]
          _ ≤ μ^(17/100:ℝ)*(2*√T*√((2:ℝ)^N)) := by gcongr
          _ = _ := by rw [hQdef]; ring
      have h2 : 0 ≤ (84*A'+R+6*A)*Q := by positivity
      have h3 : 0 ≤ (2+84*A'+R+6*A)*(1+log n) := by positivity
      linarith
    · refine ae_of_all _ fun X v _ P _ => ⟨?_, fun h => absurd h (not_le.mpr hNd)⟩
      exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNd
  have hmJ : m ≤ J := by omega
  obtain ⟨H, hH, hHa⟩ := hall n T d J hT hTd hs hf D hD hD0 hDi hDm
  let r := skip (μ^2)
  have hs1 : (1:ℝ) ≤ r+1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨U, hU, hU0, hUm, hUa⟩ := hgood n T d J hT hs hf.toDens D hD0 hDi hDm m hmJ S₀ μ (r+1)
    hμ hS₀ hs1
  obtain ⟨E, hE1, hE2, hE3⟩ := quiet_events_at (N := d+m) hs1 hT' hs.cube (hs.count m hmJ)
  obtain ⟨Z, hZ, hZ0, hZm, hZa⟩ := hrare n (d+m) hn (r+1) hs1 E hE1 hE2 hf.toDens
  have hHs : Integrable (fun X => ∑ i ∈ Finset.range (d+m+1-r), H i X)
      (iidLaw (densLaw f) n) := integrable_finsetSum _ fun i hi =>
    (hH i (by have := Finset.mem_range.mp hi; omega)).1
  refine ⟨fun X => 2*U X + Z X + ∑ i ∈ Finset.range (d+m+1-r), H i X,
    ((hU.const_mul 2).add hZ).add hHs, fun X => ?_, ?_, ?_⟩
  · have h1 : 0 ≤ ∑ i ∈ Finset.range (d+m+1-r), H i X := Finset.sum_nonneg fun i hi =>
      (hH i (by have := Finset.mem_range.mp hi; omega)).2.1 X
    have := hU0 X
    have := hZ0 X
    positivity
  · have h0 : Integrable (fun X => 2*U X + Z X) (iidLaw (densLaw f) n) :=
      (hU.const_mul 2).add hZ
    rw [integral_add h0 hHs, integral_add (hU.const_mul 2) hZ, integral_const_mul,
      integral_finsetSum _ fun i hi => (hH i (by have := Finset.mem_range.mp hi; omega)).1]
    have h1 : ∑ i ∈ Finset.range (d+m+1-r), ∫ X, H i X ∂iidLaw (densLaw f) n ≤ 6*A*Q := by
      calc _ ≤ ∑ i ∈ Finset.range (d+m+1-r), A*(√T*√((2:ℝ)^i)) :=
            Finset.sum_le_sum fun i hi => (hH i (by have := Finset.mem_range.mp hi; omega)).2.2
        _ = A*√T*∑ i ∈ Finset.range (d+m+1-r), √((2:ℝ)^i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ A*√T*(6*(√((2:ℝ)^(d+m))*μ^(17/100:ℝ))) :=
            mul_le_mul_of_nonneg_left (wide_levels hμ hμ1 _) (by positivity)
        _ = _ := by rw [hQdef]; ring
    have h2 : ∫ X, U X ∂iidLaw (densLaw f) n ≤ 42*A'*Q := by
      refine hUm.trans ?_
      have h3 : T*√((2:ℝ)^m) ≤ √T*√((2:ℝ)^(d+m)) := by
        rw [pow_add, sqrt_mul (by positivity), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
        calc T = √T*√T := (mul_self_sqrt hT'.le).symm
          _ ≤ _ := by gcongr
      calc _ = A'*(T*√((2:ℝ)^m))*(((r:ℝ)+1)*μ^(11/50:ℝ)) := by ring
        _ ≤ A'*(√T*√((2:ℝ)^(d+m)))*(42*μ^(17/100:ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hA') (wide_skip hμ hμ1) (by positivity)
            (by positivity)
        _ = _ := by rw [hQdef]; ring
    have h4 : 0 ≤ R*Q := by positivity
    have h5 : 0 ≤ (2+84*A'+6*A)*(1+log n) := by positivity
    linarith
  · filter_upwards [hUa, hZa, hHa] with X hXU hXZ hXH v hv P hP
    set W := P.image (cellOf (d+m)) ∩ S₀
    have hWP : W ⊆ P.image (cellOf (d+m)) := Finset.inter_subset_left
    have hWlt (k) (hk : k ∈ W) : k < 2^(d+m) :=
      Finset.mem_range.mp (image_cell_lt (fun y hy => (hP y hy).1) _ (hWP hk))
    have hq := hXU v hv (W.filter fun k => times f X ∈ E k)
      ((Finset.filter_subset _ _).trans Finset.inter_subset_right) fun k hk => by
        obtain ⟨hk, hkE⟩ := Finset.mem_filter.mp hk
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hWP hk)
        exact ⟨hWlt _ hk, hE3 _ (hWlt _ hk) _ hkE, y, cellOf_mem (hP y hy).1.1, (hP y hy).2⟩
    have hb := hXZ W hWlt
    have hnodes := nodes_split_le (fun y hy => (hP y hy).1.1) hWP (H := fun i => H i X)
      (fun i hi => (hH i (by omega)).2.1 X) (fun i hi => hXH v hv P hP i (by omega)) r
    have hsplit : (W.card:ℝ) = ((W.filter fun k => times f X ∈ E k).card:ℝ) +
        ((W.filter fun k => times f X ∉ E k).card:ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := W)
        (fun k => times f X ∈ E k)).symm
    have hL : 0 ≤ ∑ i ∈ Finset.range (d+m+1-r), H i X := Finset.sum_nonneg fun i hi =>
      (hH i (by have := Finset.mem_range.mp hi; omega)).2.1 X
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
    have hZ1 := hZ0 X
    set b := ((W.filter fun k => times f X ∉ E k).card:ℝ)
    set L := ∑ i ∈ Finset.range (d+m+1-r), H i X
    have hbad : 20*b ≤ Z X + 2*W.card + 2*L := by
      refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < r+1 by linarith)
      have hW0 := Nat.cast_nonneg (α := ℝ) W.card
      nlinarith [mul_nonneg hr0 hZ1, mul_nonneg hr0 hL]
    have hU1 := hU0 X
    have hWV : (W.card:ℝ) ≤ 2*U X + Z X + L := by linarith
    refine ⟨hWV, fun _ => ?_⟩
    change (nodes (d+m) W:ℝ) ≤ ((r:ℝ)+1)*(2*U X + Z X + L)
    nlinarith [mul_le_mul_of_nonneg_left hWV hr0]

end OracleCount.Tolerance
