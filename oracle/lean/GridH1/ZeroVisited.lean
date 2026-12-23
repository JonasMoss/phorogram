module

public import GridH1.VisitSmall
public import GridH1.ZeroCells

/-! # Visited cells of a small fixed set, inside a block

`visited_in` with a block of K base cells in place of [0,1], and with energy of order K. The number
of cells of S₀ that contain a knot has mean at most A (K √(2^m) μ^(1/8) + log n), where μ is the
share of S₀ among the cells of the block. The constant depends on A₀ only. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem visited_block {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T K : ℝ) (e m : ℕ), 0 < T → (n:ℝ) = T^3 → 1+log n ≤ K → width e ≤ 1/2 →
    1 ≤ (n:ℝ)*width (e+m) → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*K → ∀ Q : Finset ℕ, Block e K Q →
    ∀ (S₀ : Finset ℕ) (μ : ℝ), (∀ k ∈ S₀, k/2^m ∈ Q) → 0 < μ → μ ≤ 1 →
    (S₀.card:ℝ) ≤ μ*(K*2^m) →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(K*√((2:ℝ)^m)*μ^(1/8:ℝ) + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → (∀ y ∈ P, cellOf e y ∈ Q) →
          ((P.image (cellOf (e+m)) ∩ S₀).card:ℝ) ≤ V X := by
  obtain ⟨A, hA, hall⟩ := block_cells hA₀
  obtain ⟨A', hA', hgood⟩ := good_block (β := 3/20) hA₀ (by norm_num) (by norm_num)
  obtain ⟨R, hR, hrare⟩ := rare_leaves_at
  refine ⟨84*A'+R+6*(A+1)+4, by positivity, ?_⟩
  intro n T K e m hT hcube hKL hhalf hcount f g hf D hD0 hDi hDm Q hQ S₀ μ hS₀Q hμ hμ1 hS₀
  have := hf.prob
  have hn0 : (0:ℝ) < n := by rw [hcube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hK : 0 < K := by linarith
  have hμ8 : 0 < μ^(1/8:ℝ) := by positivity
  set q := K*√((2:ℝ)^m)*μ^(1/8:ℝ) with hqdef
  have hq : 0 ≤ q := by positivity
  obtain ⟨H₀, hH₀, hH₀a⟩ := hall n T K e m hT hcube hKL hhalf hcount hf D hD0 hDi hDm Q hQ
  let H (l : ℕ) (X : Fin n → ℝ) : ℝ := if l < e then K*(1/2)^(e-l) + 2 else H₀ (l-e) X
  have hH (l : ℕ) (hl : l ≤ e+m) : Integrable (H l) (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ H l X) ∧
      ∫ X, H l X ∂iidLaw (densLaw f) n ≤ (A+1)*K/√((2:ℝ)^e)*√((2:ℝ)^l) + 2 := by
    have hse : 0 < √((2:ℝ)^e) := by positivity
    by_cases hle : l < e
    · simp only [H, hle, ite_true]
      refine ⟨integrable_const _, fun _ => by positivity, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle.le
      rw [Nat.add_sub_cancel_left, pow_add, sqrt_mul (by positivity)]
      have h1 : (1/2:ℝ)^j ≤ 1/√((2:ℝ)^j) := by
        rw [one_div_pow]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [sqrt_le_left (by positivity)]
        exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
      have hl' : 0 < √((2:ℝ)^l) := by positivity
      have e1 : (A+1)*K/(√((2:ℝ)^l)*√((2:ℝ)^j))*√((2:ℝ)^l) = (A+1)*(K*(1/√((2:ℝ)^j))) := by
        field_simp
      rw [e1]
      have h2 : K*(1/2)^j ≤ K*(1/√((2:ℝ)^j)) := by gcongr
      have h3 : 0 ≤ A*(K*(1/√((2:ℝ)^j))) := by positivity
      linarith
    · simp only [H, hle, ite_false]
      obtain ⟨h1, h2, h3⟩ := hH₀ (l-e) (by omega)
      refine ⟨h1, h2, h3.trans ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hle)
      rw [Nat.add_sub_cancel_left, pow_add, sqrt_mul (by positivity)]
      have e1 : (A+1)*K/√((2:ℝ)^e)*(√((2:ℝ)^e)*√((2:ℝ)^j)) = (A+1)*(K*√((2:ℝ)^j)) := by
        field_simp
      rw [e1]
      have h4 : 0 ≤ K*√((2:ℝ)^j) := by positivity
      linarith
  let r := skip μ
  have hs1 : (1:ℝ) ≤ r+1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨U, hU, hU0, hUm, hUa⟩ := hgood n T K e m hT hcube hK hhalf hcount hf D hD0 hDi hDm Q S₀ μ
    (r+1) hQ.card hS₀Q hμ hS₀ hs1
  obtain ⟨E, hE1, hE2, hE3⟩ := quiet_events_at (N := e+m) hs1 hT hcube hcount
  obtain ⟨Z, hZ, hZ0, hZm, hZa⟩ := hrare n (e+m) hn (r+1) hs1 E hE1 hE2 hf
  have hHs : Integrable (fun X => ∑ i ∈ Finset.range (e+m+1-r), H i X)
      (iidLaw (densLaw f) n) := integrable_finsetSum _ fun i hi =>
    (hH i (by have := Finset.mem_range.mp hi; omega)).1
  have hL (X) : 0 ≤ ∑ i ∈ Finset.range (e+m+1-r), H i X := Finset.sum_nonneg fun i hi =>
      (hH i (by have := Finset.mem_range.mp hi; omega)).2.1 X
  refine ⟨fun X => 2*U X + Z X + ∑ i ∈ Finset.range (e+m+1-r), H i X,
    ((hU.const_mul 2).add hZ).add hHs, fun X => ?_, ?_, ?_⟩
  · have := hL X
    have := hU0 X
    have := hZ0 X
    positivity
  · have h0 : Integrable (fun X => 2*U X + Z X) (iidLaw (densLaw f) n) :=
      (hU.const_mul 2).add hZ
    rw [integral_add h0 hHs, integral_add (hU.const_mul 2) hZ, integral_const_mul,
      integral_finsetSum _ fun i hi => (hH i (by have := Finset.mem_range.mp hi; omega)).1]
    have h1 : ∑ i ∈ Finset.range (e+m+1-r), ∫ X, H i X ∂iidLaw (densLaw f) n ≤
        6*(A+1)*q + 4*(1+log n) := by
      calc _ ≤ ∑ i ∈ Finset.range (e+m+1-r), ((A+1)*K/√((2:ℝ)^e)*√((2:ℝ)^i) + 2) :=
            Finset.sum_le_sum fun i hi => (hH i (by have := Finset.mem_range.mp hi; omega)).2.2
        _ = (A+1)*K/√((2:ℝ)^e)*∑ i ∈ Finset.range (e+m+1-r), √((2:ℝ)^i) +
            ((e+m+1-r:ℕ):ℝ)*2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ (A+1)*K/√((2:ℝ)^e)*(6*(√((2:ℝ)^(e+m))*μ^(1/8:ℝ))) + 2*(1+log n)*2 := by
            refine add_le_add (mul_le_mul_of_nonneg_left (upper_levels hμ hμ1 _) (by positivity))
              (mul_le_mul_of_nonneg_right (le_trans ?_ (depth_log hcount)) (by norm_num))
            exact_mod_cast Nat.sub_le _ _
        _ = _ := by
            rw [hqdef, pow_add, sqrt_mul (by positivity)]
            have : 0 < √((2:ℝ)^e) := by positivity
            field_simp
            ring
    have h2 : ∫ X, U X ∂iidLaw (densLaw f) n ≤ 42*A'*q := by
      refine hUm.trans ?_
      calc _ = A'*(K*√((2:ℝ)^m))*(((r:ℝ)+1)*μ^(3/20:ℝ)) := by ring
        _ ≤ A'*(K*√((2:ℝ)^m))*(42*μ^(1/8:ℝ)) :=
          mul_le_mul_of_nonneg_left (skip_le hμ hμ1) (by positivity)
        _ = _ := by rw [hqdef]; ring
    have h4 : 0 ≤ (R+4)*q := by positivity
    have h5 : 0 ≤ (84*A'+6*(A+1))*(1+log n) := by positivity
    linarith
  · filter_upwards [hUa, hZa, hH₀a] with X hXU hXZ hXH v hv P hP hin
    set W := P.image (cellOf (e+m)) ∩ S₀
    have hWP : W ⊆ P.image (cellOf (e+m)) := Finset.inter_subset_left
    have hWlt (k) (hk : k ∈ W) : k < 2^(e+m) :=
      Finset.mem_range.mp (image_cell_lt (fun y hy => (hP y hy).1) _ (hWP hk))
    have hgq := hXU v hv (W.filter fun k => times f X ∈ E k)
      ((Finset.filter_subset _ _).trans Finset.inter_subset_right) fun k hk => by
        obtain ⟨hk, hkE⟩ := Finset.mem_filter.mp hk
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hWP hk)
        exact ⟨hWlt _ hk, hE3 _ (hWlt _ hk) _ hkE, y, cellOf_mem (hP y hy).1.1, (hP y hy).2⟩
    have hb := hXZ W hWlt
    have hHP (i : ℕ) (hi : i ≤ e+m) : ((P.image (cellOf i)).card:ℝ) ≤ H i X := by
      by_cases hle : i < e
      · simp only [H, hle, ite_true]
        exact above_base hQ (fun y hy => (hP y hy).1.1) hin hle.le
      · simp only [H, hle, ite_false]
        have := hXH v hv P hP hin (i-e) (by omega)
        rwa [Nat.add_sub_cancel' (not_lt.mp hle)] at this
    have hnodes := nodes_split_le (fun y hy => (hP y hy).1.1) hWP (H := fun i => H i X)
      (fun i hi => (hH i hi).2.1 X) hHP r
    have hsplit : (W.card:ℝ) = ((W.filter fun k => times f X ∈ E k).card:ℝ) +
        ((W.filter fun k => times f X ∉ E k).card:ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := W)
        (fun k => times f X ∈ E k)).symm
    have hL := hL X
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
    have hZ1 := hZ0 X
    set b := ((W.filter fun k => times f X ∉ E k).card:ℝ)
    set L := ∑ i ∈ Finset.range (e+m+1-r), H i X
    have hbad : 20*b ≤ Z X + 2*W.card + 2*L := by
      refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < r+1 by linarith)
      have hW0 := Nat.cast_nonneg (α := ℝ) W.card
      nlinarith [mul_nonneg hr0 hZ1, mul_nonneg hr0 hL]
    change (W.card:ℝ) ≤ 2*U X + Z X + L
    linarith

end OracleCount.GridH1
