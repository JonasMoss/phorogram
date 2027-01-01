module

public import GridH1.VisitCells

/-! # Visited cells, from the quiet ones and from the visited cells of smaller depth

The step that all bounds for the visited cells of a small set share. The set W of visited cells
and the class of curves are given by a relation Q, so W may depend on the sample.
`visited_bound` holds for one depth and has the means of the two parts on the right.
`visited_scales` puts in the usual sizes of these means, for any two exponents. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

/-- At most 2 U + Z + ∑ H i cells of W contain a knot. Here U counts the quiet ones, H i counts the
visited cells of depth i, and Z has mean at most R (1 + log n). The r levels next to the leaves are
treated by the number of leaves. -/
theorem visited_bound : ∃ R : ℝ, 0 < R ∧ ∀ {n N : ℕ} {T : ℝ}, 0 < T → (n:ℝ) = T^3 →
    1 ≤ (n:ℝ)*width N → ∀ {f g : ℝ → ℝ}, Dens f g → ∀ (r : ℕ)
    (Q : (Fin n → ℝ) → (ℝ → ℝ) → Finset ℝ → Finset ℕ → Prop)
    (U : (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → ℝ),
    Integrable U (iidLaw (densLaw f) n) → (∀ X, 0 ≤ U X) →
    (∀ i ≤ N, Integrable (H i) (iidLaw (densLaw f) n) ∧ ∀ X, 0 ≤ H i X) →
    (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v P W, Q X v P W → ∀ S ⊆ W,
      (∀ k ∈ S, k < 2^N ∧ QuietAt (r+1) n T (times f X) N k ∧ ∃ y ∈ Ioc (left N k) (right N k),
        √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X) →
    (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v P W, Q X v P W → Knots f X v P →
      ∀ i ≤ N, ((P.image (cellOf i)).card:ℝ) ≤ H i X) →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ 2*(∫ X, U X ∂iidLaw (densLaw f) n) + R*(1+log n) +
        ∑ i ∈ Finset.range (N+1-r), ∫ X, H i X ∂iidLaw (densLaw f) n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v P W, Q X v P W → Knots f X v P →
        W ⊆ P.image (cellOf N) → (W.card:ℝ) ≤ V X ∧ (nodes N W:ℝ) ≤ (r+1)*V X := by
  obtain ⟨R, hR, hrare⟩ := rare_leaves_at
  refine ⟨R, hR, fun {n N T} hT hcube hcount {f g} hf r Q U H hU hU0 hH hUa hHa => ?_⟩
  have := hf.prob
  have hn0 : (0:ℝ) < n := by rw [hcube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hs1 : (1:ℝ) ≤ r+1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨E, hE1, hE2, hE3⟩ := quiet_events_at (N := N) hs1 hT hcube hcount
  obtain ⟨Z, hZ, hZ0, hZm, hZa⟩ := hrare n N hn (r+1) hs1 E hE1 hE2 hf
  have hL (X) : 0 ≤ ∑ i ∈ Finset.range (N+1-r), H i X := Finset.sum_nonneg fun i hi =>
    (hH i (by have := Finset.mem_range.mp hi; omega)).2 X
  have hHs : Integrable (fun X => ∑ i ∈ Finset.range (N+1-r), H i X)
      (iidLaw (densLaw f) n) := integrable_finsetSum _ fun i hi =>
    (hH i (by have := Finset.mem_range.mp hi; omega)).1
  refine ⟨fun X => 2*U X + Z X + ∑ i ∈ Finset.range (N+1-r), H i X,
    ((hU.const_mul 2).add hZ).add hHs, fun X => ?_, ?_, ?_⟩
  · have := hL X
    have := hU0 X
    have := hZ0 X
    positivity
  · have h0 : Integrable (fun X => 2*U X + Z X) (iidLaw (densLaw f) n) :=
      (hU.const_mul 2).add hZ
    rw [integral_add h0 hHs, integral_add (hU.const_mul 2) hZ, integral_const_mul,
      integral_finsetSum _ fun i hi => (hH i (by have := Finset.mem_range.mp hi; omega)).1]
    linarith
  · filter_upwards [hUa, hZa, hHa] with X hXU hXZ hXH v P W hQ hP hWP
    have hWlt (k) (hk : k ∈ W) : k < 2^N :=
      Finset.mem_range.mp (image_cell_lt (fun y hy => (hP y hy).1) _ (hWP hk))
    have hq := hXU v P W hQ (W.filter fun k => times f X ∈ E k)
      (Finset.filter_subset _ _) fun k hk => by
        obtain ⟨hk, hkE⟩ := Finset.mem_filter.mp hk
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hWP hk)
        exact ⟨hWlt _ hk, hE3 _ (hWlt _ hk) _ hkE, y, cellOf_mem (hP y hy).1.1, (hP y hy).2⟩
    have hb := hXZ W hWlt
    have hnodes := nodes_split_le (fun y hy => (hP y hy).1.1) hWP (H := fun i => H i X)
      (fun i hi => (hH i hi).2 X) (hXH v P W hQ hP) r
    have hsplit : (W.card:ℝ) = ((W.filter fun k => times f X ∈ E k).card:ℝ) +
        ((W.filter fun k => times f X ∉ E k).card:ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := W)
        (fun k => times f X ∈ E k)).symm
    have hL := hL X
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
    have hZ1 := hZ0 X
    set b := ((W.filter fun k => times f X ∉ E k).card:ℝ)
    set L := ∑ i ∈ Finset.range (N+1-r), H i X
    have hbad : 20*b ≤ Z X + 2*W.card + 2*L := by
      refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < r+1 by linarith)
      have hW0 := Nat.cast_nonneg (α := ℝ) W.card
      nlinarith [mul_nonneg hr0 hZ1, mul_nonneg hr0 hL]
    have hU1 := hU0 X
    have hWV : (W.card:ℝ) ≤ 2*U X + Z X + L := by linarith
    refine ⟨hWV, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hWV hr0]

/-- `visited_bound` with the usual means: (r+1) T √(2^m) μ^b for the quiet cells, and √(T 2^i) for
the visited cells of depth i. The number r of levels has to suit the exponents b and c. -/
theorem visited_scales : ∃ R : ℝ, 0 < R ∧ ∀ {n d J m r : ℕ} {T A A' μ b c : ℝ}, 0 < T → T ≤ 2^d →
    Scales n T d J → m ≤ J → 0 ≤ A → 0 ≤ A' → 0 < μ → ((r:ℝ)+1)*μ^b ≤ 42*μ^c →
    (∑ i ∈ Finset.range (d+m+1-r), √((2:ℝ)^i) ≤ 6*(√((2:ℝ)^(d+m))*μ^c)) →
    ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ (Q : (Fin n → ℝ) → (ℝ → ℝ) → Finset ℝ → Finset ℕ → Prop)
    (U : (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → ℝ),
    Integrable U (iidLaw (densLaw f) n) → (∀ X, 0 ≤ U X) →
    ∫ X, U X ∂iidLaw (densLaw f) n ≤ A'*(((r:ℝ)+1)*(T*√((2:ℝ)^m)*μ^b)) →
    (∀ i ≤ d+J, Integrable (H i) (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ H i X) ∧
      ∫ X, H i X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^i))) →
    (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v P W, Q X v P W → ∀ S ⊆ W,
      (∀ k ∈ S, k < 2^(d+m) ∧ QuietAt (r+1) n T (times f X) (d+m) k ∧
        ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
          √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X) →
    (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v P W, Q X v P W → Knots f X v P →
      ∀ i ≤ d+J, ((P.image (cellOf i)).card:ℝ) ≤ H i X) →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤
        (2+84*A'+R+6*A)*(√T*√((2:ℝ)^(d+m))*μ^c + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v P W, Q X v P W → Knots f X v P →
        W ⊆ P.image (cellOf (d+m)) → (W.card:ℝ) ≤ V X ∧ (nodes (d+m) W:ℝ) ≤ (r+1)*V X := by
  obtain ⟨R, hR, h⟩ := visited_bound
  refine ⟨R, hR, fun {n d J m r T A A' μ b c} hT' hTd hs hm hA hA' hμ hskip hlev {f g} hf
    Q U H hU hU0 hUm hH hUa hHa => ?_⟩
  obtain ⟨V, h1, h2, h3, h4⟩ := h hT' hs.cube (hs.count m hm) hf r Q U H hU hU0
    (fun i hi => ⟨(hH i (by omega)).1, (hH i (by omega)).2.1⟩) hUa
    (by filter_upwards [hHa] with X hX v P W hQ hP i hi using hX v P W hQ hP i (by omega))
  refine ⟨V, h1, h2, h3.trans ?_, h4⟩
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  set q := √T*√((2:ℝ)^(d+m))*μ^c with hqdef
  have hq : 0 ≤ q := by positivity
  have h1 : ∑ i ∈ Finset.range (d+m+1-r), ∫ X, H i X ∂iidLaw (densLaw f) n ≤ 6*A*q := by
    calc _ ≤ ∑ i ∈ Finset.range (d+m+1-r), A*(√T*√((2:ℝ)^i)) :=
          Finset.sum_le_sum fun i hi => (hH i (by have := Finset.mem_range.mp hi; omega)).2.2
      _ = A*√T*∑ i ∈ Finset.range (d+m+1-r), √((2:ℝ)^i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ A*√T*(6*(√((2:ℝ)^(d+m))*μ^c)) := mul_le_mul_of_nonneg_left hlev (by positivity)
      _ = _ := by rw [hqdef]; ring
  have h2 : ∫ X, U X ∂iidLaw (densLaw f) n ≤ 42*A'*q := by
    refine hUm.trans ?_
    have h3 : T*√((2:ℝ)^m) ≤ √T*√((2:ℝ)^(d+m)) := by
      rw [pow_add, sqrt_mul (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
      calc T = √T*√T := (mul_self_sqrt hT'.le).symm
        _ ≤ _ := by gcongr
    calc _ = A'*(T*√((2:ℝ)^m))*(((r:ℝ)+1)*μ^b) := by ring
      _ ≤ A'*(√T*√((2:ℝ)^(d+m)))*(42*μ^c) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 hA') hskip (by positivity) (by positivity)
      _ = _ := by rw [hqdef]; ring
  have h4 : 0 ≤ (2+R)*q := by positivity
  have h5 : 0 ≤ (2+84*A'+6*A)*(1+log n) := by positivity
  linarith

/-- Above the base depth d the number of cells of S₀ is small enough. -/
theorem few_above {T μ c : ℝ} {d N : ℕ} {S₀ : Finset ℕ} (hT : 0 < T) (hd : (2:ℝ)^d ≤ 2*T) (hN : N < d)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hc : c ≤ 1) (hS₀ : (S₀.card:ℝ) ≤ μ*2^N) :
    (S₀.card:ℝ) ≤ 2*(√T*√((2:ℝ)^N)*μ^c) := by
  have h2 : √((2:ℝ)^N) ≤ 2*√T := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hT.le]
    have : (2:ℝ)^N ≤ 2^d := pow_le_pow_right₀ (by norm_num) hN.le
    linarith
  have h3 : μ ≤ μ^c := by
    have := rpow_le_rpow_of_exponent_ge hμ hμ1 hc
    rwa [rpow_one] at this
  calc (S₀.card:ℝ) ≤ μ*2^N := hS₀
    _ = μ*(√((2:ℝ)^N)*√((2:ℝ)^N)) := by rw [mul_self_sqrt (by positivity)]
    _ ≤ μ^c*(2*√T*√((2:ℝ)^N)) := by gcongr
    _ = _ := by ring

end OracleCount.GridH1
