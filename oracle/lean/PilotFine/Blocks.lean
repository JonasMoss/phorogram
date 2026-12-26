module

public import PilotFine.BlockSum
public import PilotFine.Visited

/-! # Visited cells in blocks chosen by the data

`visited_in` needs a set of cells that does not depend on the sample. Here the set is a union of
blocks of depth d, and it may depend on the sample. This is step 2 of 4.1 in `grid-pilots.md` for
the random part of the slope. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1

/-- Quiet visited cells in blocks chosen by the data. -/
theorem good_blocks {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J, ∀ μ s : ℝ, 0 < μ → μ ≤ 1 → 1 ≤ s →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw (densLaw f) n ≤ A*(s*(T*√((2:ℝ)^m)*μ^(3/20:ℝ))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ S₀ : Finset ℕ,
        (S₀.card:ℝ) ≤ μ*2^d → ∀ S : Finset ℕ,
        (∀ k ∈ S, k < 2^(d+m) ∧ k/2^m ∈ S₀ ∧ QuietAt s n T (times f X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  obtain ⟨M, hM, hnode⟩ := node_all
  refine ⟨450*(2+2*A₀+2*M), by positivity, ?_⟩
  intro n T d J hT hs f g hf D hD0 hDi hDm m hmJ μ s hμ hμ1 hs1
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hs0 : 0 < s := by linarith
  have hex (j : ℕ) (i : Fin (2^(d+j))) := fun hj : j ≤ m =>
    hnode hf n d j i hn (hs.half j (hj.trans hmJ)) (hs.count j (hj.trans hmJ))
  choose! K hK using hex
  have hK0 (j) (hj : j ≤ m) (i X) : 0 ≤ K j i X := zero_le_one.trans ((hK j i hj).1 X)
  obtain ⟨U, hU, hU0, hUm, hUs⟩ := block_sum_total (P := iidLaw (densLaw f) n) (T := T)
    (A := 2+2*A₀) (M := 2*M) (μ := μ) (m := m+1) (B := fun j => 2^(d+j))
    (K := K) (D := fun X => (2:ℝ)^d+2*D X) hT'.le hμ hμ1
    (fun j hj i X => hK0 j (by omega) i X)
    (fun j hj i => (hK j i (by omega)).2.1)
    (fun j hj => by
      refine (Finset.sum_le_sum fun i _ => (hK j i (by omega)).2.2.1).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [pow_add]
      calc _ = M*2^j*2^d := by ring
        _ ≤ M*2^j*(2*T) := mul_le_mul_of_nonneg_left hs.root (by positivity)
        _ = _ := by ring)
    (fun X => by have := hD0 X; positivity)
    ((integrable_const _).add (hDi.const_mul 2))
    (by
      rw [integral_add (integrable_const _) (hDi.const_mul 2), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      nlinarith [hs.root])
    (by positivity)
  have hsm : 0 < √((2:ℝ)^m) := by positivity
  refine ⟨fun X => 45*s*√((2:ℝ)^m)/T*U X, hU.const_mul _, fun X => by
    have := hU0 X; positivity, ?_, ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ 45*s*√((2:ℝ)^m)/T*(10*(2+2*A₀+2*M)*T^2*μ^(3/20:ℝ)) :=
          mul_le_mul_of_nonneg_left hUm (by positivity)
      _ = _ := by field_simp; ring
  · have hae : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j : ℕ, ∀ i : Fin (2^(d+j)), j ≤ m →
        ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        volume.real (timeTubeSet (preState (1/√((n:ℝ)*width (d+j)))
            (windowJumps (left (d+j) i) (width (d+j)) (times f X))) u r) ≤ K j i X*r := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
      by_cases hj : j ≤ m
      · filter_upwards [(hK j i hj).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hj h).elim
    filter_upwards [hae, hf.reg n] with X hX hR v hv S₀ hS₀ S hS
    obtain ⟨t, htc, htp, hcov⟩ := few_stopping (hD0 X) hv hmJ
    let t' (j : ℕ) := (t j).filter fun i => i.val/2^j ∈ S₀
    have hsum := hUs X t'
      (fun j hj => (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (htc j (by omega)))
      fun j hj => by
        have h1 : (t' j).card ≤ 2^j*S₀.card := by
          rw [← Finset.card_image_of_injective (t' j) Fin.val_injective]
          refine (Finset.card_le_mul_card_image_of_maps_to (t := S₀) (f := fun i => i/2^j)
            (fun i hi => ?_) (2^j) fun b _ => ?_)
          · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
            exact (Finset.mem_filter.mp hl).2
          · refine (Finset.card_le_card (t := Finset.Ico (b*2^j) ((b+1)*2^j)) fun i hi => ?_).trans
              (by rw [Nat.card_Ico, ← Nat.sub_mul]; simp)
            have h2 := (Finset.mem_filter.mp hi).2
            exact Finset.mem_Ico.mpr
              ((Nat.div_eq_iff (by positivity)).mp h2 |> fun h => ⟨h.1, by
                have := Nat.lt_div_mul_add (a := i) (show 0 < 2^j by positivity)
                rw [h2] at this; rw [add_mul, one_mul]; exact this⟩)
        have h2 := hD0 X
        calc ((t' j).card:ℝ) ≤ 2^j*S₀.card := by exact_mod_cast h1
          _ ≤ 2^j*(μ*2^d) := by gcongr
          _ = μ*2^j*2^d := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    let W (j : ℕ) (i : Fin (2^(d+j))) := S.filter fun k =>
      left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j)
    have hWin (j : ℕ) (hj : j ≤ m) (i : Fin (2^(d+j))) (k : ℕ)
        (h : left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j)) :
        i*2^(m-j) ≤ k ∧ k < i*2^(m-j)+2^(m-j) := by
      have hW := width_pos (d+m)
      have e : width (d+j) = (2^(m-j) : ℕ)*width (d+m) := by
        unfold width
        rw [show d+m = (d+j)+(m-j) by omega, pow_add (1/2:ℝ) (d+j)]
        push_cast
        rw [mul_left_comm, ← mul_pow]
        norm_num
      obtain ⟨h1, h2⟩ := h
      rw [left, left, e, ← mul_assoc] at h1
      rw [right, left, left, e, ← mul_assoc, ← add_mul] at h2
      have h3 := le_of_mul_le_mul_right h1 hW
      have h4 := le_of_mul_le_mul_right h2 hW
      exact ⟨by exact_mod_cast h3, Nat.lt_of_succ_le (by exact_mod_cast h4)⟩
    have hsub : S ⊆ (Finset.range (m+1)).biUnion fun j => (t' j).biUnion (W j) := by
      intro k hk
      obtain ⟨hk1, hkS, _⟩ := hS k hk
      have hx : right (d+m) k ∈ Ioc (0:ℝ) 1 :=
        ⟨(left_nonneg _ _).trans_lt (left_lt_right _ _), right_le hk1⟩
      obtain ⟨j, hj, i, hi, hxi⟩ := hcov _ hx
      have hin := dyadic_inside hj rfl hxi
      obtain ⟨h1, h2⟩ := hWin j hj i k hin
      have h3 : i.val/2^j = k/2^m := by
        have h4 : k/2^(m-j) = i := by
          refine le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_))
            ((Nat.le_div_iff_mul_le (by positivity)).mpr h1)
          rw [Nat.succ_mul]; exact h2
        rw [← h4, Nat.div_div_eq_div_mul, ← pow_add, Nat.sub_add_cancel hj]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨hi, h3 ▸ hkS⟩, Finset.mem_filter.mpr ⟨hk, hin⟩⟩⟩
    have hcard : (S.card:ℝ) ≤ ∑ j ∈ Finset.range (m+1), ∑ i ∈ t' j, ((W j i).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
    have hleaf (j : ℕ) (hj : j ∈ Finset.range (m+1)) (i) (hi : i ∈ t' j) :
        ((W j i).card:ℝ) ≤ 45*s*√((2:ℝ)^m)/T*(T/√((2:ℝ)^j)*K j i X) := by
      have hj' : j ≤ m := Finset.mem_range_succ_iff.mp hj
      have hK1 := (hK j i hj').1 X
      have hsj : 0 < √((2:ℝ)^j) := by positivity
      have hwm := width_pos (d+m)
      have hwj := width_pos (d+j)
      have hWc : ((W j i).card:ℝ) ≤ 2^(m-j) := by
        have h1 : W j i ⊆ Finset.Ico (i*2^(m-j)) (i*2^(m-j)+2^(m-j)) := fun k hk =>
          Finset.mem_Ico.mpr (hWin j hj' i k (Finset.mem_filter.mp hk).2)
        have h2 := Finset.card_le_card h1
        rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h2
        exact_mod_cast h2
      have e : 45*s*√((2:ℝ)^m)/T*(T/√((2:ℝ)^j)*K j i X) =
          45*s*K j i X*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by field_simp
      rw [e]
      rcases htp j hj' i (Finset.mem_filter.mp hi).1 with rfl | hen
      · rw [Nat.sub_self, pow_zero] at hWc
        rw [div_self hsj.ne', mul_one]
        nlinarith
      · have er : width (d+m)/width (d+j) = 1/2^(m-j) := by
          rw [div_eq_div_iff hwj.ne' (by positivity)]
          unfold width
          rw [show d+m = (d+j)+(m-j) by omega, pow_add (1/2:ℝ) (d+j), mul_assoc, ← mul_pow]
          norm_num
        have e2 : √(width (d+m)/width (d+j)) = √((2:ℝ)^j)/√((2:ℝ)^m) := by
          rw [← sqrt_div (by positivity), er]
          congr 1
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
          congr 1; omega
        have h1 := leaf_good_in (w := times f X) (a := left (d+j) i) (b := width (d+j)) (T := T)
          (K := K j i X) (v := v) (N := d+m) (S := W j i) (S₀ := W j i) hR.inj hwj hT' hs1 hs.cube
          (hs.count m hmJ) (width_anti.antitone (by omega)) hen subset_rfl
          (by
            rw [er, mul_one_div]
            exact ((div_le_one (by positivity)).mpr hWc).trans hK1)
          (fun u hu r hr => (measureReal_mono inter_subset_right
            ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne).trans
              (hX j i hj' u hu r hr))
          (fun k hk => by
            obtain ⟨hk1, h2, h3⟩ := Finset.mem_filter.mp hk
            obtain ⟨_, _, h4, h5⟩ := hS k hk1
            exact ⟨h2, h3, h4, h5⟩)
        rw [e2] at h1
        calc ((W j i).card:ℝ) =
              (W j i).card*(√((2:ℝ)^j)/√((2:ℝ)^m))*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    refine hcard.trans ((Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi =>
      hleaf j hj i hi).trans ?_)
    simp_rw [← Finset.mul_sum] at hsum ⊢
    exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Visited cells in blocks chosen by the data.** One variable V bounds the number of visited cells
of depth N in every set of blocks of depth d with share at most μ. The set may depend on the
sample. -/
theorem visited_blocks {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ m ≤ J, ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^(d+m))*μ^(1/8:ℝ) + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ P : Finset ℝ,
        Knots f X v P → ∀ S₀ : Finset ℕ, (S₀.card:ℝ) ≤ μ*2^d →
        (((P.image (cellOf (d+m))).filter fun k => k/2^m ∈ S₀).card:ℝ) ≤ V X := by
  obtain ⟨A, hA, hall⟩ := few_cells_all hA₀
  obtain ⟨A', hA', hgood⟩ := good_blocks hA₀
  obtain ⟨R, hR, hrare⟩ := rare_leaves_at
  refine ⟨2+84*A'+R+6*A, by positivity, ?_⟩
  intro n T d J hT hTd hs f g hf D hD0 hDi hDm m hmJ μ hμ hμ1
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hμ8 : 0 < μ^(1/8:ℝ) := by positivity
  set Q := √T*√((2:ℝ)^(d+m))*μ^(1/8:ℝ) with hQdef
  have hQ : 0 ≤ Q := by positivity
  obtain ⟨H, hH, hHa⟩ := hall n T d J hT hTd hs hf D hD0 hDi hDm
  let r := skip μ
  have hs1 : (1:ℝ) ≤ r+1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨U, hU, hU0, hUm, hUa⟩ := hgood n T d J hT hs hf D hD0 hDi hDm m hmJ μ (r+1)
    hμ hμ1 hs1
  obtain ⟨E, hE1, hE2, hE3⟩ := quiet_events_at (N := d+m) hs1 hT' hs.cube (hs.count m hmJ)
  obtain ⟨Z, hZ, hZ0, hZm, hZa⟩ := hrare n (d+m) hn (r+1) hs1 E hE1 hE2 hf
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
        _ ≤ A*√T*(6*(√((2:ℝ)^(d+m))*μ^(1/8:ℝ))) :=
            mul_le_mul_of_nonneg_left (upper_levels hμ hμ1 _) (by positivity)
        _ = _ := by rw [hQdef]; ring
    have h2 : ∫ X, U X ∂iidLaw (densLaw f) n ≤ 42*A'*Q := by
      refine hUm.trans ?_
      have h3 : T*√((2:ℝ)^m) ≤ √T*√((2:ℝ)^(d+m)) := by
        rw [pow_add, sqrt_mul (by positivity), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
        calc T = √T*√T := (mul_self_sqrt hT'.le).symm
          _ ≤ _ := by gcongr
      calc _ = A'*(T*√((2:ℝ)^m))*(((r:ℝ)+1)*μ^(3/20:ℝ)) := by ring
        _ ≤ A'*(√T*√((2:ℝ)^(d+m)))*(42*μ^(1/8:ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hA') (skip_le hμ hμ1) (by positivity)
            (by positivity)
        _ = _ := by rw [hQdef]; ring
    have h4 : 0 ≤ R*Q := by positivity
    have h5 : 0 ≤ (2+84*A'+6*A)*(1+log n) := by positivity
    linarith
  · filter_upwards [hUa, hZa, hHa] with X hXU hXZ hXH v hv P hP S₀ hS₀
    set W := (P.image (cellOf (d+m))).filter fun k => k/2^m ∈ S₀
    have hWP : W ⊆ P.image (cellOf (d+m)) := Finset.filter_subset _ _
    have hWlt (k) (hk : k ∈ W) : k < 2^(d+m) :=
      Finset.mem_range.mp (image_cell_lt (fun y hy => (hP y hy).1) _ (hWP hk))
    have hq := hXU v hv S₀ hS₀ (W.filter fun k => times f X ∈ E k) fun k hk => by
        obtain ⟨hk, hkE⟩ := Finset.mem_filter.mp hk
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hWP hk)
        exact ⟨hWlt _ hk, (Finset.mem_filter.mp hk).2, hE3 _ (hWlt _ hk) _ hkE, y, cellOf_mem (hP y hy).1.1, (hP y hy).2⟩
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
    change (W.card:ℝ) ≤ 2*U X + Z X + L
    linarith

end OracleCount.PilotFine
