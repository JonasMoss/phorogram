module

public import GridH1.VisitCells
public import GridH1.ZeroQuiet

/-! # All visited cells of a block, at every depth

If the knots lie in the cells of a block Q of K base cells of depth e and the curve has energy of
order K, the number of visited cells of depth e+i has mean at most A K √(2^i). -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {K : ℝ} {Q : Finset ℕ} {n e m : ℕ}

theorem depth_log {N : ℕ} (h : 1 ≤ (n:ℝ)*width N) : (N:ℝ)+1 ≤ 2*(1+log n) := by
  have h1 : (2:ℝ)^N ≤ n := by
    have h3 := width_mul N
    push_cast at h3
    calc (2:ℝ)^N = 2^N*1 := (mul_one _).symm
      _ ≤ 2^N*(n*width N) := by gcongr
      _ = n*(2^N*width N) := by ring
      _ = n := by rw [h3, mul_one]
  have h2 := log_le_log (by positivity) h1
  rw [log_pow] at h2
  nlinarith [log_two_gt_d9, Nat.cast_nonneg (α := ℝ) N]

/-- The descendants of the block at depth e+i. -/
def descend (Q : Finset ℕ) (e i : ℕ) : Finset ℕ :=
  (Finset.range (2^(e+i))).filter fun k => k/2^i ∈ Q

theorem descend_card (hQ : (Q.card:ℝ) ≤ K) (i : ℕ) :
    ((descend Q e i).card:ℝ) ≤ 1*(K*2^i) := by
  have h1 : descend Q e i ⊆ Q.biUnion fun q => (Finset.range (2^i)).image fun r => 2^i*q+r := by
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp hk).2, Finset.mem_image.mpr ⟨k%2^i,
      Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), Nat.div_add_mod _ _⟩⟩
  have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ (2^i) fun q _ =>
    Finset.card_image_le.trans (Finset.card_range _).le)
  calc ((descend Q e i).card:ℝ) ≤ (Q.card*2^i:ℕ) := by exact_mod_cast h2
    _ ≤ _ := by push_cast; rw [one_mul]; gcongr

/-- The visited cells above the base are cells of the block. -/
theorem above_base (hQ : Block e K Q) {P : Finset ℝ} (hP : ∀ y ∈ P, 0 < y)
    (hin : ∀ y ∈ P, cellOf e y ∈ Q) {l : ℕ} (hl : l ≤ e) :
    ((P.image (cellOf l)).card:ℝ) ≤ K*(1/2)^(e-l) + 2 := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun k hk => ?_)) (hQ.up (e-l) (by omega))
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
  refine Finset.mem_image.mpr ⟨_, hin y hy, ?_⟩
  rw [cellOf_div (by omega) (hP y hy), Nat.sub_sub_self hl]

theorem above_sum (hK : 0 ≤ K) (e : ℕ) :
    ∑ l ∈ Finset.range e, (K*(1/2)^(e-l) + 2) ≤ K + 2*e := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ l ∈ Finset.range e, (1/2:ℝ)^(e-l) = 1 - (1/2)^e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
        Finset.sum_congr rfl fun l hl => by
          rw [show e+1-l = (e-l)+1 by have := Finset.mem_range.mp hl; omega, pow_succ],
        ← Finset.sum_mul, ih, pow_succ]
      ring
  rw [h1]
  have : 0 ≤ (1/2:ℝ)^e := by positivity
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith

theorem block_cells {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T K : ℝ) (e J : ℕ), 0 < T → (n:ℝ) = T^3 → 1+log n ≤ K → width e ≤ 1/2 →
    1 ≤ (n:ℝ)*width (e+J) → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*K → ∀ Q : Finset ℕ, Block e K Q →
    ∃ H : ℕ → (Fin n → ℝ) → ℝ, (∀ i ≤ J, Integrable (H i) (iidLaw (densLaw f) n) ∧
      (∀ X, 0 ≤ H i X) ∧ ∫ X, H i X ∂iidLaw (densLaw f) n ≤ A*(K*√((2:ℝ)^i))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → (∀ y ∈ P, cellOf e y ∈ Q) → ∀ i ≤ J,
          ((P.image (cellOf (e+i))).card:ℝ) ≤ H i X := by
  obtain ⟨A, hA, hgood⟩ := good_block (β := 3/20) hA₀ (by norm_num) (by norm_num)
  obtain ⟨R, hR, hrare⟩ := rare_leaves_at
  refine ⟨20*(A+R+1), by positivity, ?_⟩
  intro n T K e J hT hcube hKL hhalf hcount f g hf D hD0 hDi hDm Q hQ
  have := hf.prob
  have hn0 : (0:ℝ) < n := by rw [hcube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hK : 0 < K := by linarith
  have hcount' (i : ℕ) (hi : i ≤ J) : 1 ≤ (n:ℝ)*width (e+i) :=
    hcount.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) hn0.le)
  have he : (e:ℝ)+1 ≤ 2*K := (depth_log (hcount' 0 (Nat.zero_le _))).trans (by linarith)
  have hG (i : ℕ) (hi : i ≤ J) : ∃ F : (Fin n → ℝ) → ℝ, Integrable F (iidLaw (densLaw f) n) ∧
      (∀ X, 0 ≤ F X) ∧ ∫ X, F X ∂iidLaw (densLaw f) n ≤ (A+R+1)*(K*√((2:ℝ)^i)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → (∀ y ∈ P, cellOf e y ∈ Q) → ((P.image (cellOf (e+i))).card:ℝ) ≤
          2*F X + 1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (e+j))).card:ℝ) := by
    obtain ⟨U, hU, hU0, hUm, hUa⟩ := hgood n T K e i hT hcube hK hhalf (hcount' i hi) hf D hD0 hDi
      hDm Q (descend Q e i) 1 1 hQ.card (fun k hk => (Finset.mem_filter.mp hk).2) one_pos
      (descend_card hQ.card i) le_rfl
    obtain ⟨E, hE1, hE2, hE3⟩ := quiet_events_at (N := e+i) (s := 1) le_rfl hT hcube (hcount' i hi)
    obtain ⟨Z, hZ, hZ0, hZm, hZa⟩ := hrare n (e+i) hn 1 le_rfl E hE1 hE2 hf
    refine ⟨fun X => U X + Z X + K, (hU.add hZ).add (integrable_const _),
      fun X => by have := hU0 X; have := hZ0 X; positivity, ?_, ?_⟩
    · have e1 : ∫ X, (U X+Z X+K) ∂iidLaw (densLaw f) n =
          (∫ X, (U X+Z X) ∂iidLaw (densLaw f) n) + ∫ _, K ∂iidLaw (densLaw f) n :=
        integral_add (hU.add hZ) (integrable_const _)
      rw [e1, integral_add hU hZ, integral_const, probReal_univ, one_smul]
      have h1 : 1 ≤ √((2:ℝ)^i) := one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
      rw [one_rpow, one_mul, mul_one] at hUm
      have h3 : R*(1+log n) ≤ R*K := by gcongr
      have h4 : (R+1)*K*1 ≤ (R+1)*K*√((2:ℝ)^i) := by gcongr
      linarith
    · filter_upwards [hUa, hZa] with X hXU hXZ v hv P hP hin
      let S := P.image (cellOf (e+i))
      have hSlt (k) (hk : k ∈ S) : k < 2^(e+i) :=
        Finset.mem_range.mp (image_cell_lt (fun y hy => (hP y hy).1) _ hk)
      have hSQ : S ⊆ descend Q e i := fun k hk => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hSlt k hk), ?_⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        rw [cellOf_div (by omega) (hP y hy).1.1, Nat.add_sub_cancel]
        exact hin y hy
      have hgoodS := hXU v hv (S.filter fun k => times f X ∈ E k)
        ((Finset.filter_subset _ _).trans hSQ) fun k hk => by
          obtain ⟨hk, hkE⟩ := Finset.mem_filter.mp hk
          have hlt := hSlt k hk
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨⟨h0, h1⟩, hk⟩ := hP y hy
          exact ⟨hlt, hE3 _ hlt _ hkE, _, cellOf_mem h0, hk⟩
      have hbadS := hXZ S hSlt
      rw [nodes_cellOf _ _ (fun y hy => (hP y hy).1.1)] at hbadS
      have hsplit : (S.card:ℝ) = ((S.filter fun k => times f X ∈ E k).card:ℝ) +
          ((S.filter fun k => times f X ∉ E k).card:ℝ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S)
          (fun k => times f X ∈ E k)).symm
      have habove : ∑ l ∈ Finset.range e, ((P.image (cellOf l)).card:ℝ) ≤ 5*K := by
        refine (Finset.sum_le_sum fun l hl => above_base hQ (fun y hy => (hP y hy).1.1) hin
          (Finset.mem_range.mp hl).le).trans ((above_sum hK.le e).trans ?_)
        linarith
      have hsum : ((∑ l ∈ Finset.range (e+i+1), (P.image (cellOf l)).card : ℕ):ℝ) ≤
          5*K + (∑ j ∈ Finset.range i, ((P.image (cellOf (e+j))).card:ℝ)) + S.card := by
        rw [Finset.sum_range_succ, Finset.sum_range_add]
        push_cast
        gcongr
      have hpast : 0 ≤ ∑ j ∈ Finset.range i, ((P.image (cellOf (e+j))).card:ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h5 := hU0 X
      have h6 := hZ0 X
      change (S.card:ℝ) ≤ 2*(U X+Z X+K) +
        1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (e+j))).card:ℝ)
      linarith
  choose! F hF using hG
  refine ⟨fun i X => 2*∑ j ∈ Finset.range (i+1), (6/5:ℝ)^(i-j)*F j X, fun i hi => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (integrable_finsetSum _ fun j hj =>
      ((hF j (by have := Finset.mem_range.mp hj; omega)).1.const_mul _)).const_mul _
  · intro X
    have := Finset.sum_nonneg fun j (hj : j ∈ Finset.range (i+1)) =>
      mul_nonneg (by positivity : (0:ℝ) ≤ (6/5)^(i-j))
      ((hF j (by have := Finset.mem_range.mp hj; omega : j ≤ J)).2.1 X)
    linarith
  · rw [integral_const_mul, integral_finsetSum _ fun j hj =>
      ((hF j (by have := Finset.mem_range.mp hj; omega)).1.const_mul _)]
    simp_rw [integral_const_mul]
    have h1 : ∑ j ∈ Finset.range (i+1), (6/5:ℝ)^(i-j)*∫ X, F j X ∂iidLaw (densLaw f) n ≤
        (A+R+1)*K*∑ j ∈ Finset.range (i+1), (6/5:ℝ)^(i-j)*√((2:ℝ)^j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have h2 := (hF j (by have := Finset.mem_range.mp hj; omega)).2.2.1
      calc _ ≤ (6/5:ℝ)^(i-j)*((A+R+1)*(K*√((2:ℝ)^j))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left (geometric_past i) (by positivity : 0 ≤ (A+R+1)*K)
    linarith
  · have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, i ≤ J → ∀ v : ℝ → ℝ,
        HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → (∀ y ∈ P, cellOf e y ∈ Q) → ((P.image (cellOf (e+i))).card:ℝ) ≤
          2*F i X + 1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (e+j))).card:ℝ) := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i ≤ J
      · filter_upwards [(hF i hi).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hi h).elim
    filter_upwards [hall] with X hX v hv P hP hin i hi
    exact past_sum (V := fun i => ((P.image (cellOf (e+i))).card:ℝ)) (F := fun i => F i X) i
      (fun j hj => (hF j (by omega)).2.1 X) fun j hj => hX j (by omega) v hv P hP hin

end OracleCount.GridH1
