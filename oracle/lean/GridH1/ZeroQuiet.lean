module

public import GridH1.ZeroGood

/-! # Quiet cells with a knot, inside a block

The bound of `good_cells_in` with K in place of n^(1/3). The base cells have any depth e, and only
base cells of the block Q are used. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {β : ℝ}

/-- Quiet cells of S₀ with a knot, for all curves of energy at most 2 D at once. -/
theorem good_block {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hβ : 0 < β) (hβ' : β < 1/6) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T K : ℝ) (d m : ℕ), 0 < T → (n:ℝ) = T^3 → 0 < K → width d ≤ 1/2 →
    1 ≤ (n:ℝ)*width (d+m) → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*K → ∀ (Q S₀ : Finset ℕ) (μ s : ℝ), (Q.card:ℝ) ≤ K →
    (∀ k ∈ S₀, k/2^m ∈ Q) → 0 < μ → (S₀.card:ℝ) ≤ μ*(K*2^m) → 1 ≤ s →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw (densLaw f) n ≤ A*(s*(K*√((2:ℝ)^m)*μ^β)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ S ⊆ S₀,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietAt s n T (times f X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  obtain ⟨M, hM, hnode⟩ := node_factor hβ.le hβ'
  refine ⟨450*(1+4*A₀+2*M), by positivity, ?_⟩
  intro n T K d m hT' hcube hK' hhalf hcount f g hf D hD0 hDi hDm Q S₀ μ s hQ hSQ hμ hS₀ hs1
  have := hf.prob
  have hn0 : (0:ℝ) < n := by rw [hcube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hs0 : 0 < s := by linarith
  have hex (j : ℕ) (i : Fin (2^(d+j))) := fun hj : j ≤ m =>
    hnode hf n d m j i S₀ hn hj ((width_anti.antitone (Nat.le_add_right d j)).trans hhalf) hcount
  choose! W hW using hex
  have hμβ : 0 < μ^β := by positivity
  have hW0 (j) (hj : j ≤ m) (i X) : 0 ≤ W j i X :=
    (nodeShare_nonneg _ _ _ _ _).trans ((hW j i hj).1 X)
  obtain ⟨U, hU, hU0, hUm, hUs⟩ := leaf_sum_total (P := iidLaw (densLaw f) n) (T := K)
    (A := 1+4*A₀) (M := 2*M) (m := m+1) (B := fun j => 2^(d+j))
    (K := fun j i X => W j i X/μ^β) (D := fun X => K+2*(2*D X)) hK'.le
    (fun j hj i X => div_nonneg (hW0 j (by omega) i X) hμβ.le)
    (fun j hj i => by
      simp only [div_pow]; exact (hW j i (by omega)).2.1.div_const _)
    (fun j hj => by
      have hj' : j ≤ m := by omega
      have hp : (μ^β)^4 = μ^(4*β) := by rw [← rpow_natCast, ← rpow_mul hμ.le]; ring_nf
      simp only [div_pow, integral_div, hp]
      rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
      refine (Finset.sum_le_sum fun i _ => (hW j i hj').2.2.1).trans ?_
      rw [← Finset.mul_sum]
      have h1 := share_power_few (p := 4*β) (M := K*2^j) (by positivity) (by linarith) hμ
        (fun i : Fin (2^(d+j)) => nodeShare d m j i S₀) (fun i => nodeShare_nonneg _ _ _ _ _)
        (block_shares hS₀ j) (by
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_))
            (block_nodes (e := d) hQ hSQ hj')
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra he
          rw [Finset.not_nonempty_iff_eq_empty] at he
          exact (Finset.mem_filter.mp hi).2 (by simp [nodeShare, he]))
      refine (mul_le_mul_of_nonneg_left h1 hM).trans (le_of_eq ?_)
      ring)
    (fun X => by have := hD0 X; positivity)
    ((integrable_const _).add ((hDi.const_mul 2).const_mul 2))
    (by
      rw [integral_add (integrable_const _) ((hDi.const_mul 2).const_mul 2), integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      linarith)
    (by positivity)
  have hsm : 0 < √((2:ℝ)^m) := by positivity
  refine ⟨fun X => 45*s*√((2:ℝ)^m)*μ^β/K*U X, hU.const_mul _, fun X => by
    have := hU0 X; positivity, ?_, ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ 45*s*√((2:ℝ)^m)*μ^β/K*(10*(1+4*A₀+2*M)*K^2) :=
          mul_le_mul_of_nonneg_left hUm (by positivity)
      _ = _ := by field_simp; ring
  · have hae : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j : ℕ, ∀ i : Fin (2^(d+j)), j ≤ m →
        ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        volume.real ((⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k) ∩
          timeTubeSet (preState (1/√((n:ℝ)*width (d+j)))
            (windowJumps (left (d+j) i) (width (d+j)) (times f X))) u r) ≤ W j i X*r := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
      by_cases hj : j ≤ m
      · filter_upwards [(hW j i hj).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hj h).elim
    filter_upwards [hae, hf.reg n] with X hX hR v hv S hSS hS
    obtain ⟨t', htc', htp', hcov⟩ := energy_stopping_below hv d m
    let t (j : ℕ) : Finset (Fin (2^(d+j))) := (t' j).filter fun i => (inNode d m j i S₀).Nonempty
    have htc (j : ℕ) (hj : j ≤ m) : ((t j).card:ℝ) ≤ K+2*(2*D X) := by
      have h0 := hD0 X
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h1 := block_nodes (e := d) hQ hSQ hj
        have h2 : ((t 0).card:ℝ) ≤ (Finset.univ.filter fun i : Fin (2^(d+0)) =>
            (inNode d m 0 i S₀).Nonempty).card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        rw [pow_zero, mul_one] at h1
        linarith
      · have h1 := htc' j hj hj0.ne'
        have h2 : ((t j).card:ℝ) ≤ (t' j).card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        linarith
    have hsum := hUs X t fun j hj => htc j (by omega)
    let V (j : ℕ) (i : Fin (2^(d+j))) := S.filter fun k =>
      left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j)
    have hsub : S ⊆ (Finset.range (m+1)).biUnion fun j => (t j).biUnion (V j) := by
      intro k hk
      obtain ⟨hk1, _⟩ := hS k hk
      have hx : right (d+m) k ∈ Ioc (0:ℝ) 1 :=
        ⟨(left_nonneg _ _).trans_lt (left_lt_right _ _), right_le hk1⟩
      obtain ⟨j, hj, i, hi, hxi⟩ := hcov _ hx
      have hin := dyadic_inside hj rfl hxi
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨hi, k, Finset.mem_filter.mpr ⟨hSS hk, hin⟩⟩,
          Finset.mem_filter.mpr ⟨hk, hin⟩⟩⟩
    have hcard : (S.card:ℝ) ≤ ∑ j ∈ Finset.range (m+1), ∑ i ∈ t j, ((V j i).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
    have hleaf (j : ℕ) (hj : j ∈ Finset.range (m+1)) (i) (hi : i ∈ t j) :
        ((V j i).card:ℝ) ≤ 45*s*√((2:ℝ)^m)*μ^β/K*(K/√((2:ℝ)^j)*(W j i X/μ^β)) := by
      have hj' : j ≤ m := Finset.mem_range_succ_iff.mp hj
      have hK1 := (hW j i hj').1 X
      have hK2 := hW0 j hj' i X
      have hsj : 0 < √((2:ℝ)^j) := by positivity
      have hWS : V j i ⊆ inNode d m j i S₀ := Finset.filter_subset_filter _ hSS
      have hwm := width_pos (d+m)
      have hwj := width_pos (d+j)
      have e : 45*s*√((2:ℝ)^m)*μ^β/K*(K/√((2:ℝ)^j)*(W j i X/μ^β)) =
          45*s*W j i X*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by field_simp
      rw [e]
      rcases htp' j hj' i (Finset.mem_filter.mp hi).1 with rfl | hen
      · have h1 : ((V j i).card:ℝ) ≤ (inNode d j j i S₀).card := by
          exact_mod_cast Finset.card_le_card hWS
        rw [nodeShare, div_self hwj.ne', mul_one] at hK1
        rw [div_self hsj.ne', mul_one]
        nlinarith
      · have e2 : √(width (d+m)/width (d+j)) = √((2:ℝ)^j)/√((2:ℝ)^m) := by
          rw [← sqrt_div (by positivity)]
          congr 1
          rw [div_eq_div_iff hwj.ne' (by positivity)]
          unfold width
          rw [pow_add, pow_add, mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow]
          norm_num
        have h1 := leaf_good_in (w := times f X) (a := left (d+j) i) (b := width (d+j)) (T := T)
          (K := W j i X) (v := v) (N := d+m) (S := V j i) hR.inj hwj hT' hs1 hcube
          hcount (width_anti.antitone (by omega)) hen hWS hK1 (hX j i hj')
          (fun k hk => by
            obtain ⟨hk1, h2, h3⟩ := Finset.mem_filter.mp hk
            obtain ⟨_, h4, h5⟩ := hS k hk1
            exact ⟨h2, h3, h4, h5⟩)
        rw [e2] at h1
        calc ((V j i).card:ℝ) =
              (V j i).card*(√((2:ℝ)^j)/√((2:ℝ)^m))*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    refine hcard.trans ((Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun i hi => hleaf j hj i hi).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

end OracleCount.GridH1
