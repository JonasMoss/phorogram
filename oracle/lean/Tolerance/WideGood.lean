module

public import Tolerance.WideWindow
import Mathlib.Tactic

/-! # Quiet cells of a small set, with the exponent 11/50

`good_cells_in` of `GridH1/VisitGood.lean` with `wide_node` in place of `node_factor`. -/

open MeasureTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
variable {d m : ℕ}

/-- Quiet cells of S₀ with a knot, for all curves of energy at most 2 D at once. -/
theorem wide_good {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J, ∀ (S₀ : Finset ℕ) (μ s : ℝ), 0 < μ →
    (S₀.card:ℝ) ≤ μ*2^(d+m) → 1 ≤ s →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw (densLaw f) n ≤ A*(s*(T*√((2:ℝ)^m)*μ^(11/50:ℝ))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ S ⊆ S₀,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietAt s n T (times f X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  obtain ⟨M, hM, hnode⟩ := wide_node
  refine ⟨450*(2+4*A₀+4*M), by positivity, ?_⟩
  intro n T d J hT hs f g hf D hD0 hDi hDm m hmJ S₀ μ s hμ hS₀ hs1
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hs0 : 0 < s := by linarith
  have hex (j : ℕ) (i : Fin (2^(d+j))) := fun hj : j ≤ m =>
    hnode hf n d m j i S₀ hn hj (hs.half j (hj.trans hmJ)) (hs.count m hmJ)
  choose! K hK using hex
  have hμβ : 0 < μ^(11/50:ℝ) := by positivity
  have hK0 (j) (hj : j ≤ m) (i X) : 0 ≤ K j i X :=
    (nodeShare_nonneg _ _ _ _ _).trans ((hK j i hj).1 X)
  obtain ⟨U, hU, hU0, hUm, hUs⟩ := leaf_sum_total (P := iidLaw (densLaw f) n) (T := T)
    (A := 2+4*A₀) (M := 4*M) (m := m+1) (B := fun j => 2^(d+j))
    (K := fun j i X => K j i X/μ^(11/50:ℝ)) (D := fun X => (2:ℝ)^d+2*(2*D X)) hT'.le
    (fun j hj i X => div_nonneg (hK0 j (by omega) i X) hμβ.le)
    (fun j hj i => by
      simp only [div_pow]; exact (hK j i (by omega)).2.1.div_const _)
    (fun j hj => by
      have hj' : j ≤ m := by omega
      have hp : (μ^(11/50:ℝ))^4 = μ^(22/25:ℝ) := by rw [← rpow_natCast, ← rpow_mul hμ.le]; norm_num
      simp only [div_pow, integral_div, hp]
      rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
      refine (Finset.sum_le_sum fun i _ => (hK j i hj').2.2.1).trans ?_
      rw [← Finset.mul_sum]
      have h1 := share_power (p := (22/25:ℝ)) (by norm_num) (by norm_num) hμ
        (fun i : Fin (2^(d+j)) => nodeShare d m j i S₀) (fun i => nodeShare_nonneg _ _ _ _ _)
        (nodeShare_sum j S₀ hS₀)
      refine (mul_le_mul_of_nonneg_left h1 hM).trans ?_
      push_cast
      rw [pow_add]
      calc _ = 2*M*(2^j*μ^(22/25:ℝ))*2^d := by ring
        _ ≤ 2*M*(2^j*μ^(22/25:ℝ))*(2*T) := mul_le_mul_of_nonneg_left hs.root (by positivity)
        _ = _ := by ring)
    (fun X => by have := hD0 X; positivity)
    ((integrable_const _).add ((hDi.const_mul 2).const_mul 2))
    (by
      rw [integral_add (integrable_const _) ((hDi.const_mul 2).const_mul 2), integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      nlinarith [hs.root])
    (by positivity)
  have hsm : 0 < √((2:ℝ)^m) := by positivity
  refine ⟨fun X => 45*s*√((2:ℝ)^m)*μ^(11/50:ℝ)/T*U X, hU.const_mul _, fun X => by
    have := hU0 X; positivity, ?_, ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ 45*s*√((2:ℝ)^m)*μ^(11/50:ℝ)/T*(10*(2+4*A₀+4*M)*T^2) :=
          mul_le_mul_of_nonneg_left hUm (by positivity)
      _ = _ := by field_simp; ring
  · have hae : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j : ℕ, ∀ i : Fin (2^(d+j)), j ≤ m →
        ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        volume.real ((⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k) ∩
          timeTubeSet (preState (1/√((n:ℝ)*width (d+j)))
            (windowJumps (left (d+j) i) (width (d+j)) (times f X))) u r) ≤ K j i X*r := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
      by_cases hj : j ≤ m
      · filter_upwards [(hK j i hj).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hj h).elim
    filter_upwards [hae, hf.reg n] with X hX hR v hv S hSS hS
    obtain ⟨t, htc, htp, hcov⟩ := energy_stopping hv d m
    have hsum := hUs X t fun j hj => htc j (by omega)
    let W (j : ℕ) (i : Fin (2^(d+j))) := S.filter fun k =>
      left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j)
    have hsub : S ⊆ (Finset.range (m+1)).biUnion fun j => (t j).biUnion (W j) := by
      intro k hk
      obtain ⟨hk1, _⟩ := hS k hk
      have hx : right (d+m) k ∈ Ioc (0:ℝ) 1 :=
        ⟨(left_nonneg _ _).trans_lt (left_lt_right _ _), right_le hk1⟩
      obtain ⟨j, hj, i, hi, hxi⟩ := hcov _ hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨hk, dyadic_inside hj rfl hxi⟩⟩⟩
    have hcard : (S.card:ℝ) ≤ ∑ j ∈ Finset.range (m+1), ∑ i ∈ t j, ((W j i).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
    have hleaf (j : ℕ) (hj : j ∈ Finset.range (m+1)) (i) (hi : i ∈ t j) :
        ((W j i).card:ℝ) ≤ 45*s*√((2:ℝ)^m)*μ^(11/50:ℝ)/T*(T/√((2:ℝ)^j)*(K j i X/μ^(11/50:ℝ))) := by
      have hj' : j ≤ m := Finset.mem_range_succ_iff.mp hj
      have hK1 := (hK j i hj').1 X
      have hK2 := hK0 j hj' i X
      have hsj : 0 < √((2:ℝ)^j) := by positivity
      have hWS : W j i ⊆ inNode d m j i S₀ := Finset.filter_subset_filter _ hSS
      have hwm := width_pos (d+m)
      have hwj := width_pos (d+j)
      have e : 45*s*√((2:ℝ)^m)*μ^(11/50:ℝ)/T*(T/√((2:ℝ)^j)*(K j i X/μ^(11/50:ℝ))) =
          45*s*K j i X*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by field_simp
      rw [e]
      rcases htp j hj' i hi with rfl | hen
      · have h1 : ((W j i).card:ℝ) ≤ (inNode d j j i S₀).card := by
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
          (K := K j i X) (v := v) (N := d+m) (S := W j i) hR.inj hwj hT' hs1 hs.cube
          (hs.count m hmJ) (width_anti.antitone (by omega)) hen hWS hK1 (hX j i hj')
          (fun k hk => by
            obtain ⟨hk1, h2, h3⟩ := Finset.mem_filter.mp hk
            obtain ⟨_, h4, h5⟩ := hS k hk1
            exact ⟨h2, h3, h4, h5⟩)
        rw [e2] at h1
        calc ((W j i).card:ℝ) =
              (W j i).card*(√((2:ℝ)^j)/√((2:ℝ)^m))*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    refine hcard.trans ((Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun i hi => hleaf j hj i hi).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

end OracleCount.Tolerance
