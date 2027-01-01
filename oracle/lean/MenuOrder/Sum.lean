import MenuOrder.Total
import MenuOrder.Random

/-! # All prices together cost a bounded amount -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {i j k R₀ : ℕ} {S : Finset ℕ}

theorem unit_ae (hD : Dens f f') (n : ℕ) : ∀ᵐ X ∂iidLaw (densLaw f) n, Unit X := by
  have hprob := hD.prob
  refine ae_all_iff.2 fun i => ?_
  have h1 : ∀ᵐ x ∂densLaw f, x ∈ Ico (0:ℝ) 1 := by
    have h2 := mass_eq hD one_pos (Nat.zero_le 1) le_rfl
    have h3 : (densLaw f).real (Ico (0:ℝ) 1) = 1 := by
      rw [densLaw_Ico hD le_rfl zero_le_one le_rfl, hD.prim_one, prim_zero, sub_zero]
    refine (mem_ae_iff_prob_eq_one measurableSet_Ico).2 ?_
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h3; exact h3
  exact (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h1

theorem opt_rul_bdd (hn : 0 < n) (hN : 0 < N) (f f' : ℝ → ℝ) (S : Finset ℕ) :
    ∃ K, ∀ X : Fin n → ℝ, |opt (rul f f' S X N) N| ≤ K := by
  have hc : ∀ X : Fin n → ℝ, |psum (ga f f' X N) N| ≤ (thk f')⁻¹ * (N/n * n) + |psum (al f f' N) N| := by
    intro X
    have h := ga_sub (f := f) (f' := f') hn X N (Nat.zero_le N)
    rw [psum_zero, psum_zero, sub_zero, sub_zero] at h
    have ht := thk_ge f'
    have h1 : cnt X N 0 N ≤ n := by
      unfold cnt
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
        indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) _).trans ?_
      simp
    have h2 := cnt_nonneg X N 0 N
    rw [h]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  set B := (thk f')⁻¹ * (N/n * n) + |psum (al f f' N) N| with hB
  refine ⟨|psum (fun l => al f f' N l ^ 2) N - psum (fun l => al f f' N l ^ 2) 0| + B^2 + 1 + ((N+2) + (N+2)),
    fun X => ?_⟩
  have h0 : 0 ≤ opt (rul f f' S X N) N := opt_nonneg (fun i j hij => by
    have := len_pos hij
    have := base_nonneg (al f f' N) (ga f f' X N) hij
    have := price_nonneg S X N i; have := price_nonneg S X N j
    unfold rul ruled pen; positivity) N
  rw [abs_of_nonneg h0]
  refine (opt_le_one _ hN).trans ?_
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have p (q : ℕ) : price S X N q ≤ N + 2 := by unfold price; split_ifs; exacts [le_rfl, by positivity]
  have h1 := p 0
  have h2 := p N
  have h3 : (psum (ga f f' X N) N)^2 ≤ B^2 := sq_le_sq' (abs_le.1 (hc X)).1 (abs_le.1 (hc X)).2
  have h4 : ((psum (ga f f' X N) N)^2 - (psum (al f f' N) N)^2)/(N:ℝ) ≤ B^2 := by
    rw [div_le_iff₀ (by positivity)]
    have := sq_nonneg (psum (al f f' N) N)
    nlinarith [sq_nonneg B]
  have h5 : 1/(N:ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hN'
  have h6 := le_abs_self (psum (fun l => al f f' N l ^ 2) N - psum (fun l => al f f' N l ^ 2) 0)
  unfold rul ruled pen base
  rw [psum_zero (ga f f' X N), psum_zero (al f f' N), Nat.cast_zero, sub_zero, sub_zero, sub_zero]
  linarith

theorem opt_rul_int (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (S : Finset ℕ) :
    Integrable (fun X => opt (rul f f' S X N) N) (iidLaw (densLaw f) n) := by
  have hprob := hD.prob
  obtain ⟨K, hK⟩ := opt_rul_bdd hn hN f f' S
  exact Integrable.of_bound (opt_rul_meas hn f f' S N).aestronglyMeasurable K (ae_of_all _ hK)

theorem levels_sum : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
    ((324:ℝ)^(max i j) * dec (max i j)) ≤ C := by
  obtain ⟨C, hC, h⟩ := dec_sum
  refine ⟨2*C, by positivity, fun M => ?_⟩
  let H (m : ℕ) : ℝ := 324^m * dec m
  have hH (m) : 0 ≤ H m := by have := dec_pos m; positivity
  have one : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (if j ≤ i then H i else 0) ≤ C := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (h M)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : ((Finset.range M).filter (· ≤ i)).card ≤ i+1 := by
      rw [← Finset.card_range (i+1)]
      exact Finset.card_le_card fun j hj => by simp at hj ⊢; omega
    have h2 : i + 1 ≤ 2^i := Nat.lt_two_pow_self
    have h3 : (((Finset.range M).filter (· ≤ i)).card : ℝ) ≤ 2^i := by exact_mod_cast h1.trans h2
    have hd := dec_pos i
    calc _ ≤ 2^i * H i := mul_le_mul_of_nonneg_right h3 (hH i)
      _ = 648^i * dec i := by simp only [H]; rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 4000^i * dec i := by gcongr; norm_num
  have two : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (if i ≤ j then H j else 0) ≤ C := by
    rw [Finset.sum_comm]; exact one
  calc _ ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((if j ≤ i then H i else 0) + (if i ≤ j then H j else 0)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        change H (max i j) ≤ _
        have := hH i; have := hH j
        rcases le_total i j with e | e
        · rw [max_eq_right e, ite_eq_left e]; split_ifs <;> linarith
        · rw [max_eq_left e, ite_eq_left e]; split_ifs <;> linarith
    _ ≤ 2*C := by simp only [Finset.sum_add_distrib]; linarith

/-- **All points and all levels.** -/
theorem gap_all : ∃ C : ℝ, 0 < C ∧ ∀ (f f' : ℝ → ℝ) (n N R₀ : ℕ), Fits f f' n N R₀ →
    ∀ S O : Finset ℕ, O ⊆ Finset.Ico 1 N → ∑ k ∈ O, ∫ X, gap f f' S N k X ∂iidLaw (densLaw f) n ≤ C := by
  obtain ⟨C, hC, hs⟩ := levels_sum
  refine ⟨10^6*C, by positivity, fun f f' n N R₀ h S O hO => ?_⟩
  have hprob := h.dens.prob
  have hP : (0:ℝ) < (N:ℝ)/n := by have := h.big; have := top_ge f'; linarith
  have int (k i j : ℕ) : Integrable (part f f' R₀ S N k i j) (iidLaw (densLaw f) n) := by
    by_cases hs : rad R₀ i ≤ k ∧ k + rad R₀ j ≤ N
    · have s : Spot f f' n N R₀ k i j := ⟨h.dens, h.n0, h.N0, h.odd, h.low, h.high, hs.1, hs.2⟩
      exact Integrable.of_bound (part_meas h.n0 _ _ _ _ _ _ _ _).aestronglyMeasurable _
        (ae_of_all _ fun X => by
          rw [Real.norm_of_nonneg (part_nonneg _ _ _ _ _ _ _ _ _)]; exact s.part_le h.out (by linarith [h.big, top_ge f']) S X)
    · have : part f f' R₀ S N k i j = fun _ : Fin n → ℝ => 0 := funext fun X => part_zero hs X
      rw [this]; exact integrable_zero _ _ _
  have one (k : ℕ) (hk : k ∈ O) : ∫ X, gap f f' S N k X ∂iidLaw (densLaw f) n ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∫ X, part f f' R₀ S N k i j X ∂iidLaw (densLaw f) n := by
    have ig : Integrable (gap f f' S N k) (iidLaw (densLaw f) n) :=
      (opt_rul_int h.dens h.n0 h.N0 _).sub (opt_rul_int h.dens h.n0 h.N0 _)
    have i2 : ∀ i ∈ Finset.range N, Integrable (fun X => ∑ j ∈ Finset.range N, part f f' R₀ S N k i j X)
      (iidLaw (densLaw f) n) := fun i _ => integrable_finsetSum _ fun j _ => int k i j
    have h2 := integral_mono_ae ig (integrable_finsetSum _ i2) ((unit_ae h.dens n).mono fun X hX =>
      gap_le (S := S) h.dens h.n0 h.N0 h.out hX (by have := h.odd; omega) h.low
        (Finset.mem_Ico.1 (hO hk)).2)
    rw [integral_finsetSum _ i2] at h2
    refine h2.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    exact integral_finsetSum _ fun j _ => int k i j
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_comm]
  have h3 : ∀ i ∈ Finset.range N, ∑ k ∈ O, ∑ j ∈ Finset.range N,
      ∫ X, part f f' R₀ S N k i j X ∂iidLaw (densLaw f) n ≤
      ∑ j ∈ Finset.range N, 10^6 * ((324:ℝ)^(max i j) * dec (max i j)) := fun i _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => part_all h S O hO i j
  refine (Finset.sum_le_sum h3).trans ?_
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs N) (by norm_num)

/-- **The rule costs a bounded amount.** -/
theorem rule_cost : ∃ C : ℝ, 0 < C ∧ ∀ (f f' : ℝ → ℝ) (n N R₀ : ℕ), Fits f f' n N R₀ →
    ∫ X, opt (rul f f' ∅ X N) N ∂iidLaw (densLaw f) n ≤
      ∫ X, opt (base (al f f' N) (ga f f' X N)) N ∂iidLaw (densLaw f) n + C := by
  obtain ⟨C, hC, hg⟩ := gap_all
  refine ⟨C + 2, by positivity, fun f f' n N R₀ h => ?_⟩
  have hprob := h.dens.prob
  have h1 := drop_all (Finset.Ico 1 N)
    (fun S => ∫ X, opt (rul f f' S X N) N ∂iidLaw (densLaw f) n) (C := C) fun S _ => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hg f f' n N R₀ h S _ (Finset.Subset.refl _))
      exact (integral_sub (opt_rul_int h.dens h.n0 h.N0 _) (opt_rul_int h.dens h.n0 h.N0 _)).symm
  -- without prices
  have ib : Integrable (fun X => opt (base (al f f' N) (ga f f' X N)) N) (iidLaw (densLaw f) n) := by
    have h2 : Measurable fun X : Fin n → ℝ => opt (base (al f f' N) (ga f f' X N)) N :=
      opt_measurable (fun i j => by
        have h1 := psum_ga_meas h.n0 f f' N i
        have h2 := psum_ga_meas h.n0 f f' N j
        unfold base; fun_prop) N
    refine (opt_rul_int h.dens h.n0 h.N0 (∅ : Finset ℕ)).mono' h2.aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (opt_nonneg (fun i j hij => base_nonneg _ _ hij) N)]
    refine opt_mono fun i j hij _ => ?_
    have := len_pos hij
    have := price_nonneg ∅ X N i; have := price_nonneg ∅ X N j
    have : 0 ≤ 1 * (1/((j:ℝ) - i)) := by positivity
    unfold rul ruled pen; linarith
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast h.N0
  have h2 : ∀ᵐ X ∂iidLaw (densLaw f) n, opt (rul f f' (Finset.Ico 1 N) X N) N ≤
      opt (base (al f f' N) (ga f f' X N)) N + 2 := (unit_ae h.dens n).mono fun X hX => by
    have e : opt (rul f f' (Finset.Ico 1 N) X N) N ≤ opt (pen 1 (al f f' N) (ga f f' X N)) N := by
      refine opt_mono fun i j hij hjN => ?_
      have pz (q : ℕ) (hq : q ≤ N) : price (Finset.Ico 1 N) X N q = 0 := by
        unfold price
        refine ite_eq_right ?_
        rintro ⟨⟨h1, -, p, hp⟩, h2⟩
        rw [Finset.mem_Ico, not_and_or, not_lt] at h2
        have : q = N := by omega
        subst this
        have := (hX p).2
        rw [gp_self h.N0] at hp
        exact absurd hp.1 (not_le.2 this)
      unfold rul ruled; rw [pz i (by omega), pz j hjN]; linarith
    have h3 := pen_price (al f f' N) (ga f f' X N) h.N0
    have h4 := var_al h.dens h.N0 h.out
    have h5 : 1/(N:ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hN'
    linarith
  have h3 := integral_mono_ae (opt_rul_int h.dens h.n0 h.N0 _) (ib.add (integrable_const (2:ℝ))) h2
  rw [integral_add' ib (integrable_const _)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

end OracleCount.MenuOrder
