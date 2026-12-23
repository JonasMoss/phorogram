module

public import SharpCount.WindowTube
public import Mathlib.Algebra.Order.Chebyshev

/-! # Up-crossings and tube mass of one window (Lemma 2)

Section 3.2 of `oracle/notes/sharp-count-lean.md`. For every window there are two random variables
that do not depend on the partition. They bound the up-crossings and the tube mass of all fitted
curves at once, in terms of the energy of the curve on the window. The factor A is free. -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.Dyadic
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a b p x d l r : ℝ}

/-- One constant for a cell. It applies to curves of energy at most one, and to all curves if the
mean number of observations is at most two. -/
theorem cell_charge : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ (n : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 → ∀ p b : ℝ, 0 ≤ p → 0 < b → p+b ≤ 1 → b ≤ 1/2 →
    1 ≤ (n:ℝ)*b →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 2 ≤ K X) ∧
      (∀ k : ℕ, Integrable (fun X => K X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, K X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        ((n:ℝ)*b ≤ 2 ∨ HasEnergyOn (timeCurve f X B T) p (p+b) 1) →
        upsTime f X B (Ioc p (p+b)) ≤ √((n:ℝ)*b)*K X ∧
        ∀ a, 1/T ≤ a → tubeTime a T f X B (Ioc p (p+b)) ≤ √((n:ℝ)*b)*K X := by
  obtain ⟨M, hM, h⟩ := window_constant
  refine ⟨M, hM, fun f g hD n T hT hn p b hp hb hpb hh hnb => ?_⟩
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  obtain ⟨K, hK, h2, hmom, hc, ht⟩ := h f g hD n hn0 p b hp hb hpb hh hnb
  have hs : 1 ≤ √((n:ℝ)*b) := Real.one_le_sqrt.mpr hnb
  have hsq : √((n:ℝ)*b)^2 = n*b := Real.sq_sqrt (by positivity)
  refine ⟨K, hK, h2, hmom, ?_⟩
  filter_upwards [ht, hD.reg n, hD.positive n] with X hX hr hpos B hB hstop
  have hX' : ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc (1/√((n:ℝ)*b)) 1,
      tubeMass (1/√((n:ℝ)*b)) (windowJumps p b (times f X)) u d ≤ K X*d := fun u hu d hd => by
    have h3 : 0 ≤ d := le_trans (by positivity) hd.1
    linarith [hX u hu d hd]
  have hK0 : 0 ≤ K X := zero_le_two.trans (h2 X)
  constructor
  · rcases hstop with hlast | hu
    · exact (upsTime_le_count f X B _).trans ((hc hlast X).trans (le_mul_of_one_le_left hK0 hs))
    · exact upsTime_charge hD hr hpos hT hn hB hb hnb hu hX'
  · intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
    have haT : 1 ≤ T*a := by rwa [div_le_iff₀' hT] at ha
    have h3 := tubeTime_trivial hD ha0 T X B hp hb hpb
    have hTn : T^2/a*b = n*b/(T*a) := by rw [hn]; field_simp
    rcases hstop with hlast | hu
    · -- at most two observations in the mean
      refine h3.trans ?_
      rw [hTn, div_le_iff₀ (by positivity)]
      have h4 : √((n:ℝ)*b) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      calc (n:ℝ)*b = √((n:ℝ)*b)*√((n:ℝ)*b) := by rw [← sq, hsq]
        _ ≤ √((n:ℝ)*b)*K X := by gcongr; exact h4.trans (h2 X)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) haT
    · by_cases hab : a^2 ≤ T*b
      · exact tubeTime_charge hD hr hT hn hB hb hnb ha hab hu hX'
      · -- the tube is wider than the cell allows
        refine h3.trans ?_
        rw [hTn, div_le_iff₀ (by positivity)]
        have h4 : √((n:ℝ)*b) ≤ T*a := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [hn, mul_pow]
          nlinarith [mul_le_mul_of_nonneg_left (not_le.mp hab).le (sq_nonneg T)]
        calc (n:ℝ)*b = √((n:ℝ)*b)*√((n:ℝ)*b) := by rw [← sq, hsq]
          _ ≤ √((n:ℝ)*b)*(T*a) := by gcongr
          _ ≤ √((n:ℝ)*b)*(K X*(T*a)) := mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (by positivity) (one_le_two.trans (h2 X))) (by positivity)
          _ = _ := by ring

/-! ### Moments of the collected variable -/

/-- First and second moment of `treeSum`. -/
theorem treeSum_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ → ℕ → Ω → ℝ} {M : ℝ} (J : ℕ) (hK : ∀ j k, Measurable (K j k))
    (h0 : ∀ j k w, 0 ≤ K j k w)
    (h6 : ∀ j k, Integrable (fun w => K j k w ^ 6) P ∧ (∫ w, K j k w ^ 6 ∂P) ≤ M)
    (h3 : ∀ j k, Integrable (fun w => K j k w ^ 3) P ∧ (∫ w, K j k w ^ 3 ∂P) ≤ M) :
    let V := fun w => treeSum J fun j k => K j k w
    Measurable V ∧ Integrable V P ∧ (∫ w, V w ∂P) ≤ 10*M ∧
      Integrable (fun w => V w ^ 2) P ∧ (∫ w, V w ^ 2 ∂P) ≤ 100*M := by
  intro V
  have hM : 0 ≤ M := (integral_nonneg fun w => pow_nonneg (h0 0 0 w) 3).trans (h3 0 0).2
  have hVm : Measurable V := by unfold V treeSum; fun_prop
  -- an average over the tree, for the third and for the sixth power
  have key (q : ℕ) (hq : ∀ j k, Integrable (fun w => K j k w ^ q) P ∧ (∫ w, K j k w ^ q ∂P) ≤ M) :
      Integrable (fun w => ∑ j ∈ Finset.range (J+1),
        (9/10:ℝ)^j * ((∑ k ∈ Finset.range (2^j), K j k w ^ q) / 2^j)) P ∧
      (∫ w, ∑ j ∈ Finset.range (J+1),
        (9/10:ℝ)^j * ((∑ k ∈ Finset.range (2^j), K j k w ^ q) / 2^j) ∂P) ≤ 10*M := by
    have hi (j : ℕ) : Integrable (fun w => (9/10:ℝ)^j *
        ((∑ k ∈ Finset.range (2^j), K j k w ^ q) / 2^j)) P :=
      ((integrable_finsetSum _ fun k _ => (hq j k).1).div_const _).const_mul _
    refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
    rw [integral_finsetSum _ fun j _ => hi j]
    calc _ ≤ ∑ j ∈ Finset.range (J+1), (9/10:ℝ)^j*M := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [integral_const_mul, integral_div, integral_finsetSum _ fun k _ => (hq j k).1]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          calc _ ≤ ∑ _k ∈ Finset.range (2^j), M := Finset.sum_le_sum fun k _ => (hq j k).2
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact geom_nine _
  obtain ⟨i3, m3⟩ := key 3 h3
  obtain ⟨i6, m6⟩ := key 6 h6
  have hsq (w : Ω) : V w ^ 2 ≤ 10 * ∑ j ∈ Finset.range (J+1),
      (9/10:ℝ)^j * ((∑ k ∈ Finset.range (2^j), K j k w ^ 6) / 2^j) := by
    have h1 (j : ℕ) : ((∑ k ∈ Finset.range (2^j), K j k w ^ 3)/2^j)^2 ≤
        (∑ k ∈ Finset.range (2^j), K j k w ^ 6)/2^j := by
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (2^j)) (f := fun k => K j k w ^ 3)
      rw [Finset.card_range] at h2
      push_cast at h2
      simp only [← pow_mul] at h2
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0:ℝ) < 2^j by positivity]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (J+1)) (fun j => √((9/10:ℝ)^j))
      fun j => √((9/10:ℝ)^j) * ((∑ k ∈ Finset.range (2^j), K j k w ^ 3)/2^j)
    have h3 (j : ℕ) : √((9/10:ℝ)^j) * √((9/10:ℝ)^j) = (9/10:ℝ)^j :=
      Real.mul_self_sqrt (by positivity)
    simp only [← mul_assoc, h3, mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ (9/10:ℝ)^_ by positivity)] at h2
    refine h2.trans (mul_le_mul (geom_nine _) (Finset.sum_le_sum fun j _ => ?_)
      (Finset.sum_nonneg fun j _ => by positivity) (by norm_num))
    exact mul_le_mul_of_nonneg_left (h1 j) (by positivity)
  have hi2 : Integrable (fun w => V w ^ 2) P := (i6.const_mul 10).mono'
    (hVm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq w)
  refine ⟨hVm, i3, m3, hi2, (integral_mono hi2 (i6.const_mul 10) hsq).trans ?_⟩
  rw [integral_const_mul]; linarith

/-! ### The window -/

/-- Lemma 2 in probability time. One pair Q, V serves up-crossings and tubes of every width at
least 1/T, and every A. -/
theorem window_charge : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ (n : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 → ∀ p b : ℝ, 0 ≤ p → 0 < b → p+b ≤ 1 → b ≤ 1/2 →
    1 ≤ (n:ℝ)*b →
    ∃ Q V : (Fin n → ℝ) → ℝ, Measurable Q ∧ Measurable V ∧ (∀ X, 0 ≤ Q X ∧ 0 ≤ V X) ∧
      (∀ k ≤ 8, Integrable (fun X => Q X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, Q X ^ k ∂iidLaw (densLaw f) n) ≤ C) ∧
      Integrable V (iidLaw (densLaw f) n) ∧ (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C ∧
      Integrable (fun X => V X ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ X, V X ^ 2 ∂iidLaw (densLaw f) n) ≤ C ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ A E : ℝ, 1 ≤ A →
        HasEnergyOn (timeCurve f X B T) p (p+b) E →
        upsTime f X B (Ioc p (p+b)) ≤
          √((n:ℝ)*b)*((if E ≤ 1 then Q X else C*A*E) + V X/A^2) ∧
        ∀ a, 1/T ≤ a → tubeTime a T f X B (Ioc p (p+b)) ≤
          √((n:ℝ)*b)*((if E ≤ 1 then Q X else C*A*E) + V X/A^2) := by
  obtain ⟨M, hM, h⟩ := cell_charge
  let M' (k : ℕ) := M k + 2^k
  have hM' (k) : 0 ≤ M' k := add_nonneg (hM k) (by positivity)
  let C := 30 + 100*∑ k ∈ Finset.range 9, M' k
  have hsum (k : ℕ) (hk : k ≤ 8) : M' k ≤ ∑ k ∈ Finset.range 9, M' k :=
    Finset.single_le_sum (fun i _ => hM' i) (Finset.mem_range.mpr (by omega))
  have hS : 0 ≤ ∑ k ∈ Finset.range 9, M' k := Finset.sum_nonneg fun i _ => hM' i
  have hC : 30 ≤ C := by unfold C; linarith
  refine ⟨C, by linarith, fun f g hD n T hT hn p b hp hb hpb hh hnb => ?_⟩
  have := hD.prob
  let μ := iidLaw (densLaw f) n
  obtain ⟨J, hJ1, hJ2⟩ := covering_radius (show 0 < 1/((n:ℝ)*b) by positivity)
    ((div_le_one (by linarith)).mpr hnb)
  have hnb0 : 0 < (n:ℝ)*b := by linarith
  have hlen (j : ℕ) (hj : j ≤ J) : 1 ≤ (n:ℝ)*(b*width j) := by
    have h1 := hJ1.trans (width_anti.antitone hj)
    rw [div_le_iff₀' hnb0] at h1; linarith
  have hlast : (n:ℝ)*(b*width J) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hJ2 hnb0.le
    have h2 : (n:ℝ)*b*(2*(1/((n:ℝ)*b))) = 2 := by
      rw [mul_left_comm, mul_one_div_cancel hnb0.ne', mul_one]
    linarith
  have hroot (j : ℕ) : √((n:ℝ)*(b*width j)) = √((n:ℝ)*b)/√((2:ℝ)^j) := by
    rw [← Real.sqrt_div hnb0.le]; congr 1; unfold width; rw [one_div_pow]; ring
  have hw1 (j : ℕ) : width j ≤ 1 := by
    have := width_anti.antitone (Nat.zero_le j); simpa [width] using this
  have hK (j k : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      (∀ q : ℕ, Integrable (fun X => K X ^ q) μ ∧ (∫ X, K X ^ q ∂μ) ≤ M' q) ∧
      ∀ᵐ X ∂μ, ∀ B, FreePartition B → j ≤ J → k < 2^j →
        (j = J ∨ CalmCell (timeCurve f X B T) p b j k) →
        upsTime f X B (treeCell p b j k) ≤ √((n:ℝ)*b)/√((2:ℝ)^j)*K X ∧
        ∀ a, 1/T ≤ a → tubeTime a T f X B (treeCell p b j k) ≤ √((n:ℝ)*b)/√((2:ℝ)^j)*K X := by
    by_cases hjk : j ≤ J ∧ k < 2^j
    · obtain ⟨hj, hk⟩ := hjk
      have hr1 : left j k + width j ≤ 1 := by
        rw [← right_sub_left j k, add_sub_cancel]; exact right_le hk
      obtain ⟨K, h1, h2, h3, h4⟩ := h f g hD n T hT hn (p + b*left j k) (b*width j)
        (add_nonneg hp (mul_nonneg hb.le (left_nonneg j k))) (mul_pos hb (width_pos j))
        (by nlinarith) (by nlinarith [hw1 j]) (hlen j hj)
      refine ⟨K, h1, fun X => zero_le_two.trans (h2 X), fun q => ⟨(h3 q).1,
        (h3 q).2.trans (le_add_of_nonneg_right (by positivity))⟩, ?_⟩
      filter_upwards [h4] with X hX B hB _ _ hc
      rw [hroot] at hX
      exact hX B hB (hc.imp (fun h => by rw [h]; exact hlast) id)
    · refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, fun q => ⟨integrable_const _, ?_⟩,
        ae_of_all _ fun X B _ h1 h2 => (hjk ⟨h1, h2⟩).elim⟩
      rw [integral_const, probReal_univ, one_smul]
      have h1 : (0:ℝ)^q ≤ 2^q := pow_le_pow_left₀ le_rfl zero_le_two q
      exact h1.trans (le_add_of_nonneg_left (hM q))
  choose K kM k0 km kC using hK
  have hsm (q : ℕ) (hq : q ≤ 8) (j k : ℕ) : Integrable (fun X => K j k X ^ q) μ ∧
      (∫ X, K j k X ^ q ∂μ) ≤ ∑ k ∈ Finset.range 9, M' k :=
    ⟨(km j k q).1, (km j k q).2.trans (hsum q hq)⟩
  obtain ⟨v1, v2, v3, v4, v5⟩ := treeSum_moments (P := μ) J kM k0 (hsm 6 (by norm_num))
    (hsm 3 (by norm_num))
  refine ⟨K 0 0, fun X => treeSum J fun j k => K j k X, kM 0 0, v1,
    fun X => ⟨k0 0 0 X, treeSum_nonneg fun j k => k0 j k X⟩,
    fun k hk => ⟨(hsm k hk 0 0).1, (hsm k hk 0 0).2.trans (by unfold C; linarith)⟩, v2,
    v3.trans (by unfold C; linarith), v4, v5.trans (by unfold C; linarith), ?_⟩
  have hall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => kC j k
  filter_upwards [hall] with X hX B hB A E hA hE
  have hR := Real.sqrt_nonneg ((n:ℝ)*b)
  have hfin : √((n:ℝ)*b)*((if E ≤ 1 then K 0 0 X else 30*A*E) +
      (treeSum J fun j k => K j k X)/A^2) ≤
      √((n:ℝ)*b)*((if E ≤ 1 then K 0 0 X else C*A*E) + (treeSum J fun j k => K j k X)/A^2) := by
    gcongr
    split_ifs
    · exact le_rfl
    · have := hE.nonneg
      gcongr
  constructor
  · exact (tree_bound (upsTime_sub f X B) hb hE hR hA (fun j k => k0 j k X)
      fun j hj k hk hc => (hX j k B hB hj hk hc).1).trans hfin
  · intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
    exact (tree_bound (tubeTime_sub hD ha0 T X B) hb hE hR hA (fun j k => k0 j k X)
      fun j hj k hk hc => (hX j k B hB hj hk hc).2 a ha).trans hfin

/-! ### Time in units of 1/T -/

theorem cube_root_eq (hT : 0 < T) (hn : (n:ℝ) = T^3) : (n:ℝ)^(1/3:ℝ) = T := by
  rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num

theorem histTube_eq (hT : 0 < T) (hn : (n:ℝ) = T^3) (a : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ)
    (B : Bins) (l r : ℝ) :
    histTube a f X B l r = ∫ x in l..r, tri a (gap X B x/T) * (T*f x) := by
  rw [histTube, cube_root_eq hT hn]

/-- Lemma 2 with everything that the later lemmas use: eight moments of Q, two moments of V, and
one pair Q, V for up-crossings and for tubes of every width at least 1/T. The window has length b in
time TF. -/
theorem window_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 0 < T →
    (n:ℝ) = T^3 → ∀ s b : ℝ, 0 ≤ s → 1/T^2 ≤ b → b ≤ T/2 → s + b ≤ T →
    ∃ Q V : (Fin n → ℝ) → ℝ, Measurable Q ∧ Measurable V ∧ (∀ X, 0 ≤ Q X ∧ 0 ≤ V X) ∧
      (∀ k ≤ 8, Integrable (fun X => Q X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, Q X ^ k ∂iidLaw (densLaw f) n) ≤ C) ∧
      Integrable V (iidLaw (densLaw f) n) ∧ (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C ∧
      Integrable (fun X => V X ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ X, V X ^ 2 ∂iidLaw (densLaw f) n) ≤ C ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ A E : ℝ, 1 ≤ A →
        HasEnergyOn (timeCurve f X B T) (s/T) ((s+b)/T) E →
        (ups X B {x | T * prim f x ∈ Ioc s (s+b)} : ℝ) ≤
          T*√b*((if E ≤ 1 then Q X else C*A*E) + V X/A^2) ∧
        ∀ a l r, 1/T ≤ a → 0 ≤ l → l ≤ r → r ≤ 1 → s ≤ T*prim f l → T*prim f r ≤ s+b →
          T*histTube a f X B l r ≤ T*√b*((if E ≤ 1 then Q X else C*A*E) + V X/A^2) := by
  obtain ⟨C, hC, h⟩ := window_charge
  refine ⟨C, hC, fun f g hD n T hT hn s b hs hb hbT hsb => ?_⟩
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hnb : (n:ℝ)*(b/T) = T^2*b := by rw [hn]; field_simp
  have hroot : √((n:ℝ)*(b/T)) = T*√b := by
    rw [hnb, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]
  obtain ⟨Q, V, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h f g hD n T hT hn (s/T) (b/T)
    (by positivity) (by positivity) (by rw [← add_div, div_le_one hT]; exact hsb)
    (by rw [div_le_iff₀ hT]; linarith) (by rw [hnb]; rwa [div_le_iff₀' (by positivity)] at hb)
  refine ⟨Q, V, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  filter_upwards [h9] with X hX B hB A E hA hE
  rw [add_div] at hE
  obtain ⟨hu, ht⟩ := hX B hB A E hA hE
  rw [hroot] at hu ht
  constructor
  · have he : {x | T * prim f x ∈ Ioc s (s+b)} = prim f ⁻¹' Ioc (s/T) (s/T+b/T) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Ioc, ← add_div]
      rw [div_lt_iff₀' hT, le_div_iff₀' hT]
    rw [he]; exact hu
  · intro a l r ha hl hlr hr h10 h11
    rw [histTube_eq hT hn]
    refine (tube_integral_le hD (lt_of_lt_of_le (by positivity) ha) T X B hl hlr hr
      ?_ ?_).trans (ht a ha)
    · rwa [div_le_iff₀' hT]
    · rwa [← add_div, le_div_iff₀' hT]

/-- **Lemma 2, for up-crossings.** The window has probability b/T. -/
theorem window_ups : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ s b A : ℝ, 0 ≤ s → 1/T^2 ≤ b → b ≤ T/2 → s + b ≤ T → 1 ≤ A →
    ∃ Q V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Q X ∧ 0 ≤ V X) ∧
      Integrable (fun X => Q X ^ 4) (iidLaw (densLaw f) n) ∧
      (∫ X, Q X ^ 4 ∂iidLaw (densLaw f) n) ≤ C ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ E : ℝ,
        HasEnergyOn (timeCurve f X B T) (s/T) ((s+b)/T) E →
        (ups X B {x | T * prim f x ∈ Ioc s (s+b)} : ℝ) ≤
          T * √b * ((if E ≤ 1 then Q X else C * A * E) + V X / A^2) := by
  obtain ⟨C, hC, h⟩ := window_bounds
  refine ⟨C, by linarith, fun f g hD n T hT hn s b A hs hb hbT hsb hA => ?_⟩
  obtain ⟨Q, V, -, -, h3, h4, h5, h6, -, -, h9⟩ := h f g hD n T (by linarith) hn s b hs hb hbT hsb
  refine ⟨Q, V, h3, (h4 4 (by norm_num)).1, (h4 4 (by norm_num)).2, h5, h6, ?_⟩
  filter_upwards [h9] with X hX B hB E hE using (hX B hB A E hA hE).1

/-- **Lemma 2, for the tube mass** of an interval of positions inside the window. -/
theorem window_tube : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ s b A : ℝ, 0 ≤ s → 1/T^2 ≤ b → b ≤ T/2 → s + b ≤ T → 1 ≤ A →
    ∃ Q V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Q X ∧ 0 ≤ V X) ∧
      Integrable (fun X => Q X ^ 4) (iidLaw (densLaw f) n) ∧
      (∫ X, Q X ^ 4 ∂iidLaw (densLaw f) n) ≤ C ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ E : ℝ,
        HasEnergyOn (timeCurve f X B T) (s/T) ((s+b)/T) E → ∀ a l r : ℝ, 1/T ≤ a → 0 ≤ l → l ≤ r →
        r ≤ 1 → s ≤ T * prim f l → T * prim f r ≤ s+b →
        T * histTube a f X B l r ≤
          T * √b * ((if E ≤ 1 then Q X else C * A * E) + V X / A^2) := by
  obtain ⟨C, hC, h⟩ := window_bounds
  refine ⟨C, by linarith, fun f g hD n T hT hn s b A hs hb hbT hsb hA => ?_⟩
  obtain ⟨Q, V, -, -, h3, h4, h5, h6, -, -, h9⟩ := h f g hD n T (by linarith) hn s b hs hb hbT hsb
  refine ⟨Q, V, h3, (h4 4 (by norm_num)).1, (h4 4 (by norm_num)).2, h5, h6, ?_⟩
  filter_upwards [h9] with X hX B hB E hE using (hX B hB A E hA hE).2

end OracleCount.SharpCount
