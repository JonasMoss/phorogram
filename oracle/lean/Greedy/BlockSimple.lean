import Greedy.BlockMesh
import Greedy.BlockPrice

/-!
# Envelopes for one block: simple cases

`Covers` says that c bounds the loss of the best partition of a block with cuts in the greedy trees, for
all lines that satisfy a condition and for all greedy rules. The block can stay whole (`whole`, `flat`), or
be cut into bins of the length ω at which bias and noise agree (`crude`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

/-- For almost every sample: for every line that satisfies Ok, all rules that are greedy against the line,
all cuts p and q at the ends of the block and all sets S that contain the greedy cuts, there is a partition
of the block with cuts in S and loss at most c(X). -/
def Covers (f : ℝ → ℝ) (n : ℕ) (P Q : ℝ) (js : List ℕ) (Ok : ℝ → ℝ → Prop) (c : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a β, Ok a β → ∀ pick : ℕ → Rule (List.ofFn X),
    (∀ j ∈ js, Greedy (lineAt a β) (pick j)) → ∀ p q : Cut (List.ofFn X), p.x = P → q.x = Q →
      ∀ S : Set (Cut (List.ofFn X)), (∀ j ∈ js, treeOn (pick j) P Q j ⊆ S) → Piece f S p q (c X)

/-- **One bin**, without a condition on the line. -/
theorem whole : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v : ℝ, ∀ js : List ℕ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 1 ≤ n*v*(Q-P) →
    ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      (∀ A, n*∫ X in A, c X ∂iidLaw (densLaw f) n ≤
        n*(Q-P)^2*(∫ x in P..Q, g x^2)*(iidLaw (densLaw f) n).real A + C*v*√((iidLaw (densLaw f) n).real A)) ∧
      Covers f n P Q js (fun _ _ => True) c := by
  obtain ⟨M, hM, HW⟩ := window_cuts
  refine ⟨2*√M, by positivity, fun f g hD n hn P Q v js hP hPQ hQ hv hnv => ?_⟩
  have := hD.prob
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*(Q-P) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hw.le
    linarith
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := HW f g hD n hn P Q hP hPQ.le hQ
  have hm : (n*(prim f Q - prim f P) + 1)^2 ≤ (2*(n*v*(Q-P)))^2 := by
    refine pow_le_pow_left₀ ?_ ?_ 2
    · have := mul_nonneg hn'.le (sub_nonneg.mpr (hD.mono hPQ.le))
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (prim_window hD hv le_rfl hPQ.le le_rfl) hn'.le
      linarith
  have hEK : ∫ X, K X ∂iidLaw (densLaw f) n ≤ M*(2*(n*v*(Q-P)))^2 :=
    k4.trans (mul_le_mul_of_nonneg_left hm (zero_le_one.trans hM))
  set E := ∫ x in P..Q, g x^2 with hE
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hPQ.le fun x _ => sq_nonneg _
  have i1 : Integrable (fun X => √(K X)/((n:ℝ)^2*(Q-P))) (iidLaw (densLaw f) n) := (sqrt_on k3 k2 univ).1.div_const _
  have i2 : Integrable (fun _ : Fin n → ℝ => (Q-P)^2*E) (iidLaw (densLaw f) n) := integrable_const _
  have i3 : Integrable (fun X => (Q-P)^2*E + √(K X)/((n:ℝ)^2*(Q-P))) (iidLaw (densLaw f) n) := i2.add i1
  refine ⟨fun X => (Q-P)^2*E + √(K X)/((n:ℝ)^2*(Q-P)), fun X => by positivity, i3, fun A => ?_, ?_⟩
  · obtain ⟨j1, j2⟩ := sqrt_on k3 k2 A
    rw [integral_add i2.integrableOn i1.integrableOn, integral_const, integral_div]
    simp only [measureReal_restrict_apply_univ, smul_eq_mul]
    have j3 : √((iidLaw (densLaw f) n).real A * ∫ X, K X ∂iidLaw (densLaw f) n) ≤
        √M*(2*(n*v*(Q-P)))*√((iidLaw (densLaw f) n).real A) := by
      calc _ ≤ √((iidLaw (densLaw f) n).real A * (M*(2*(n*v*(Q-P)))^2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEK measureReal_nonneg)
        _ = _ := by
            rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_mul (zero_le_one.trans hM),
              Real.sqrt_sq (by positivity)]; ring
    have j4 := div_le_div_of_nonneg_right (j2.trans j3) (by positivity : 0 ≤ (n:ℝ)^2*(Q-P))
    have j5 := mul_le_mul_of_nonneg_left j4 hn'.le
    have e : n*(√M*(2*(n*v*(Q-P)))*√((iidLaw (densLaw f) n).real A)/(n^2*(Q-P))) =
        2*√M*v*√((iidLaw (densLaw f) n).real A) := by field_simp
    rw [e] at j5
    rw [mul_add]; linarith
  · filter_upwards [k5] with X hX a β _ pick _ p q hp hq S _
    refine Piece.single (by rw [hp, hq]; exact hPQ) ?_
    rw [loss_nil hD.cont (by rw [hp, hq]; exact hPQ), hp, hq]
    refine add_le_add ?_ ?_
    · rw [← bias_same f hD.cont]; exact SharpRisk.bias_le_energy hD hPQ.le
    · have h1 := hX p q hp.ge (by rw [hp, hq]; exact hPQ.le) hq.le
      have h2 : (n*err f p q)^2 ≤ √(K X) := Real.le_sqrt_of_sq_le (by
        calc ((n*err f p q)^2)^2 = (n*err f p q)^4 := by ring
          _ ≤ _ := h1)
      have h3 : err f p q^2 ≤ √(K X)/n^2 := by rw [le_div_iff₀ (by positivity)]; linarith [mul_pow (n:ℝ) (err f p q) 2]
      calc err f p q^2/(Q-P) ≤ √(K X)/n^2/(Q-P) := div_le_div_of_nonneg_right h3 hw.le
        _ = _ := by rw [div_div]

/-- **A nearly flat line**: one bin costs little. -/
theorem flat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b : ℝ, ∀ js : List ℕ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 1 ≤ n*v*(Q-P) →
    ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      n*∫ X, c X ∂iidLaw (densLaw f) n ≤ 3*(n*b^2*(Q-P)^3) + C*v ∧
      Covers f n P Q js (fun a β => |β| ≤ 4*b ∧ 8*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*(Q-P)^3) c := by
  obtain ⟨C, hC, H⟩ := bin_env
  refine ⟨C, hC, fun f g hD n hn P Q v b js hP hPQ hQ hv hnv => ?_⟩
  have := hD.prob
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  obtain ⟨c, c1, c2, c3, c4⟩ := H f g hD n hn P Q v b (Q-P) P (Q-P) hP hQ hv hw le_rfl hnv ⟨le_rfl, hPQ.le⟩
  refine ⟨c, c1, c2, ?_, ?_⟩
  · have := c3 univ
    rw [setIntegral_univ, probReal_univ, Real.sqrt_one, mul_div_assoc, div_self hw.ne'] at this
    linarith
  · filter_upwards [c4] with X hX a β ⟨h1, h2⟩ pick _ p q hp hq S _
    exact Piece.single (by rw [hp, hq]; exact hPQ) (hX a β h1 (by linarith) p q hp.ge hq.le (by linarith)
      (by linarith) hp.le (by linarith))

/-- The indices of the multiples of ω in a block. -/
def cellsIn (P Q ω : ℝ) : Finset ℕ := (Finset.range (⌊Q/ω⌋₊+1)).filter fun i => P ≤ i*ω

theorem cellsIn_mem {P Q ω : ℝ} (hω : 0 < ω) (hQ : 0 ≤ Q) {i : ℕ} : i ∈ cellsIn P Q ω ↔ P ≤ i*ω ∧ i*ω ≤ Q := by
  unfold cellsIn
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg hQ hω.le), le_div_iff₀ hω]
  tauto

/-- The number of points of a grid in an interval. -/
theorem grid_card {P Q ω : ℝ} (hω : 0 < ω) (hPQ : P ≤ Q) (I : Finset ℕ) (h : ∀ i ∈ I, P ≤ i*ω ∧ i*ω ≤ Q) :
    (I.card:ℝ) ≤ (Q-P)/ω + 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have : 0 ≤ (Q-P)/ω := div_nonneg (sub_nonneg.mpr hPQ) hω.le
    simp; linarith
  have h1 : I ⊆ Finset.Icc (I.min' hne) (I.max' hne) := fun i hi =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Icc] at h2
  have h3 := h _ (Finset.min'_mem I hne)
  have h4 := h _ (Finset.max'_mem I hne)
  have h5 : I.min' hne ≤ I.max' hne := Finset.min'_le _ _ (Finset.max'_mem I hne)
  have h6 : (I.card:ℝ) ≤ (I.max' hne:ℝ) + 1 - I.min' hne := by
    have : (I.card:ℝ) ≤ ((I.max' hne + 1 - I.min' hne : ℕ):ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
  have h7 : ((I.max' hne:ℝ) - I.min' hne) ≤ (Q-P)/ω := by rw [le_div_iff₀ hω]; linarith
  linarith

/-- The first multiple of ω at or after s. -/
theorem first_cell {P Q ω s t : ℝ} (hω : 0 < ω) (hP : 0 ≤ P) (hs : P ≤ s) (ht : t ≤ Q) (hst : s+ω ≤ t) :
    ∃ i ∈ cellsIn P Q ω, s ≤ i*ω ∧ i*ω < s+ω := by
  have h0 : 0 ≤ s/ω := div_nonneg (hP.trans hs) hω.le
  have h1 : s ≤ (⌈s/ω⌉₊:ℝ)*ω := by have := Nat.le_ceil (s/ω); rwa [div_le_iff₀ hω] at this
  have h2 : (⌈s/ω⌉₊:ℝ)*ω < s+ω := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h0) hω
    rwa [add_mul, div_mul_cancel₀ _ hω.ne', one_mul] at this
  exact ⟨_, (cellsIn_mem hω (by linarith)).mpr ⟨hs.trans h1, by linarith⟩, h1, h2⟩

/-- **Bins of the length at which bias and noise agree.** -/
theorem crude : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b ω : ℝ, ∀ js : List ℕ,
    1 ∈ js → 0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 0 < b → 0 < ω → ω ≤ Q-P → 1 ≤ n*v*ω →
    n*b^2*ω^3 = v →
    ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      n*∫ X, c X ∂iidLaw (densLaw f) n ≤ C*v*((Q-P)/ω) ∧
      Covers f n P Q js (fun a β => b ≤ |β| ∧ |β| ≤ 4*b ∧
        3276800*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*ω^3) c := by
  obtain ⟨C, hC, H⟩ := charge
  refine ⟨8*C, by positivity, fun f g hD n hn P Q v b ω js h1 hP hPQ hQ hv hb hω hωw hnv he => ?_⟩
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv0 : 0 < v := by rw [← he]; positivity
  have hQ0 : 0 ≤ Q := hP.trans hPQ.le
  set I := cellsIn P Q ω with hI
  have hc : ∀ i : ℕ, ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      n*∫ X, c X ∂iidLaw (densLaw f) n ≤ 4*C*v ∧ (i ∈ I → ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a β : ℝ, b ≤ |β| → |β| ≤ 4*b →
        3276800*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*ω^3 →
        ∀ pick : Rule (List.ofFn X), Greedy (lineAt a β) pick →
        ∀ s t : Cut (List.ofFn X), P ≤ s.x → t.x ≤ Q → s.x + ω ≤ t.x → s.x ≤ i*ω → i*ω < s.x + ω →
          (∀ d ∈ treeOn pick P Q 1, ¬(s.x + ω < d.x ∧ d.x < t.x - ω)) → loss f s [] t ≤ c X) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨c, c1, c2, c3, c4⟩ := H f g hD n hn P Q v b ω (i*ω) hP hPQ hQ hv hb hω hnv ((cellsIn_mem hω hQ0).mp hi)
      refine ⟨c, c1, c2, ?_, fun _ => c4⟩
      have h3 := c3 univ
      rw [setIntegral_univ, probReal_univ, Real.sqrt_one, Real.sqrt_one, he, div_self hv0.ne'] at h3
      linarith
    · exact ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, by simp; positivity, fun h => (hi h).elim⟩
  choose c c1 c2 c3 c4 using hc
  refine ⟨fun X => ∑ i ∈ I, c i X, fun X => Finset.sum_nonneg fun i _ => c1 i X, integrable_finsetSum _ fun i _ => c2 i, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => c2 i, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => c3 i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h3 := grid_card hω hPQ.le I fun i hi => (cellsIn_mem hω hQ0).mp hi
    have h4 : 1 ≤ (Q-P)/ω := by rw [le_div_iff₀ hω]; linarith
    have := mul_le_mul_of_nonneg_right (h3.trans (by linarith : (Q-P)/ω+1 ≤ 2*((Q-P)/ω))) (by positivity : 0 ≤ 4*C*v)
    linarith
  · filter_upwards [(Finset.eventually_all I).mpr c4] with X hX a β ⟨k1, k2, k3⟩ pick hp p q hpP hqQ S hS
    classical
    have h := select (f := f) (S := S) hD.cont (p := p) (q := q) hω (by rw [hpP, hqQ]; linarith) (Gd := ∅) (E := fun _ => 0)
      (ρ := fun J => cutAt _ (J*ω)) (by simp) (fun J J' hJ => by
        change (J:ℝ)*ω+ω ≤ J'*ω
        have : ((J:ℝ)+1)*ω ≤ J'*ω := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hω.le
        linarith) (by simp) (I := I) (y := fun i => i*ω) (c := fun i => c i X) (fun i _ => c1 i X)
      (fun s t hs ht hst hfree => by
        rw [hpP] at hs; rw [hqQ] at ht
        obtain ⟨i, hi, i1, i2⟩ := first_cell hω hP hs ht hst
        refine (hX i hi a β k1 k2 k3 (pick 1) (hp 1 h1) s t hs ht hst i1 i2 fun d hd => hfree d (hS 1 h1 hd)).trans ?_
        exact Finset.single_le_sum (f := fun i => c i X) (fun i _ => c1 i X)
          (Finset.mem_filter.mpr ⟨hi, i1, by linarith⟩))
    refine h.mono ?_
    simp

end GreedyBlock
