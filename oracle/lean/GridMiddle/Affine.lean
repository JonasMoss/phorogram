module

public import GridMiddle.Occupation

/-! A simultaneous fixed-sample bound for lines anchored at an empirical
count with an integer slope in [0,2n]. The width D may also be chosen later. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

def gridLine (G i a b j : ℕ) : ℝ := a + b*((j:ℝ)/G - (i:ℝ)/G)

def lineSites {n : ℕ} (X : Fin n → ℝ) (G D i a b : ℕ) (h : ℝ) : Finset ℕ :=
  (Finset.Icc i (min G (i+D))).filter fun j => |(gridCum X G j:ℝ) - gridLine G i a b j| ≤ h

def LinesBounded {n : ℕ} (X : Fin n → ℝ) (G k : ℕ) (h C : ℝ) : Prop :=
  ∀ D ≤ G, ∀ i ≤ G, ∀ a ≤ n, ∀ b ≤ 2*n,
    (lineSites X G D i a b h).card ≤ k*hitBudget C n G D h

/-- Take the finite union before using a data-dependent line. -/
theorem finite_lines : ∃ M : ℝ, 1 ≤ M ∧ ∀ (n G : ℕ), 0 < n → ∀ (p : ℝ)
    (F : (ℕ × ℕ) × ℕ × ℕ → Set Batch), (∀ z, MeasurableSet (F z)) →
    (∀ z, (poissonSample uniformTime n).real (F z) ≤ p) →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw linearLaw n).real Eᶜ ≤ ((G:ℝ)+1)^2*(n+1)*(2*n+1)*(M*√n)*p ∧
      ∀ X ∈ E, ∀ D ≤ G, ∀ i ≤ G, ∀ a ≤ n, ∀ b ≤ 2*n, sampleTimes n X ∉ F ((D,i),a,b) := by
  obtain ⟨M,hM,hf⟩ := fixed_sample_failure
  refine ⟨M,hM,?_⟩
  intro n G hn p F hm hp
  let I := (Finset.range (G+1) ×ˢ Finset.range (G+1)) ×ˢ
    (Finset.range (n+1) ×ˢ Finset.range (2*n+1))
  let U := ⋃ z ∈ I, F z
  have hu : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet (fun z _ => hm z)
  refine ⟨(sampleTimes n ⁻¹' U)ᶜ,((measurable_sampleTimes n) hu).compl,?_,?_⟩
  · rw [compl_compl]
    refine (hf n hn U hu).trans ?_
    have ht : (poissonSample uniformTime n).real U ≤ ∑ _z ∈ I, p := by
      refine (measureReal_biUnion_finset_le I F).trans (Finset.sum_le_sum ?_)
      intro z _
      exact hp z
    have hm0 : 0 < M := by linarith
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ M*√n)).trans_eq ?_
    simp only [Finset.sum_const,nsmul_eq_mul,I,Finset.card_product,Finset.card_range]
    push_cast
    ring
  intro X hx D hd i hi a ha b hb
  have hz : ((D,i),a,b) ∈ I := by
    simp only [I,Finset.mem_product,Finset.mem_range]
    omega
  exact fun h => hx (mem_iUnion₂.mpr ⟨_,hz,h⟩)

theorem affine_event : ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧
    ∀ (n G k : ℕ) (h : ℝ), 0 < n → 0 < G → 0 < h →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw linearLaw n).real Eᶜ ≤
        ((G:ℝ)+1)^2*(n+1)*(2*n+1)*(M*√n)*(1/2:ℝ)^k ∧
      ∀ X ∈ E, (∀ i, X i ∈ Ioo (0:ℝ) 1) → LinesBounded X G k h C := by
  obtain ⟨C,hC,hp⟩ := poisson_occupation
  obtain ⟨M,hM,hf⟩ := finite_lines
  refine ⟨C,M,hC,hM,?_⟩
  intro n G k h hn hg hh
  let S (D i : ℕ) := Finset.Icc i (min G (i+D))
  let F (z : (ℕ × ℕ) × ℕ × ℕ) := {w : Batch |
    k*hitBudget C n G z.1.1 h < hitTotal (S z.1.1 z.1.2)
      (probe G h (gridLine G z.1.2 z.2.1 z.2.2)) w}
  have hm (z) : MeasurableSet (F z) := measurableSet_lt measurable_const
    (measurable_hitTotal fun j _ => measurable_probe G h _ j)
  have ht (z) : (poissonSample uniformTime n).real (F z) ≤ (1/2:ℝ)^k := by
    refine hp n G z.1.1 h hn hg hh (S z.1.1 z.1.2) ?_ ?_ _ k
    · intro j hj
      exact (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)
    · intro i hi j hj
      exact ((Finset.mem_Icc.mp hj).2.trans (min_le_right _ _)).trans
        (Nat.add_le_add_right (Finset.mem_Icc.mp hi).1 _)
  obtain ⟨E,hm',hp',he⟩ := hf n G hn _ F hm ht
  refine ⟨E,hm',hp',?_⟩
  intro X hx hX D hd i hi a ha b hb
  have hnot := he X hx D hd i hi a ha b hb
  have heq (j : ℕ) : countIn (gridCell G 0 j) (sampleTimes n X) = gridCum X G j := by
    simpa only [gridCum_zero hX G,zero_add] using gridCell_count hX G (Nat.zero_le j)
  apply le_of_not_gt
  intro hgt
  apply hnot
  simpa only [F,mem_ofPred_eq,hitTotal,S,probe,heq,lineSites] using hgt

def logBudget (n : ℕ) : ℕ := ⌈9*log n/log 2⌉₊

theorem polynomial_slack {M ε p : ℝ} {n G : ℕ} (hm : 0 < M) (hε : 0 < ε)
    (hn : 1 ≤ n) (hN : 24*M/ε ≤ n) (hs : G ≤ n^2) (hk : p ≤ 1/(n:ℝ)^9) :
    ((G:ℝ)+1)^2*(n+1)*(2*n+1)*(M*√n)*p ≤ ε := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hn1
  have hG : (G:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hs
  have hsqrt : √(n:ℝ) ≤ n := (sqrt_le_left hn0.le).mpr (le_self_pow₀ hn1 two_ne_zero)
  refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ((G:ℝ)+1)^2*(n+1)*(2*n+1)*(M*√n))).trans ?_
  calc _ ≤ (2*(n:ℝ)^2)^2*(2*n)*(3*n)*(M*n)*(1/(n:ℝ)^9) := by
         gcongr <;> linarith
       _ = 24*M/(n:ℝ)^2 := by field_simp; ring
       _ ≤ ε := by
         rw [div_le_iff₀ hε] at hN
         rw [div_le_iff₀ (by positivity)]
         linarith only [hN,mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n:ℝ)^2 from
           le_self_pow₀ hn1 two_ne_zero) hε.le]

/-- Polynomial union and exact sample conditioning cost one logarithm.
The event is simultaneous in the line parameters and window lengths. -/
theorem affine_high_prob : ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : ℕ, 0 < G → G ≤ n^2 → ∀ h : ℝ, 0 < h →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
      ∀ X ∈ E, (∀ i, X i ∈ Ioo (0:ℝ) 1) → LinesBounded X G (logBudget n) h C := by
  obtain ⟨C,M,hC,hM,he⟩ := affine_event
  refine ⟨C,hC,?_⟩
  intro ε hε
  have hm : 0 < M := by linarith
  filter_upwards [Filter.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (24*M/ε)] with n hn hN G hg hs h hh
  obtain ⟨E,hE,hp,hX⟩ := he n G (logBudget n) h hn hg hh
  refine ⟨E,hE,hp.trans ?_,hX⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hn1
  apply polynomial_slack hm hε hn hN hs
  have hle : 9*log n ≤ (logBudget n:ℝ)*log 2 :=
      (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  rw [div_pow,one_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  norm_num
  exact hle
end OracleCount.GridMiddle
