module

public import TameBins.CriticalRow
public import TameBins.ProfileAssemblyLimit
import Mathlib.Tactic

/-!
# The Borel law at index 3/2, from the rows of cells

Section 6 of `oracle/notes/contents-critical.md`. All bins have their last observation in one of the
rows or in the complement, which meets few bins. Markov's inequality and `shares_law` give the law.
-/

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
namespace Law
open OracleCount OracleCount.SharpCount TameBins.Sparse.Ends Row

variable {n k : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {X : Fin n → ℝ} {B : Bins} {ι : Type*} {G : Finset ι}
  {S : ι → Set ℝ} {A η ε θ r w : ℝ} {K : ℕ}

theorem borel_sum : HasSum (fun k => borelMass (k + 1)) 1 := by
  simpa [borelMass_zero] using (hasSum_nat_add_iff' (f := borelMass) 1).mpr hasSum_borelMass

theorem lastCount_sum (h : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (S i) (S j)) :
    lastCount X B (⋃ i ∈ G, S i) k = ∑ i ∈ G, lastCount X B (S i) k := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [lastCount_empty]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, lastCount_union, Finset.sum_insert hi, ih fun a ha b hb =>
      h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)]
    refine disjoint_iUnion₂_right.2 fun j hj => h i (Finset.mem_insert_self _ _) j
      (Finset.mem_insert_of_mem hj) ?_
    rintro rfl; exact hi hj

/-- All bins, from disjoint sets and their complement. -/
theorem count_bound (hf : Density f) (hD : IsDomain f D) {a : ι → ℝ}
    (h : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (S i) (S j))
    (hS : ∀ i ∈ G, BoundD D f n (fun X B => |(lastCount X B (S i) k : ℝ) - w * a i|) (η * a i))
    (hr : MeetD D f n (⋃ i ∈ G, S i)ᶜ r) :
    BoundD D f n (fun X B => |(fitCount X B k : ℝ) - w * ∑ i ∈ G, a i|) (η * ∑ i ∈ G, a i + r) := by
  refine bound_mono (bound_add (bound_sum G hS) (bound_meets hf hD hr)) (fun X B => ?_)
    (by rw [Finset.mul_sum])
  have h1 := lastCount_close (X := X) (B := B) (k := k) (S := univ) (T := ⋃ i ∈ G, S i)
    (R := (⋃ i ∈ G, S i)ᶜ) (union_compl_self _).ge ((subset_univ _).trans subset_union_left)
  rw [← count_eq, lastCount_sum h] at h1
  have h2 : |((∑ i ∈ G, lastCount X B (S i) k : ℕ) : ℝ) - w * ∑ i ∈ G, a i| ≤
      ∑ i ∈ G, |(lastCount X B (S i) k : ℝ) - w * a i| := by
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  linarith [abs_sub_le (fitCount X B k : ℝ) ((∑ i ∈ G, lastCount X B (S i) k : ℕ) : ℝ)
    (w * ∑ i ∈ G, a i)]

/-- **One good sample.** -/
theorem good (hn : 0 < n) (hA : 0 < A) (hK : 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, borelMass (k + 1))
    (hθ : 2 * θ ≤ countC) (hθK : K * (4 * θ / countC) ≤ ε / 4)
    (h : ∀ k ∈ Finset.range (K + 1), ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      |(fitCount X B k : ℝ) - countC * mass₀ k * A| ≤ θ * A)
    {c : List ℕ} (hbest : ∀ τ : ℝ, 0 < τ → ∃ B, NearD D f X τ B ∧ occupied X B = c.length ∧
      ∀ k, 1 ≤ k → sizeCount X B k = c.count k) :
    ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε := by
  obtain ⟨τ, hτ, h1⟩ := Finite.common_tol _ h
  obtain ⟨B, hB, hocc, hsize⟩ := hbest τ hτ
  have h1 := h1 B hB
  have hO : 0 < occupied X B := by
    obtain ⟨e, he, h⟩ := hB.1.1.covers ⟨0, hn⟩
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, sampleMass_pos.2 ⟨_, h⟩⟩⟩
  have hκ := countC_pos
  have e0 : countC * mass₀ 0 = countC := by simp [mass₀]
  have e1 (k : ℕ) : countC * mass₀ (k + 1) / (countC * mass₀ 0) = borelMass (k + 1) := by
    rw [e0, mul_div_cancel_left₀ _ hκ.ne', mass₀, ite_eq_right k.succ_ne_zero]
  have h2 := Assembly.shares_law (W := fun k => countC * mass₀ k) (A := A) (δ := θ) (ε := ε)
    (K := K) hn hO hA (by simpa only [e0] using hκ) (fun k => by rw [e1]; exact borelMass_nonneg _)
    (by simpa only [e1] using borel_sum) (by simpa only [e1] using hK) (by simpa only [e0] using hθ)
    (by simpa only [e0] using hθK) (by simpa [fitCount] using h1 0 (by simp)) fun k hk => by
      simpa [fitCount] using h1 (k + 1) (by simpa using hk)
  simp only [e1, hocc] at h2
  refine le_of_eq_of_le (tsum_congr fun k => ?_) h2
  rw [hsize (k + 1) (by omega), share]

end Law

open Law Row TameBins.Sparse.Ends OracleCount OracleCount.SharpCount in
/-- **Theorem F2**, from the rows of cells and the range that matters. -/
theorem critical_of (h : RowGoal) (hr : RangeGoal) : CriticalLaw := by
  intro f D hf hl hD hi hni ε hε
  have hd := hf.density
  have hκ := countC_pos
  obtain ⟨G, hG, hr⟩ := hr f D hf hl hD hi hni
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, borelMass (k + 1) := 
    (Tendsto.eventually_const_le (by linarith : 1 - ε / 4 < 1) borel_sum.tendsto_sum_nat).exists
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ 2 * θ ≤ countC ∧ K * (4 * θ / countC) ≤ ε / 4 := by
    refine ⟨min (countC / 2) (ε * countC / (16 * (K + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (countC / 2) (ε * countC / (16 * (K + 1)))]
    · have h1 := min_le_right (countC / 2) (ε * countC / (16 * (K + 1)))
      set θ := min (countC / 2) (ε * countC / (16 * (K + 1)))
      have h0 : 0 < θ := by positivity
      rw [le_div_iff₀ (by positivity)] at h1
      rw [mul_div_assoc', div_le_iff₀ hκ]
      linarith
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun δ hδ => ?_⟩
  -- the order of choice is `η`, then `Λ`, then `a`, then `n`
  set η := δ * θ / (4 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  choose! Λ v h1 using fun (e : End) (he : e ∈ G) (k : ℕ) =>
    h f D hf hl hD e (3 / 2) (hG e he).1 (hG e he).2 η hη0 k
  obtain ⟨L, hL, hL1⟩ : ∃ L : ℝ, (∀ e ∈ G, ∀ k ∈ Finset.range (K + 1), Λ e k ≤ L) ∧ 1 ≤ L :=
    (((Finset.eventually_all G).2 fun e _ => (Finset.eventually_all _).2 fun k _ =>
      eventually_ge_atTop (Λ e k)).and (eventually_ge_atTop 1)).exists
  obtain ⟨a, hdis, hrow⟩ := (hr L hL1).exists
  obtain ⟨a', ha', haa⟩ : ∃ a' : ℝ, (∀ e ∈ G, ∀ k ∈ Finset.range (K + 1), v e k ≤ a') ∧ a < a' :=
    (((Finset.eventually_all G).2 fun e _ => (Finset.eventually_all _).2 fun k _ =>
      eventually_ge_atTop (v e k)).and (eventually_gt_atTop a)).exists
  obtain ⟨J, R, r1, r2, r3, r4⟩ := hrow a' haa
  let S (n : ℕ) (e : End) : Set ℝ := strip e a' (a' + J n e * step)
  let A (n : ℕ) : ℝ := ∑ e ∈ G, weightOf f n (S n e)
  have hAe (n : ℕ) : A n = (n : ℝ) ^ (2 / 3 : ℝ) * ∑ e ∈ G, ∫ x in S n e, rate f x := by
    simp only [A, weightOf, Finset.mul_sum]
  filter_upwards [eventually_gt_atTop 0, r2.eventually_gt_atTop 0, r3.bound hη0] with n hn h2 h3
  have := hd.prob_samples n
  have hA : 0 < A n := by
    rw [hAe]; exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) h2
  have hR : R n ≤ η * A n := by
    have h3 : ‖R n‖ ≤ η * ‖A n‖ := h3
    rw [Real.norm_of_nonneg hA.le] at h3
    exact (le_abs_self _).trans h3
  have hSd : ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (S n e) (S n e') := fun e he e' he' hne => by
    have h4 : ∀ e : End, S n e ⊆ e.arm a := fun e => image_mono fun u hu => haa.trans_le hu.1
    exact (hdis e he e' he' hne).mono (h4 e) (h4 e')
  let P (k : ℕ) : Set (Fin n → ℝ) := {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
    |(fitCount X B k : ℝ) - countC * mass₀ k * A n| ≤ θ * A n}
  have hP : ∀ k ∈ Finset.range (K + 1), samples f n (P k) ≤ ENNReal.ofReal (2 * η / θ) := by
    intro k hk
    have h5 := count_bound (k := k) (w := countC * mass₀ k) hd hD hSd (fun e he =>
      h1 e he k n (J n e) a' (ha' e he k hk) fun j hj => (hL e he k hk).trans (r1 n e he j hj))
      (r4 n)
    refine (bound_markov h5 (mul_pos hθ hA)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by positivity) hθ]
    have h6 : η * A n + R n ≤ 2 * η * A n := by linarith
    calc _ ≤ 2 * η * A n * θ := mul_le_mul_of_nonneg_right h6 hθ.le
      _ = _ := by ring
  have hsub : {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
      ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε)} ≤ᵐ[samples f n]
      (⋃ k ∈ Finset.range (K + 1), P k : Set (Fin n → ℝ)) := by
    filter_upwards [Finite.ae_links hd hD n] with X g1 g2
    by_contra g3
    have g3 : X ∉ (⋃ k ∈ Finset.range (K + 1), P k : Set (Fin n → ℝ)) := g3
    simp only [mem_iUnion, not_exists] at g3
    exact g2 ⟨g1.1, fun c hc => good hn hA hK hθ1 hθ2 (fun k hk => not_not.1 (g3 k hk)) (g1.2 c hc)⟩
  have hm := (measure_mono_ae hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum hP))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hm).trans_lt ?_
  have h7 : ((K + 1 : ℕ) : ℝ) * (2 * η / θ) = δ / 2 := by
    rw [hη]; push_cast; field_simp; norm_num
  rw [h7]; exact half_lt_self hδ

end TameBins.Profile.Tails
