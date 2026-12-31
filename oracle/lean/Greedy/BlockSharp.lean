import Greedy.BlockSimple

/-!
# The envelope for one block with a steep line

The block of the greedy trees contains many blocks of a fixed mesh. A mesh block is good if all its nodes
have a greedy cut just below them. The good mesh blocks keep nearly the best mesh partition, and the
rest is filled with bins that are paid for by `charge` (`sharp`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

/-- The mean of the rounding error in a mesh block. -/
def meshMean (A : ℝ) (g : ℝ → ℝ) (n N m : ℕ) (d ε : ℝ) (J : ℕ) : ℝ :=
  2*(m*(2*n*d/N*(∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2) + 8*n*N*m/ε*((m+1)*
    (A*((2+∫ x in (0:ℝ)..1, g x^2)*d+1/n)/n)))) + m*((1+1/ε)*(2*N*m)/n)

/-- One mesh block, for all sets of allowed cuts. -/
theorem mesh_env : ∃ A : ℝ, 0 < A ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n N m : ℕ) (d ε : ℝ),
    2 ≤ n → 0 < N → 0 < m → 0 ≤ d → (2+∫ x in (0:ℝ)..1, g x^2)*d ≤ 1/2 → 0 < ε → ε ≤ 1/3 →
    d ≤ ε*(1/((N:ℝ)*m)) → ∀ J < N, ∃ E : (Fin n → ℝ) → ℝ, Integrable E (iidLaw (densLaw f) n) ∧
      n*∫ X, E X ∂iidLaw (densLaw f) n ≤
        (1+ε)*(1+3*ε)*(∫ X, SharpRisk.blockOpt f X N m J ∂iidLaw (densLaw f) n) + meshMean A g n N m d ε J ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ E X ∧ ∀ (S : Set (Cut (List.ofFn X))) (c : ℕ → Cut (List.ofFn X)),
        (∀ i ≤ m, c i ∈ S ∧ 0 ≤ (c i).x ∧ SharpRisk.node N m J i - d ≤ (c i).x ∧ (c i).x ≤ SharpRisk.node N m J i) →
        Piece f S (c 0) (c m) (E X) := by
  obtain ⟨A, hA, herr⟩ := SharpRisk.knot_err
  refine ⟨A, hA, fun f g hD n N m d ε hn hN hm hd hd2 hε hε1 hdm J hJ => ?_⟩
  have := hD.prob
  have hn0 : 0 < n := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hz : ∀ i ≤ m, SharpRisk.node N m J i ∈ Icc (0:ℝ) 1 := fun i hi =>
    ⟨SharpRisk.node_nonneg N m J i, SharpRisk.node_le_one hJ hm hi⟩
  choose! W hWi hWe hW using herr f g hD n hn d hd hd2
  set e := A*((2+∫ x in (0:ℝ)..1, g x^2)*d+1/n)/n with he
  set I : ℝ := ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2 with hI
  have hI0 : 0 ≤ I :=
    intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) hN'.le) fun x _ => sq_nonneg _
  have hb := SharpRisk.integrable_blockOpt (N := N) (m := m) hD hn0 hm hJ
  have hS : Integrable (fun X => ∑ i ∈ Finset.range (m+1), W (SharpRisk.node N m J i) X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => hWi _ (hz i (Finset.mem_range_succ_iff.mp hi))
  have hSe : (∫ X, ∑ i ∈ Finset.range (m+1), W (SharpRisk.node N m J i) X ∂iidLaw (densLaw f) n) ≤ (m+1)*e := by
    rw [integral_finsetSum _ fun i hi => hWi _ (hz i (Finset.mem_range_succ_iff.mp hi))]
    refine (Finset.sum_le_card_nsmul _ _ e fun i hi => hWe _ (hz i (Finset.mem_range_succ_iff.mp hi))).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  set k1 : ℝ := 2*(m*(2*n*d/N*I)) + m*((1+1/ε)*(2*N*m)/n) with hk1
  set k2 : ℝ := 2*(m*(8*n*N*m/ε)) with hk2
  have hk20 : 0 ≤ k2 := by positivity
  have hk10 : 0 ≤ k1 := by positivity
  have hform : ∀ X : Fin n → ℝ, (1+ε)*(1+3*ε)*SharpRisk.blockOpt f X N m J +
      meshErr g n N m d ε J (fun i => W (SharpRisk.node N m J i) X) =
      ((1+ε)*(1+3*ε)*SharpRisk.blockOpt f X N m J + k1) + k2*∑ i ∈ Finset.range (m+1), W (SharpRisk.node N m J i) X := by
    intro X; unfold meshErr; rw [hk1, hk2]; ring
  have j1 : Integrable (fun X => (1+ε)*(1+3*ε)*SharpRisk.blockOpt f X N m J + k1) (iidLaw (densLaw f) n) :=
    (hb.const_mul _).add (integrable_const _)
  have j2 : Integrable (fun X => k2*∑ i ∈ Finset.range (m+1), W (SharpRisk.node N m J i) X) (iidLaw (densLaw f) n) :=
    hS.const_mul _
  refine ⟨fun X => ((1+ε)*(1+3*ε)*SharpRisk.blockOpt f X N m J +
      meshErr g n N m d ε J (fun i => W (SharpRisk.node N m J i) X))/n, ?_, ?_, ?_⟩
  · simp_rw [hform]; exact (j1.add j2).div_const _
  · rw [integral_div, mul_div_cancel₀ _ hn'.ne']
    simp_rw [hform]
    rw [integral_add j1 j2, integral_add (hb.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left hSe hk20
    unfold meshMean
    rw [← hI, ← he]
    have e2 : 2*(m*(2*n*d/N*I + 8*n*N*m/ε*((m+1)*e))) + m*((1+1/ε)*(2*N*m)/n) = k1 + k2*((m+1)*e) := by
      rw [hk1, hk2]; ring
    rw [e2]; linarith
  · have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i ∈ Finset.range (m+1),
        ∀ s, 0 ≤ s → s ≤ SharpRisk.node N m J i → SharpRisk.node N m J i - s ≤ d →
          massErr f X s (SharpRisk.node N m J i) ^ 2 ≤ W (SharpRisk.node N m J i) X :=
      (Finset.eventually_all _).mpr fun i hi => hW _ (hz i (Finset.mem_range_succ_iff.mp hi))
    filter_upwards [hall, hD.reg n] with X hX hreg
    have hinj : Function.Injective X := fun i j hij => hreg.inj (by change prim f (X i) = prim f (X j); rw [hij])
    refine ⟨?_, fun S c hc => ?_⟩
    · have h1 := SharpRisk.blockOpt_nonneg f X N m J
      have h2 : 0 ≤ ∑ i ∈ Finset.range (m+1), W (SharpRisk.node N m J i) X := Finset.sum_nonneg fun i hi =>
        (sq_nonneg _).trans (hX i hi _ (hz i (Finset.mem_range_succ_iff.mp hi)).1 le_rfl (by simpa using hd))
      rw [hform]; positivity
    · exact mesh_piece hD hn0 hinj hN hm hJ hd hε hε1 hdm (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2.1)
        (fun i hi => (hc i hi).2.2) fun i hi => hX i (Finset.mem_range_succ_iff.mpr hi)

/-- The half cells of the mesh in the block that lie in no candidate mesh block. -/
def spare (P Q : ℝ) (N : ℕ) (Js : Finset ℕ) : Finset ℕ := (cellsIn P Q (1/(2*N))).filter fun i => i/2 ∉ Js

/-- **A block with a steep line.** -/
theorem sharp : ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n N m : ℕ) (P Q v b d ε δ thr : ℝ)
    (js : List ℕ) (Js : Finset ℕ), 2 ≤ n → 0 < N → 0 < m → 1 ∈ js → 0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) →
    0 < b → 0 ≤ d → (2+∫ x in (0:ℝ)..1, g x^2)*d ≤ 1/2 → 0 < ε → ε ≤ 1/3 → d ≤ ε*(1/((N:ℝ)*m)) → 1 ≤ n*v*(1/(2*N)) →
    1/(2*(N:ℝ)) ≤ Q-P → 3276800*thr ≤ b^2*(1/(2*N))^3 → 0 ≤ δ →
    (∀ J ∈ Js, J < N ∧ P + 1/N ≤ (J:ℝ)/N ∧ ((J:ℝ)+1)/N + 1/N ≤ Q) →
    (∀ J ∈ Js, ∀ i ≤ m, ∃ Bad : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Bad ≤ δ ∧ ∀ X ∉ Bad, ∀ a β : ℝ,
      b ≤ |β| → (∫ x in P..Q, (f x - lineAt a β x)^2) ≤ thr → ∀ pick : ℕ → Rule (List.ofFn X),
        (∀ j ∈ js, Greedy (lineAt a β) (pick j)) → ∃ j ∈ js, ∃ c ∈ treeOn (pick j) P Q j,
          |c.x - (SharpRisk.node N m J i - d/2)| ≤ d/2) →
    ∃ c : (Fin n → ℝ) → ℝ, Integrable c (iidLaw (densLaw f) n) ∧ (∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ c X) ∧
      n*∫ X, c X ∂iidLaw (densLaw f) n ≤
        ∑ J ∈ Js, ((1+ε)*(1+3*ε)*(∫ X, SharpRisk.blockOpt f X N m J ∂iidLaw (densLaw f) n) + meshMean A g n N m d ε J) +
        C*(1+(v/(n*b^2*(1/(2*N))^3))^4)*(n*b^2*(1/(2*N))^3+v)*
          ((spare P Q N Js).card + (cellsIn P Q (1/(2*N))).card*√(√((m+1)*δ))) ∧
      Covers f n P Q js (fun a β => b ≤ |β| ∧ |β| ≤ 4*b ∧ (∫ x in P..Q, (f x - lineAt a β x)^2) ≤ thr) c := by
  classical
  obtain ⟨A, hA, HE⟩ := mesh_env
  obtain ⟨C, hC, HC⟩ := charge
  refine ⟨A, C, hA, hC, fun f g hD n N m P Q v b d ε δ thr js Js hn hN hm h1 hP hPQ hQ hv hb hd hd2 hε hε1 hdm hnv hωw
    hthr hδ hJs hBad => ?_⟩
  have := hD.prob
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  set ω : ℝ := 1/(2*N) with hω
  have hω0 : 0 < ω := by positivity
  have hNω : 1/(N:ℝ) = 2*ω := by rw [hω]; field_simp
  have hdω : d ≤ 2/3*ω := by
    have e1 : 1/((N:ℝ)*m) ≤ 1/N := by
      apply one_div_le_one_div_of_le hN'; nlinarith
    calc d ≤ ε*(1/((N:ℝ)*m)) := hdm
      _ ≤ 1/3*(1/N) := mul_le_mul hε1 e1 (by positivity) (by norm_num)
      _ = _ := by rw [hNω]; ring
  have hQ0 : 0 ≤ Q := hP.trans hPQ.le
  set W := C*(1+(v/(n*b^2*ω^3))^4)*(n*b^2*ω^3+v) with hW
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hω0.le
    linarith
  have hW0 : 0 ≤ W := by positivity
  set I := cellsIn P Q ω with hI
  have hc : ∀ i : ℕ, ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      (∀ A : Set (Fin n → ℝ), n*∫ X in A, c X ∂iidLaw (densLaw f) n ≤ W*√(√((iidLaw (densLaw f) n).real A))) ∧
      (i ∈ I → ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a β : ℝ, b ≤ |β| → |β| ≤ 4*b →
        3276800*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*ω^3 →
        ∀ pick : Rule (List.ofFn X), Greedy (lineAt a β) pick →
        ∀ s t : Cut (List.ofFn X), P ≤ s.x → t.x ≤ Q → s.x + ω ≤ t.x → s.x ≤ i*ω → i*ω < s.x + ω →
          (∀ d ∈ treeOn pick P Q 1, ¬(s.x + ω < d.x ∧ d.x < t.x - ω)) → loss f s [] t ≤ c X) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨c, c1, c2, c3, c4⟩ := HC f g hD n hn P Q v b ω (i*ω) hP hPQ hQ hv hb hω0 hnv ((cellsIn_mem hω0 hQ0).mp hi)
      exact ⟨c, c1, c2, c3, fun _ => c4⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, fun A => by simp; positivity, fun h => (hi h).elim⟩
  choose c c1 c2 c3 c4 using hc
  have hE : ∀ J : ℕ, ∃ E : (Fin n → ℝ) → ℝ, J ∈ Js → Integrable E (iidLaw (densLaw f) n) ∧
      n*∫ X, E X ∂iidLaw (densLaw f) n ≤
        (1+ε)*(1+3*ε)*(∫ X, SharpRisk.blockOpt f X N m J ∂iidLaw (densLaw f) n) + meshMean A g n N m d ε J ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ E X ∧ ∀ (S : Set (Cut (List.ofFn X))) (c : ℕ → Cut (List.ofFn X)),
        (∀ i ≤ m, c i ∈ S ∧ 0 ≤ (c i).x ∧ SharpRisk.node N m J i - d ≤ (c i).x ∧ (c i).x ≤ SharpRisk.node N m J i) →
        Piece f S (c 0) (c m) (E X) := by
    intro J
    by_cases hJ : J ∈ Js
    · obtain ⟨E, h⟩ := HE f g hD n N m d ε hn hN hm hd hd2 hε hε1 hdm J (hJs J hJ).1
      exact ⟨E, fun _ => h⟩
    · exact ⟨0, fun h => (hJ h).elim⟩
  choose E hE using hE
  -- the bad event of a mesh block
  have hB : ∀ J : ℕ, ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧ (iidLaw (densLaw f) n).real B ≤ (m+1)*δ ∧
      (J ∈ Js → ∀ X ∉ B, ∀ i ≤ m, ∀ a β : ℝ,
      b ≤ |β| → (∫ x in P..Q, (f x - lineAt a β x)^2) ≤ thr → ∀ pick : ℕ → Rule (List.ofFn X),
        (∀ j ∈ js, Greedy (lineAt a β) (pick j)) → ∃ j ∈ js, ∃ c ∈ treeOn (pick j) P Q j,
          |c.x - (SharpRisk.node N m J i - d/2)| ≤ d/2) := by
    intro J
    by_cases hJ : J ∈ Js
    · choose! B b1 b2 using hBad J hJ
      refine ⟨toMeasurable (iidLaw (densLaw f) n) (⋃ i ∈ Finset.range (m+1), B i), measurableSet_toMeasurable _ _, ?_, fun _ X hX i hi => ?_⟩
      · rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ δ fun i hi => b1 i (Finset.mem_range_succ_iff.mp hi)).trans_eq ?_
        rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      · refine b2 i hi X fun h => hX (subset_toMeasurable _ _ ?_)
        simp only [mem_iUnion]
        exact ⟨i, Finset.mem_range_succ_iff.mpr hi, h⟩
    · exact ⟨∅, MeasurableSet.empty, by simp; positivity, fun h => (hJ h).elim⟩
  choose B b1 b2 b3 using hB
  have hci : ∀ i, Integrable ((B (i/2)).indicator (c i)) (iidLaw (densLaw f) n) := fun i => (c2 i).indicator (b1 _)
  have hcn : ∀ i X, 0 ≤ (B (i/2)).indicator (c i) X := fun i X => indicator_nonneg (fun X _ => c1 i X) X
  have s1 : Integrable (fun X => ∑ J ∈ Js, E J X) (iidLaw (densLaw f) n) := integrable_finsetSum _ fun J hJ => (hE J hJ).1
  have s2 : Integrable (fun X => ∑ i ∈ spare P Q N Js, c i X) (iidLaw (densLaw f) n) := integrable_finsetSum _ fun i _ => c2 i
  have s3 : Integrable (fun X => ∑ i ∈ I, (B (i/2)).indicator (c i) X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i _ => hci i
  have hEae : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ J ∈ Js, 0 ≤ E J X ∧ ∀ (S : Set (Cut (List.ofFn X))) (c : ℕ → Cut (List.ofFn X)),
        (∀ i ≤ m, c i ∈ S ∧ 0 ≤ (c i).x ∧ SharpRisk.node N m J i - d ≤ (c i).x ∧ (c i).x ≤ SharpRisk.node N m J i) →
        Piece f S (c 0) (c m) (E J X) := (Finset.eventually_all Js).mpr fun J hJ => (hE J hJ).2.2
  refine ⟨fun X => ∑ J ∈ Js, E J X + (∑ i ∈ spare P Q N Js, c i X + ∑ i ∈ I, (B (i/2)).indicator (c i) X),
    s1.add (s2.add s3), ?_, ?_, ?_⟩
  · filter_upwards [hEae] with X hX
    exact add_nonneg (Finset.sum_nonneg fun J hJ => (hX J hJ).1) (add_nonneg (Finset.sum_nonneg fun i _ => c1 i X)
      (Finset.sum_nonneg fun i _ => hcn i X))
  · have s23 : Integrable (fun X => ∑ i ∈ spare P Q N Js, c i X + ∑ i ∈ I, (B (i/2)).indicator (c i) X)
      (iidLaw (densLaw f) n) := s2.add s3
    rw [integral_add s1 s23, integral_add s2 s3, integral_finsetSum _ fun J hJ => (hE J hJ).1,
      integral_finsetSum _ fun i _ => c2 i, integral_finsetSum _ fun i _ => hci i, mul_add, mul_add]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun J hJ => (hE J hJ).2.1
    · rw [Finset.mul_sum, Finset.mul_sum, mul_add]
      refine add_le_add ?_ ?_
      · refine (Finset.sum_le_card_nsmul _ _ W fun i _ => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
        have := c3 i univ
        rwa [setIntegral_univ, probReal_univ, Real.sqrt_one, Real.sqrt_one, mul_one] at this
      · refine (Finset.sum_le_card_nsmul _ _ (W*√(√((m+1)*δ))) fun i _ => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
        rw [integral_indicator (b1 _)]
        refine (c3 i _).trans (mul_le_mul_of_nonneg_left ?_ hW0)
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (b2 _))
  · filter_upwards [hEae, (Finset.eventually_all I).mpr c4] with X hX hcX a β ⟨k1, k2, k3⟩ pick hp p q hpP hqQ S hS
    -- an allowed cut just below z, if there is one
    let near : ℝ → Cut (List.ofFn X) := fun z => if h : ∃ c ∈ S, z - d ≤ c.x ∧ c.x ≤ z then h.choose else cutAt _ z
    have hnear1 : ∀ z, z - d ≤ (near z).x ∧ (near z).x ≤ z := by
      intro z
      by_cases h : ∃ c ∈ S, z - d ≤ c.x ∧ c.x ≤ z
      · have e : near z = h.choose := dite_eq_left h
        rw [e]; exact h.choose_spec.2
      · have e : near z = cutAt _ z := dite_eq_right h
        rw [e]; exact ⟨by change z-d ≤ z; linarith, le_rfl⟩
    have hnear2 : ∀ z, (∃ c ∈ S, z - d ≤ c.x ∧ c.x ≤ z) → near z ∈ S := by
      intro z h
      have e : near z = h.choose := dite_eq_left h
      rw [e]; exact h.choose_spec.1
    have hnode0 : ∀ J : ℕ, SharpRisk.node N m J 0 = (J:ℝ)/N := fun J => SharpRisk.node_first N m J
    have hnodem : ∀ J : ℕ, SharpRisk.node N m J m = ((J:ℝ)+1)/N := fun J => SharpRisk.node_end N J hm
    set Gd := Js.filter fun J => X ∉ B J with hGd
    have hgood : ∀ J ∈ Gd, ∀ i ≤ m, near (SharpRisk.node N m J i) ∈ S := by
      intro J hJ i hi
      obtain ⟨hJ1, hJ2⟩ := Finset.mem_filter.mp hJ
      obtain ⟨j, hj, c, hc, hc2⟩ := b3 J hJ1 X hJ2 i hi a β k1 k3 pick hp
      have := abs_le.mp hc2
      exact hnear2 _ ⟨c, hS j hj hc, by linarith, by linarith⟩
    have hJω : ∀ J : ℕ, (J:ℝ)/N = J*(2*ω) := fun J => by rw [← hNω]; ring
    have h := select (f := f) (S := S) hD.cont (p := p) (q := q) hω0 (by rw [hpP, hqQ]; linarith) (Gd := Gd)
      (E := fun J => E J X) (ρ := fun J => near ((J:ℝ)/N)) (fun J hJ => (hX J (Finset.mem_filter.mp hJ).1).1)
      (fun J J' hJ => by
        have h2 := (hnear1 ((J:ℝ)/N)).2
        have h3 := (hnear1 ((J':ℝ)/N)).1
        have h4 : ((J:ℝ)+1)*(2*ω) ≤ J'*(2*ω) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)
        change (near ((J:ℝ)/N)).x + ω ≤ (near ((J':ℝ)/N)).x
        rw [hJω] at h2 h3 ⊢
        rw [hJω J'] at *
        linarith)
      (fun J hJ => by
        obtain ⟨hJ1, hJ2⟩ := Finset.mem_filter.mp hJ
        obtain ⟨l1, l2, l3⟩ := hJs J hJ1
        have e1 : (((J+1:ℕ):ℝ))/N = ((J:ℝ)+1)/N := by push_cast; rfl
        have g0 := hgood J hJ 0 (Nat.zero_le _)
        have gm := hgood J hJ m le_rfl
        rw [hnode0] at g0
        rw [hnodem] at gm
        have h2 := (hnear1 ((J:ℝ)/N)).1
        have h3 := (hnear1 (((J:ℝ)+1)/N)).2
        refine ⟨g0, ?_, ?_, ?_, ?_⟩
        · change near (((J+1:ℕ):ℝ)/N) ∈ S
          rw [e1]; exact gm
        · rw [hpP]; change P + ω ≤ (near ((J:ℝ)/N)).x; linarith
        · rw [hqQ]; change (near (((J+1:ℕ):ℝ)/N)).x + ω ≤ Q
          rw [e1]; linarith
        · have := (hX J hJ1).2 S (fun i => near (SharpRisk.node N m J i)) fun i hi =>
            ⟨hgood J hJ i hi, by
              have h4 := (hnear1 (SharpRisk.node N m J i)).1
              have h5 : (J:ℝ)/N ≤ SharpRisk.node N m J i := by
                unfold SharpRisk.node; exact le_add_of_nonneg_right (by positivity)
              linarith, hnear1 _⟩
          change Piece f S (near ((J:ℝ)/N)) (near (((J+1:ℕ):ℝ)/N)) (E J X)
          rw [e1, ← hnode0 J, ← hnodem J]; exact this)
      (I := I) (y := fun i => i*ω) (c := fun i => c i X) (fun i _ => c1 i X)
      (fun s t hs ht hst hfree => by
        rw [hpP] at hs; rw [hqQ] at ht
        obtain ⟨i, hi, i1, i2⟩ := first_cell hω0 hP hs ht hst
        refine (hcX i hi a β k1 k2 (le_trans (by linarith) hthr) (pick 1) (hp 1 h1) s t hs ht hst i1 i2
          fun d hd => hfree d (hS 1 h1 hd)).trans ?_
        exact Finset.single_le_sum (f := fun i => c i X) (fun i _ => c1 i X)
          (Finset.mem_filter.mpr ⟨hi, i1, by linarith⟩))
    refine h.mono (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun J hJ _ => (hX J hJ).1) ?_)
    -- the remaining places are spare, or in a mesh block with a bad event
    rw [← Finset.sum_filter_add_sum_filter_not (I.filter _) (fun i : ℕ => i/2 ∈ Js), add_comm]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => c1 i X
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi1).1, hi2⟩
    · have hle : ∀ i ∈ (I.filter fun i : ℕ => ¬∃ J ∈ Gd, (near ((J:ℝ)/N)).x ≤ i*ω ∧ i*ω < (near (((J+1:ℕ):ℝ)/N)).x).filter
          (fun i : ℕ => i/2 ∈ Js), c i X = (B (i/2)).indicator (c i) X := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi3, hi4⟩ := Finset.mem_filter.mp hi1
        rw [indicator_of_mem]
        by_contra hXB
        refine hi4 ⟨i/2, Finset.mem_filter.mpr ⟨hi2, hXB⟩, ?_, ?_⟩
        · refine (hnear1 _).2.trans ?_
          rw [hJω]
          have : ((i/2:ℕ):ℝ)*2 ≤ i := by exact_mod_cast Nat.div_mul_le_self i 2
          calc ((i/2:ℕ):ℝ)*(2*ω) = ((i/2:ℕ):ℝ)*2*ω := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this hω0.le
        · refine lt_of_lt_of_le ?_ (hnear1 _).1
          rw [hJω]
          have : (i:ℝ) + 1 ≤ ((i/2+1:ℕ):ℝ)*2 := by
            have : i + 1 ≤ (i/2+1)*2 := by omega
            exact_mod_cast this
          have := mul_le_mul_of_nonneg_right this hω0.le
          linarith
      refine (Finset.sum_congr rfl hle).le.trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hcn i X
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1

end GreedyBlock
