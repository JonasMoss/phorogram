import Greedy.BlockSharp
import Greedy.BlockCover

/-!
# The bound for a block with a steep line, with all hypotheses on numbers

`steep` puts `cover_place` and `far_count` into `sharp`. The mesh blocks that are not used are the few at
the ends of the block and those with a node far from all nominal midpoints.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck GreedyStarts

/-- Mesh blocks away from the ends, with all nodes close to nominal midpoints. -/
def usable (P Q d : ℝ) (N m D B : ℕ) (js : List ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun J => P + 1/N ≤ (J:ℝ)/N ∧ ((J:ℝ)+1)/N + 1/N ≤ Q ∧
    ∀ i ≤ m, site P (Q-P) (D*B) (SharpRisk.node N m J i - d/2) ∉ farSet D B js

/-- Different places at distance 1/N have different sites. -/
theorem site_inj {P w y y' : ℝ} {G : ℕ} (hw : 0 < w) (hy : P ≤ y) (h : w ≤ (y'-y)*G) : site P w G y < site P w G y' := by
  unfold site
  have h0 : 0 ≤ (y-P)/w*G := mul_nonneg (div_nonneg (sub_nonneg.mpr hy) hw.le) (Nat.cast_nonneg _)
  have h1 : (y-P)/w*G + 1 ≤ (y'-P)/w*G := by
    have : 1 ≤ (y'-y)*G/w := by rwa [le_div_iff₀ hw, one_mul]
    have e : (y'-P)/w*G = (y-P)/w*G + (y'-y)*G/w := by field_simp; ring
    linarith
  have h2 := Nat.floor_le h0
  exact Nat.lt_of_succ_le (Nat.le_floor (by push_cast; linarith))

/-- **Few half cells are spare.** -/
theorem spare_card {P Q d : ℝ} {N m D B : ℕ} {js : List ℕ} (hN : 0 < N) (hP : 0 ≤ P) (hPQ : P < Q) (hQ : Q ≤ 1)
    (hd0 : 0 ≤ d) (hd : d ≤ 1/N) (hs : (Q-P) ≤ 1/N*((D*B : ℕ):ℝ)) :
    ((spare P Q N (usable P Q d N m D B js)).card:ℝ) ≤ 9 + 2*((m+1)*(farSet D B js).card) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set ω : ℝ := 1/(2*N) with hω
  have hω0 : 0 < ω := by positivity
  have hNω : 1/(N:ℝ) = 2*ω := by rw [hω]; field_simp
  have hJω : ∀ J : ℕ, (J:ℝ)/N = J*(2*ω) := fun J => by rw [← hNω]; ring
  have hQ0 : 0 ≤ Q := hP.trans hPQ.le
  set I := cellsIn P Q ω with hI
  have hImem : ∀ i, i ∈ I → P ≤ i*ω ∧ i*ω ≤ Q := fun i hi => (cellsIn_mem hω0 hQ0).mp hi
  set I1 := I.filter fun i : ℕ => i*ω ≤ P+3*ω with hI1
  set I2 := I.filter fun i : ℕ => Q-4*ω ≤ i*ω with hI2
  let F : ℕ → Finset ℕ := fun i => (Finset.range N).filter fun J => P + 1/N ≤ (J:ℝ)/N ∧
    site P (Q-P) (D*B) (SharpRisk.node N m J i - d/2) ∈ farSet D B js
  set I3 := (Finset.range (m+1)).biUnion fun i => (F i).biUnion fun J => {2*J, 2*J+1} with hI3
  have hsub : spare P Q N (usable P Q d N m D B js) ⊆ (I1 ∪ I2) ∪ I3 := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi3, hi4⟩ := hImem i hi1
    have hdiv : 2*(i/2) ≤ i ∧ i ≤ 2*(i/2)+1 := by omega
    have hd1 : ((i/2:ℕ):ℝ)*2 ≤ i := by exact_mod_cast (by omega : i/2*2 ≤ i)
    have hd2 : (i:ℝ) ≤ ((i/2:ℕ):ℝ)*2+1 := by exact_mod_cast (by omega : i ≤ i/2*2+1)
    have hd1' := mul_le_mul_of_nonneg_right hd1 hω0.le
    have hd2' := mul_le_mul_of_nonneg_right hd2 hω0.le
    by_cases h1 : P + 1/N ≤ ((i/2:ℕ):ℝ)/N
    · by_cases h2 : (((i/2:ℕ):ℝ)+1)/N + 1/N ≤ Q
      · have hJN : i/2 < N := by
          have h3 : ((i/2:ℕ):ℝ)/N < 1 := by
            have : (((i/2:ℕ):ℝ)+1)/N = ((i/2:ℕ):ℝ)/N + 1/N := by ring
            have : 0 < 1/(N:ℝ) := by positivity
            linarith
          rw [div_lt_one hN'] at h3; exact_mod_cast h3
        have h4 : ¬∀ k ≤ m, site P (Q-P) (D*B) (SharpRisk.node N m (i/2) k - d/2) ∉ farSet D B js := by
          intro h4
          exact hi2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJN, h1, h2, h4⟩)
        push Not at h4
        obtain ⟨k, hk, hk2⟩ := h4
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range_succ_iff.mpr hk,
          Finset.mem_biUnion.mpr ⟨i/2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJN, h1, hk2⟩, ?_⟩⟩)
        rw [Finset.mem_insert, Finset.mem_singleton]; omega
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi1, ?_⟩))
        have e : (((i/2:ℕ):ℝ)+1)/N + 1/N = ((i/2:ℕ):ℝ)*(2*ω) + 2*(2*ω) := by rw [← hNω]; ring
        rw [e] at h2; linarith
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi1, ?_⟩))
      rw [hJω, hNω] at h1; linarith
  have c1 : (I1.card:ℝ) ≤ 4 := by
    have := grid_card hω0 (by linarith : P ≤ P+3*ω) I1 fun i hi =>
      ⟨(hImem i (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩
    rw [show (P+3*ω-P)/ω = 3 by field_simp; ring] at this
    linarith
  have c2 : (I2.card:ℝ) ≤ 5 := by
    have := grid_card hω0 (by linarith : Q-4*ω ≤ Q) I2 fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2, (hImem i (Finset.mem_filter.mp hi).1).2⟩
    rw [show (Q-(Q-4*ω))/ω = 4 by field_simp; ring] at this
    linarith
  have cF : ∀ i, (F i).card ≤ (farSet D B js).card := by
    intro i
    refine Finset.card_le_card_of_injOn (fun J => site P (Q-P) (D*B) (SharpRisk.node N m J i - d/2))
      (fun J hJ => (Finset.mem_filter.mp hJ).2.2) ?_
    have hlt : ∀ J J', J ∈ F i → J < J' → site P (Q-P) (D*B) (SharpRisk.node N m J i - d/2) <
        site P (Q-P) (D*B) (SharpRisk.node N m J' i - d/2) := by
      intro J J' hJ hJJ
      have h1 := (Finset.mem_filter.mp hJ).2.1
      refine site_inj (sub_pos.mpr hPQ) ?_ (hs.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
      · have : (J:ℝ)/N ≤ SharpRisk.node N m J i := by
          unfold SharpRisk.node; exact le_add_of_nonneg_right (by positivity)
        linarith
      · have h3 : ((J:ℝ)+1)*(1/N) ≤ J'*(1/N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJJ) (by positivity)
        unfold SharpRisk.node
        rw [show (J:ℝ)/N = J*(1/N) by ring, show (J':ℝ)/N = J'*(1/N) by ring]
        linarith
    intro J hJ J' hJ' he
    rcases lt_trichotomy J J' with h | h | h
    · exact ((hlt J J' hJ h).ne he).elim
    · exact h
    · exact ((hlt J' J hJ' h).ne he.symm).elim
  have c3 : I3.card ≤ (m+1)*((farSet D B js).card*2) := by
    refine (Finset.card_biUnion_le_card_mul _ _ ((farSet D B js).card*2) fun i _ => ?_).trans_eq (by rw [Finset.card_range])
    refine (Finset.card_biUnion_le_card_mul _ _ 2 fun J _ => Finset.card_le_two).trans ?_
    exact Nat.mul_le_mul_right 2 (cF i)
  have c3' : (I3.card:ℝ) ≤ (m+1)*((farSet D B js).card*2) := by exact_mod_cast c3
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le I1 I2) _))
  have h2 : ((spare P Q N (usable P Q d N m D B js)).card:ℝ) ≤ I1.card + I2.card + I3.card := by exact_mod_cast h1
  linarith

/-- **A block with a steep line**, in terms of the numbers. -/
theorem steep : ∃ A C C1 : ℝ, 0 < A ∧ 0 ≤ C ∧ 0 ≤ C1 ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ (n N m D B R : ℕ) (P Q v b d ε thr : ℝ)
    (js : List ℕ), 2 ≤ n → 0 < N → 0 < m → 1 ∈ js → 0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) →
    0 < b → 0 < d → (2+∫ x in (0:ℝ)..1, g x^2)*d ≤ 1/2 → 0 < ε → ε ≤ 1/3 → d ≤ ε*(1/((N:ℝ)*m)) → 1 ≤ n*v*(1/(2*N)) →
    1/(2*(N:ℝ)) ≤ Q-P → 3276800*thr ≤ b^2*(1/(2*N))^3 →
    2 ≤ D → 0 < B → (∀ j ∈ js, 0 < j ∧ j ≤ B) → 0 < R → R^3 ≤ (js.map oddPart).eraseDups.length →
    d ≤ 2*((Q-P)/B) → 16*((Q-P)/B) ≤ D*d → 1 ≤ n*v*((Q-P)/B) → 1638400*thr ≤ b^2*((Q-P)/B)*d^2 →
    ∃ Js : Finset ℕ, (∀ J ∈ Js, J < N ∧ P ≤ (J:ℝ)/N ∧ ((J:ℝ)+1)/N ≤ Q) ∧
    ∃ c : (Fin n → ℝ) → ℝ, Integrable c (iidLaw (densLaw f) n) ∧ (∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ c X) ∧
      n*∫ X, c X ∂iidLaw (densLaw f) n ≤
        ∑ J ∈ Js, ((1+ε)*(1+3*ε)*(∫ X, SharpRisk.blockOpt f X N m J ∂iidLaw (densLaw f) n) + meshMean A g n N m d ε J) +
        C*(1+(v/(n*b^2*(1/(2*N))^3))^4)*(n*b^2*(1/(2*N))^3+v)*
          (9 + 2*((m+1)*(3*(D:ℝ)^2*B/R)) + ((Q-P)*(2*N)+1)*√(√((m+1)*(C1*(v/(n*b^2*((Q-P)/B)*d^2))^16)))) ∧
      Covers f n P Q js (fun a β => b ≤ |β| ∧ |β| ≤ 4*b ∧ (∫ x in P..Q, (f x - lineAt a β x)^2) ≤ thr) c := by
  classical
  obtain ⟨A, C, hA, hC, HS⟩ := sharp
  obtain ⟨C1, hC1, HP⟩ := cover_place
  refine ⟨A, C, C1, hA, hC, hC1, fun f g hD n N m D B R P Q v b d ε thr js hn hN hm h1 hP hPQ hQ hv hb hd hd2 hε hε1 hdm
    hnv hωw hthr hD2 hB hjs hR hR3 hd3 hd4 hnv2 hthr2 => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hD' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*((Q-P)/B) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) (by positivity)
    linarith
  have hdN : d ≤ 1/N := by
    have e1 : 1/((N:ℝ)*m) ≤ 1/N := by apply one_div_le_one_div_of_le hN'; nlinarith
    calc d ≤ ε*(1/((N:ℝ)*m)) := hdm
      _ ≤ 1*(1/N) := mul_le_mul (by linarith) e1 (by positivity) (by norm_num)
      _ = _ := one_mul _
  have hspace : (Q-P) ≤ 1/N*((D*B : ℕ):ℝ) := by
    push_cast
    have h2 : 16*((Q-P)/B) ≤ D*(1/N) := hd4.trans (mul_le_mul_of_nonneg_left hdN hD'.le)
    have h3 : (Q-P)/B ≤ D*(1/N) := by have : 0 < (Q-P)/B := by positivity
                                      linarith
    rw [div_le_iff₀ hB'] at h3; linarith
  set Js := usable P Q d N m D B js with hJs
  have hmem : ∀ J ∈ Js, J < N ∧ P + 1/N ≤ (J:ℝ)/N ∧ ((J:ℝ)+1)/N + 1/N ≤ Q ∧
      ∀ i ≤ m, site P (Q-P) (D*B) (SharpRisk.node N m J i - d/2) ∉ farSet D B js := fun J hJ => by
    obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hJ
    exact ⟨Finset.mem_range.mp k1, k2⟩
  have hN1 : 0 < 1/(N:ℝ) := by positivity
  refine ⟨Js, fun J hJ => ⟨(hmem J hJ).1, by linarith [(hmem J hJ).2.1], by linarith [(hmem J hJ).2.2.1]⟩, ?_⟩
  obtain ⟨c, c1, c2, c3, c4⟩ := HS f g hD n N m P Q v b d ε (C1*(v/(n*b^2*((Q-P)/B)*d^2))^16) thr js Js hn hN hm h1 hP hPQ hQ
    hv hb hd.le hd2 hε hε1 hdm hnv hωw hthr (by positivity) (fun J hJ => ⟨(hmem J hJ).1, (hmem J hJ).2.1, (hmem J hJ).2.2.1⟩)
    fun J hJ i hi => by
      obtain ⟨-, k2, k3, k4⟩ := hmem J hJ
      have e0 : (J:ℝ)/N ≤ SharpRisk.node N m J i := by
        unfold SharpRisk.node; exact le_add_of_nonneg_right (by positivity)
      have e1 : SharpRisk.node N m J i ≤ ((J:ℝ)+1)/N := by
        rw [← SharpRisk.node_end N J hm]; unfold SharpRisk.node
        have : (i:ℝ) ≤ m := by exact_mod_cast hi
        gcongr
      obtain ⟨Bad, h2, h3⟩ := HP f g hD n hn P Q v b d (SharpRisk.node N m J i - d/2) D B js hP hPQ hQ hv hb hd hD2 hB hjs
        hd3 hd4 hnv2 (by linarith) (by linarith) (k4 i hi)
      exact ⟨Bad, h2, fun X hX a β hβ hdr pick hp => h3 X hX a β hβ (le_trans (by linarith) hthr2) pick hp⟩
  refine ⟨c, c1, c2, c3.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _), c4⟩
  have h4 := spare_card (m := m) (js := js) hN hP hPQ hQ hd.le hdN hspace
  have h5 := far_count (js := js) hD2 hB hjs hR hR3
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2*((m:ℝ)+1))
  refine add_le_add (by linarith) (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h7 := grid_card (by positivity : 0 < 1/(2*(N:ℝ))) hPQ.le (cellsIn P Q (1/(2*N))) fun i hi =>
    (cellsIn_mem (by positivity) (hP.trans hPQ.le)).mp hi
  rwa [div_div_eq_mul_div, div_one] at h7

end GreedyBlock
