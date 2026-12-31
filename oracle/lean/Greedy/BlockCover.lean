import Greedy.BlockTree
import Greedy.NominalStarts
import Greedy.NominalReal

/-!
# Nearly every place has a cut nearby

Take the greedy trees of a block for a list of starts js. Except at few places, given in advance, there is
a cut within d/2 of the place with high probability (`cover_place`). The number of exceptional places is
small if the starts have many odd parts (`far_count`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck GreedyStarts GreedyNominal

/-- The site of the auxiliary grid with G cells just below y. -/
def site (P w : ℝ) (G : ℕ) (y : ℝ) : ℕ := ⌊(y-P)/w*G⌋₊

/-- The sites that are far from all nominal midpoints. The band has at most B cells. -/
def farSet (D B : ℕ) (js : List ℕ) : Finset ℕ := (farSites D (D*B) (js.map (bandCount B))).toFinset

theorem far_count {D B Q : ℕ} {js : List ℕ} (hD : 2 ≤ D) (hB : 0 < B) (hjs : ∀ j ∈ js, 0 < j ∧ j ≤ B)
    (hQ : 0 < Q) (hq : Q^3 ≤ (js.map oddPart).eraseDups.length) :
    ((farSet D B js).card:ℝ) ≤ 3*(D:ℝ)^2*B/Q := by
  have h := coverage_starts (D := D) (G := D*B) (B := B) (Q := Q) (H := 1) (js := js) (by positivity) hD one_pos
    (by simp) hjs hQ hq
  have h1 : (farSet D B js).card ≤ (farSites D (D*B) (js.map (bandCount B))).length := List.toFinset_card_le _
  have h2 : ((Q*(farSites D (D*B) (js.map (bandCount B))).length : ℕ):ℝ) ≤ ((3*D*1*(D*B) : ℕ):ℝ) := by exact_mod_cast h
  push_cast at h2
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  have h3 : ((farSet D B js).card:ℝ) ≤ (farSites D (D*B) (js.map (bandCount B))).length := by exact_mod_cast h1
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) Q)
  nlinarith

/-- **A cut close to a given place.** -/
theorem cover_place : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b d y : ℝ,
    ∀ (D B : ℕ) (js : List ℕ), 0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 0 < b → 0 < d → 2 ≤ D → 0 < B →
    (∀ j ∈ js, 0 < j ∧ j ≤ B) → d ≤ 2*((Q-P)/B) → 16*((Q-P)/B) ≤ D*d → 1 ≤ n*v*((Q-P)/B) → P ≤ y → y < Q →
    site P (Q-P) (D*B) y ∉ farSet D B js →
    ∃ Bad : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Bad ≤ C*(v/(n*b^2*((Q-P)/B)*d^2))^16 ∧
      ∀ X ∉ Bad, ∀ a β : ℝ, b ≤ |β| → 1638400*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*((Q-P)/B)*d^2 →
        ∀ pick : ℕ → Rule (List.ofFn X), (∀ j ∈ js, Greedy (lineAt a β) (pick j)) →
          ∃ j ∈ js, ∃ c ∈ treeOn (pick j) P Q j, |c.x - y| ≤ d/2 := by
  obtain ⟨C, hC, H⟩ := block_cut
  refine ⟨C*64^16, by positivity, fun f g hD n hn P Q v b d y D B js hP hPQ hQ hv hb hd hD2 hB hjs h1 h2 hnv hy1 hy2 hs => ?_⟩
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hD' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set η := (Q-P)/B with hη
  have hη0 : 0 < η := by positivity
  have hG : 0 < D*B := Nat.mul_pos (by omega) hB
  set z := (y-P)/(Q-P)*((D*B : ℕ):ℝ) with hz
  have hz0 : 0 ≤ z := by have := sub_nonneg.mpr hy1; positivity
  have hsG : site P (Q-P) (D*B) y < D*B := by
    unfold site
    rw [Nat.floor_lt hz0]
    have : (y-P)/(Q-P) < 1 := by rw [div_lt_one hw]; linarith
    have hG' : (0:ℝ) < ((D*B : ℕ):ℝ) := by exact_mod_cast hG
    exact (mul_lt_mul_of_pos_right this hG').trans_eq (one_mul _)
  obtain ⟨j, hj, i, hi, hwit⟩ := witness_scaled (T := Q-P) hw hG hD2 hjs hsG (fun h => hs (List.mem_toFinset.mpr h))
  obtain ⟨hj0, hjB⟩ := hjs j hj
  obtain ⟨hm1, hm2⟩ := bandCount_spec hj0 hjB
  set m := bandCount B j with hm
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  set h := (Q-P)/m with hh
  have hh0 : 0 < h := by positivity
  have hηh : η ≤ h := div_le_div_of_nonneg_left hw.le hm' (by exact_mod_cast hm1)
  have hhη : h ≤ 2*η := by
    rw [hh, hη, div_le_iff₀ hm']
    have : (B:ℝ) ≤ 2*m := by exact_mod_cast hm2.le
    have h5 : 2*((Q-P)/B)*m = (Q-P)/B*(2*m) := by ring
    rw [h5]
    calc Q-P = (Q-P)/B*B := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- the place is close to a nominal midpoint
  have hDη : η/D ≤ d/16 := by rw [div_le_iff₀ hD']; linarith
  have hnear : |y - (P + h*(i+1/2))| < d/4 := by
    have h3 := Nat.floor_le hz0
    have h4 := Nat.lt_floor_add_one z
    have e1 : z*(Q-P)/((D*B : ℕ):ℝ) = y-P := by
      rw [hz]; push_cast; field_simp
    have e2 : (Q-P)/((D*B : ℕ):ℝ) = η/D := by rw [hη]; push_cast; field_simp
    have h5 : ((site P (Q-P) (D*B) y : ℕ):ℝ)*(Q-P)/((D*B : ℕ):ℝ) ≤ y-P := by
      rw [← e1, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : y-P ≤ ((site P (Q-P) (D*B) y : ℕ):ℝ)*(Q-P)/((D*B : ℕ):ℝ) + η/D := by
      rw [← e1, ← e2, mul_div_assoc, mul_div_assoc]
      have := mul_le_mul_of_nonneg_right h4.le (by positivity : 0 ≤ (Q-P)/((D*B : ℕ):ℝ))
      unfold site; linarith
    have h7 : h/D ≤ d/8 := by
      have := div_le_div_of_nonneg_right hhη hD'.le
      rw [mul_div_assoc] at this; linarith
    have h8 := abs_lt.mp hwit
    rw [abs_lt]
    have e3 : ((i:ℝ)+1/2)*h = h*(i+1/2) := by ring
    rw [e3] at h8
    constructor <;> linarith [h8.1, h8.2]
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hη0.le
    linarith
  obtain ⟨Bad, hB1, hB2⟩ := H f g hD n hn P Q v b h (d/8) y hP hPQ hQ hv hb hh0 (by positivity) (by linarith)
    (hnv.trans (mul_le_mul_of_nonneg_left hηh (by positivity))) ⟨hy1, hy2.le⟩
  have hηd : b^2*η*d^2 ≤ b^2*h*d^2 := by gcongr
  refine ⟨Bad, hB1.trans ?_, fun X hX a β hβ hdr pick hp => ?_⟩
  · rw [mul_assoc C, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 16) hC
    calc v/(n*b^2*h*(d/8)^2) ≤ v/(n*b^2*η*d^2/64) := by
          apply div_le_div_of_nonneg_left hv0.le (by positivity)
          have := mul_le_mul_of_nonneg_left hηd hn'.le
          linarith
      _ = _ := by field_simp
  · obtain ⟨m', -, k1, k2, c, hc, k3⟩ := hB2 X hX a β hβ (by linarith) (pick j) (hp j hj) j _ hj0 (by
      have e : ((j:ℝ)*2^(B/j).log2) = m := by rw [hm]; unfold bandCount; push_cast; ring
      rw [e, hh]; field_simp)
    refine ⟨j, hj, c, hc, ?_⟩
    have hmi : m' = i := by
      have h3 := abs_lt.mp hnear
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : h*((m':ℝ)+1) ≤ h*i := mul_le_mul_of_nonneg_left (by exact_mod_cast hlt) hh0.le
        nlinarith [h3.1, h3.2]
      · have : h*((i:ℝ)+1) ≤ h*m' := mul_le_mul_of_nonneg_left (by exact_mod_cast hlt) hh0.le
        nlinarith [h3.1, h3.2]
    rw [hmi] at k3
    have h3 := abs_lt.mp hnear
    have h4 := abs_le.mp k3
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end GreedyBlock
