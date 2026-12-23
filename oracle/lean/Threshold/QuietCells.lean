module

public import Threshold.BadCells
import Mathlib.Tactic

/-! # The exceptional cells: the constants

`bad_cells` with cells of length w⁸/T in time and with the constants of section 3.5 of the note. The
number of exceptional cells is at most a fixed multiple of T. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ}

/-- The sets outside of which f' is close to a p at all scales have a small total measure. -/
theorem exists_rough (hD : Dens f g) {c ρ : ℝ} (hc : 0 < c) (G : Finset (ℝ × ℝ))
    (a : ℝ × ℝ → ℝ) (ha : ∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p|)
    (hs : ∑ p ∈ G, (∫ x in p.1..p.2, |g x - a p|) ≤ ρ*c) :
    ∃ O : ℝ × ℝ → Set ℝ, (∀ p ∈ G, Calm g (a p) p.1 p.2 (O p)) ∧
      volume (⋃ p ∈ G, O p) ≠ ⊤ ∧ volume.real (⋃ p ∈ G, O p) ≤ 32*ρ := by
  have hO (p : ℝ × ℝ) (hp : p ∈ G) := hD.exists_calm (a := a p)
    (abs_pos.mp (hc.trans_le (ha p hp).2)) (ha p hp).1.le
  choose! O _ h2 h3 using hO
  have h4 (p : ℝ × ℝ) (hp : p ∈ G) : 0 ≤ ∫ x in p.1..p.2, |g x - a p| :=
    intervalIntegral.integral_nonneg (ha p hp).1.le fun _ _ => abs_nonneg _
  have h5 : volume (⋃ p ∈ G, O p) ≤ ENNReal.ofReal (32*ρ) := by
    refine (measure_biUnion_finset_le G O).trans ((Finset.sum_le_sum h3).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun p hp => mul_nonneg (by positivity) (h4 p hp)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ p ∈ G, 32/|a p| * (∫ x in p.1..p.2, |g x - a p|)
        ≤ ∑ p ∈ G, 32/c * (∫ x in p.1..p.2, |g x - a p|) := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (h4 p hp)
          exact div_le_div_of_nonneg_left (by norm_num) hc (ha p hp).2
      _ = 32/c * ∑ p ∈ G, (∫ x in p.1..p.2, |g x - a p|) := by rw [Finset.mul_sum]
      _ ≤ 32/c * (ρ*c) := by gcongr
      _ = 32*ρ := by field_simp
  have h6 : 0 ≤ 32*ρ := by
    have : 0 ≤ ρ*c := (Finset.sum_nonneg h4).trans hs
    have := nonneg_of_mul_nonneg_left this hc
    positivity
  exact ⟨O, h2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h5,
    ENNReal.toReal_le_of_le_ofReal h6 h5⟩

/-- All but (6λ+4) T full cells miss the intervals in G or miss one of the two levels. -/
theorem quiet_cells (hD : Dens f g) {lo hi l r : ℝ} (s : Spot f lo hi l r) (hhi : ∀ z, f z ≤ hi)
    {n : ℕ} {T w b c : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hw : 0 < w) (hc : 0 < c)
    (hbT : 2 ≤ b*T) (hb : b ≤ c*w^16/(8*hi^2)) (hT1 : 1/T ≤ c*w^16/(8*hi^2))
    (G : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (ha : ∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p|)
    (hs : ∑ p ∈ G, (∫ x in p.1..p.2, |g x - a p|) ≤ w^8/(32*hi)*c) (hG : 6*(G.card:ℝ) ≤ T)
    {Λ : ℝ} (hTΛ : 32*Λ/c^2/(w^8/(2*(G.card+1)*hi))^3 ≤ T)
    {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {B : Bins} (hB : FreePartition B) {L : ℝ}
    (hL : B.card ≤ L*T) {K η : ℝ} (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q)
    (hl : n*lossOf f X B ≤ n*K + η*T) (hη : η ≤ b*c*w^8/(8*hi)) (hΛ : n*lossOf f X B ≤ Λ*T) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ (6*L+4)*T ∧
      ∀ j ∉ J, prim f l+j*(w^8/T)+w^8/T ≤ prim f r →
        (∀ i, prim f (X i) ∈ cell (prim f l) (w^8/T) j → X i ∉ ⋃ p ∈ G, Icc p.1 p.2) ∨
        NoLevel f X B b T (cell (prim f l) (w^8/T) j) ∨
        NoLevel f X B (-b) T (cell (prim f l) (w^8/T) j) := by
  have hT0 : 0 < T := by linarith
  have hhi0 := s.hi_pos
  have hb0 : 0 < b := pos_of_mul_pos_left (by linarith) hT0.le
  have hh : 0 < w^8/T := by positivity
  obtain ⟨O, o1, o2, o3⟩ := exists_rough hD hc G a ha hs
  have hlr := hD.mono s.lt.le
  let N := ⌊(prim f r-prim f l)/(w^8/T)⌋₊
  have hN : prim f l+N*(w^8/T) ≤ prim f r := by
    have := Nat.floor_le (show 0 ≤ (prim f r-prim f l)/(w^8/T) from
      div_nonneg (by linarith) hh.le)
    rw [le_div_iff₀ hh] at this
    exact (le_sub_iff_add_le'.mp this)
  have hfull (j : ℕ) (hj : prim f l+j*(w^8/T)+w^8/T ≤ prim f r) : j < N := by
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    rw [le_div_iff₀ hh]; push_cast; linarith
  obtain ⟨x, k⟩ := exists_cuts hD s.lt.le hh.le hN
  set m := w^8/(2*(G.card+1)*hi) with hmdef
  have hm0 : 0 < m := by positivity
  have hΛ2 : lossOf f X B ≤ Λ/T^2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hT0
    calc lossOf f X B*T^2*T = n*lossOf f X B := by rw [hn]; ring
      _ ≤ _ := hΛ
  have hm : 32*(Λ/T^2)/c^2 ≤ m^3 := by
    rw [div_le_iff₀ (by positivity)] at hTΛ
    have h1 : 32*(Λ/T^2)/c^2 = 32*Λ/c^2/T^2 := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    refine hTΛ.trans ?_
    have : T ≤ T^2 := by nlinarith
    nlinarith [pow_pos hm0 3]
  obtain ⟨J, j1, j2⟩ := bad_cells hD s hhi k hh hB hX hT0 hn hc hbT (by
      have : c*(T*(w^8/T/hi))^2/4 = c*w^16/(8*hi^2) + c*w^16/(8*hi^2) := by field_simp; ring
      rw [this]; exact add_le_add hb hT1) hK hl hΛ2 hm0.le hm G a O ha o1 o2 o3
  refine ⟨J, j1.trans ?_, fun j hj hj' => j2 j hj (hfull j hj')⟩
  have e3 : 8*η/(b*c)/(w^8/T/hi) ≤ T := by
    have : 8*η/(b*c)/(w^8/T/hi) = η/(b*c*w^8/(8*hi))*T := by field_simp
    rw [this]
    exact mul_le_of_le_one_left hT0.le ((div_le_one (by positivity)).mpr hη)
  have e4 : 32*(w^8/(32*hi))/(w^8/T/hi) = T := by field_simp
  have e5 : 2*G.card*m/(w^8/T/hi) ≤ T := by
    have h0 : (0:ℝ) < G.card+1 := by positivity
    have : 2*G.card*m/(w^8/T/hi) = G.card/(G.card+1)*T := by rw [hmdef]; field_simp
    rw [this]
    exact mul_le_of_le_one_left hT0.le ((div_le_one h0).mpr (by linarith))
  linarith

end OracleCount.Threshold
