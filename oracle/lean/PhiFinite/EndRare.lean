module

public import PhiFinite.EndWalk
import Mathlib.Tactic

/-! # Long bins at the ends are rare

(5.6) and case (iv) of Corollary 10 in `oracle/notes/phi-law-finite.md`. A bin of length at least ρ
and slope at most Y that begins at distance at most d from 0 has small probability if d is small
(`start_rare`), and so has such a bin that ends close to M (`finish_rare`). The site cost may be
any function of the path. By `start_det` and `finish_det` the path or its negative is in `StartEv`,
or a step is large. The first has probability at most K/√J with J of order 1/d. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh hiding psum

/-- The choice of the sizes. The cells are a little longer than d. -/
theorem end_size {e ρ Y K ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ) (hY : 0 < Y) (hK : 0 < K)
    (hε : 0 < ε) : ∃ d δ₀ τ : ℝ, 0 < d ∧ 0 < δ₀ ∧ 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ m J : ℕ, EndSize δ e ρ Y τ m J ∧ 1 ≤ J ∧ d + δ ≤ δ*m ∧ δ*((m*(J+4) : ℕ):ℝ) ≤ 1 ∧
        Y*√δ*√m*√J ≤ 1 ∧ K/√J ≤ ε := by
  let w := min (ρ/2) (min 1 (1/Y^2))
  have hw : 0 < w := lt_min (by positivity) (lt_min one_pos (by positivity))
  have w1 : w ≤ ρ/2 := min_le_left _ _
  have w2 : w ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have w3 : Y^2*w ≤ 1 := by
    calc Y^2*w ≤ Y^2*(1/Y^2) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 1 := by field_simp
  let d := min (w/40) (ε^2*w/(8*K^2))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have d1 : d ≤ w/40 := min_le_left _ _
  have d2 : d*(8*K^2) ≤ ε^2*w := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨d, min (d/3) (min ((ρ*d/32)^2/e) (ρ*d/(13*Y))), ρ*d/12, hd,
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), by positivity,
    fun δ hδ hδ₀ => ?_⟩
  have e1 : δ ≤ d/3 := hδ₀.trans (min_le_left _ _)
  have e2 : δ*e ≤ (ρ*d/32)^2 :=
    (le_div_iff₀ he).mp (hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e3 : δ*(13*Y) ≤ ρ*d :=
    (le_div_iff₀ (by positivity)).mp (hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let N := ⌈(d+δ)/(2*δ)⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN1 : d+δ ≤ N*(2*δ) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hN2 : N*(2*δ) ≤ d+3*δ := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (d+δ)/(2*δ))).le
    calc N*(2*δ) ≤ ((d+δ)/(2*δ)+1)*(2*δ) := by gcongr
      _ = _ := by field_simp; ring
  let m := 2*N
  have eΔ : δ*(m:ℝ) = N*(2*δ) := by simp only [m]; push_cast; ring
  have hm : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set Δ := δ*(m:ℝ) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  have hΔ2 : Δ ≤ 2*d := by linarith
  let L := ⌊w/Δ⌋₊
  have hL1 : Δ*L ≤ w := by
    have := (le_div_iff₀ hΔ0).mp (Nat.floor_le (by positivity : 0 ≤ w/Δ))
    linarith
  have hL2 : w ≤ Δ*(L+1) := by
    have := (div_le_iff₀ hΔ0).mp (Nat.lt_floor_add_one (w/Δ)).le
    linarith
  have hL5 : 5 ≤ L := by
    by_contra! h
    have h1 : (L:ℝ)+1 ≤ 5 := by exact_mod_cast h
    have : Δ*((L:ℝ)+1) ≤ Δ*5 := by gcongr
    linarith
  obtain ⟨J, hJ⟩ := Nat.exists_eq_add_of_le (show 4 ≤ L by omega)
  have hJL : (L:ℝ) = J+4 := by rw [hJ]; push_cast; ring
  have hJ1 : 1 ≤ J := by omega
  have hJ0 : (0:ℝ) < J := by exact_mod_cast hJ1
  have hJ2 : w/2 ≤ Δ*J := by rw [hJL] at hL2; linarith
  have hfit : δ*((m*(J+4) : ℕ):ℝ) ≤ w := by
    have : δ*((m*(J+4) : ℕ):ℝ) = Δ*L := by rw [hJL, hΔ]; push_cast; ring
    rw [this]; exact hL1
  have hdΔ : ρ*d ≤ ρ*Δ := by gcongr; linarith
  refine ⟨m, J, ⟨hδ, he, he1, hρ, hm, even_two_mul N, hfit.trans w1, ?_, ?_⟩, hJ1, by linarith,
    hfit.trans w2, ?_, ?_⟩
  · have h1 : √(e*δ) ≤ ρ*d/32 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
    linarith
  · have h1 : 0 < ρ*d := by positivity
    have h2 : 0 < Y*δ := by positivity
    linarith
  · have h1 : Y*√δ*√m*√J = √(Y^2*(Δ*J)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hY.le, Real.sqrt_mul hΔ0.le, hΔ,
        Real.sqrt_mul hδ.le]
      ring
    rw [h1]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    have h2 : Δ*J ≤ w := by rw [hJL] at hL1; linarith
    calc _ ≤ Y^2*w := by gcongr
      _ ≤ 1^2 := by linarith
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hJ0), ← div_le_iff₀' hε]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hΔ0
    have h1 : Δ*K^2 ≤ 2*d*K^2 := by gcongr
    have h2 : ε^2*(w/2) ≤ ε^2*(Δ*J) := by gcongr
    have h3 : 0 ≤ ε^2*w := by positivity
    linarith

/-- Three small events. -/
theorem three_events {E A B C : Set (ℕ → ℝ)} {ε : ℝ} (hε : 0 < ε) (h : E ⊆ (A ∪ B) ∪ C)
    (hA : gaussLaw A ≤ ENNReal.ofReal (ε/3)) (hB : gaussLaw B ≤ ENNReal.ofReal (ε/3))
    (hC : gaussLaw C ≤ ENNReal.ofReal (ε/3)) : gaussLaw E ≤ ENNReal.ofReal ε := by
  calc _ ≤ gaussLaw A + gaussLaw B + gaussLaw C := (measure_mono h).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (ε/3) + ENNReal.ofReal (ε/3) + ENNReal.ofReal (ε/3) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **A long bin close to 0.** The site cost may depend on the path in any way. -/
theorem start_rare : ∀ e ρ Y ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ), 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ b, Site b ∧ ∃ p j : ℕ, Next (pts (finCost δ e b g) M) p j ∧
        δ * p ≤ d ∧ ρ ≤ δ * ((j:ℝ) - p) ∧ |MeshExcess.slope g p j| ≤ Y * √δ} ≤
          ENNReal.ofReal ε := by
  intro e ρ Y ε he he1 hρ hY hε
  obtain ⟨K, hK, hprob⟩ := start_prob
  have hε3 : 0 < ε/3 := by positivity
  obtain ⟨d, δ₁, τ, hd, hδ₁, hτ, hsize⟩ := end_size he he1 hρ hY hK hε3
  obtain ⟨δ₂, hδ₂, hcalm⟩ := calm_rare τ (ε/3) hτ hε3
  refine ⟨d, min δ₁ δ₂, hd, lt_min hδ₁ hδ₂, fun δ M hδ hδ₀ => ?_⟩
  obtain ⟨m, J, F, hJ, hm, h1, hμ, hKJ⟩ := hsize δ hδ (hδ₀.trans (min_le_left _ _))
  have hP : gaussLaw (StartEv m J (Y*√δ)) ≤ ENNReal.ofReal (ε/3) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hprob m J _ F.hm hJ (by positivity) hμ).trans hKJ)
  refine three_events hε ?_ (hcalm δ 0 hδ (hδ₀.trans (min_le_right _ _))) hP
    ((neg_event_le _).trans hP)
  rintro g ⟨b, hb, p, j, h2, h3, h4, h5⟩
  by_cases hc : Calm δ τ g 0
  · have hp : p ≤ m := by
      have : δ*(p:ℝ) ≤ δ*m := by linarith
      exact_mod_cast le_of_mul_le_mul_left this hδ
    have hg (l : ℕ) (hl : l < m*(J+4)) : √δ*|g l| ≤ τ := by
      refine hc l (le_trans ?_ h1)
      rw [Nat.cast_zero, sub_zero, abs_of_nonneg l.cast_nonneg]
      gcongr
    rcases start_det F hb h2 hp h4 h5 hg with h6 | h6
    · exact .inl (.inr h6)
    · exact .inr h6
  · exact .inl (.inl ⟨0, by simp, by simp, hc⟩)

/-- **A long bin close to M.** -/
theorem finish_rare : ∀ e ρ Y ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ), 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ b, Site b ∧ ∃ i p : ℕ, Next (pts (finCost δ e b g) M) i p ∧
        δ * ((M:ℝ) - p) ≤ d ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ |MeshExcess.slope g i p| ≤ Y * √δ} ≤
          ENNReal.ofReal ε := by
  intro e ρ Y ε he he1 hρ hY hε
  obtain ⟨K, hK, hprob⟩ := start_prob
  have hε3 : 0 < ε/3 := by positivity
  obtain ⟨d, δ₁, τ, hd, hδ₁, hτ, hsize⟩ := end_size he he1 hρ hY hK hε3
  obtain ⟨δ₂, hδ₂, hcalm⟩ := calm_rare τ (ε/3) hτ hε3
  refine ⟨d, min δ₁ δ₂, hd, lt_min hδ₁ hδ₂, fun δ M hδ hδ₀ => ?_⟩
  obtain ⟨m, J, F, hJ, hm, h1, hμ, hKJ⟩ := hsize δ hδ (hδ₀.trans (min_le_left _ _))
  have hP : gaussLaw (StartEv m J (Y*√δ)) ≤ ENNReal.ofReal (ε/3) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hprob m J _ F.hm hJ (by positivity) hμ).trans hKJ)
  -- an even point at the end
  obtain ⟨N, hN, hN1, hN2⟩ : ∃ N, Even N ∧ M ≤ N ∧ N ≤ M+1 := by
    rcases Nat.even_or_odd M with h | h
    · exact ⟨M, h, le_rfl, M.le_succ⟩
    · exact ⟨M+1, h.add_one, M.le_succ, le_rfl⟩
  have hσ := refl_injective N
  refine three_events hε ?_ (hcalm δ (δ*N) hδ (hδ₀.trans (min_le_right _ _)))
    ((perm_event_le hσ _).trans hP)
    ((perm_event_le hσ {g | (fun l => -g l) ∈ StartEv m J (Y*√δ)}).trans
      ((neg_event_le _).trans hP))
  rintro g ⟨b, hb, i, p, h2, h3, h4, h5⟩
  by_cases hc : Calm δ τ g N
  · have hpM : p ≤ M := pts_le h2.2.1
    have hp : N ≤ p+m := by
      have h6 : (N:ℝ) ≤ M+1 := by exact_mod_cast hN2
      have h7 : δ*((N:ℝ)-p) ≤ δ*m := by
        calc δ*((N:ℝ)-p) ≤ δ*((M+1)-p) := by gcongr
          _ = δ*((M:ℝ)-p)+δ := by ring
          _ ≤ _ := by linarith
      have h8 := le_of_mul_le_mul_left h7 hδ
      exact_mod_cast (by linarith : (N:ℝ) ≤ p+m)
    have hg (l : ℕ) (hl : N ≤ l + m*(J+4)) (hl' : l < N) : √δ*|g l| ≤ τ := by
      have a1 : (l:ℝ) ≤ N := by exact_mod_cast hl'.le
      have a2 : (N:ℝ) ≤ l + ((m*(J+4) : ℕ):ℝ) := by exact_mod_cast hl
      refine hc l (le_trans ?_ h1)
      gcongr
      rw [abs_le]; constructor <;> linarith
    rcases finish_det F hb h2 hN (hpM.trans hN1) hp h4 h5 hg with h6 | h6
    · exact .inl (.inr h6)
    · exact .inr h6
  · exact .inl (.inl ⟨N, le_rfl, by linarith, hc⟩)

end OracleCount.PhiFinite
