module
public import WidthPower.Insert
import Mathlib.Tactic

/-! Finitely many cuts at points of positive density. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {n : ℕ} {X : Fin n → ℝ} {a p w Δ m U ε R : ℝ} {f : ℝ → ℝ}

theorem insert_many (hf : H1Density f) (ha : 0 ≤ a) (hp : 0 ≤ p) (hm : 0 < m)
    (hU : ∀ x, ext f x ≤ U) (hmU : m ≤ U) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, m ≤ ext f z) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w Δ ε R : ℝ} {L : ℝ → ℝ},
      0 < w → 0 ≤ R → SeparatedCuts w Z → 0 ≤ Δ → 8*ε ≤ m → Flat f X w ε → Slow f w ε →
      (∀ z ∈ Z, LocalHeights X w z (ext f z) (L z) ∧ n*w*L z^2 ≤ R) → State f a p w ε X Δ B →
      ∃ D, State f a p w ε X (Δ+K*(1+R)) D ∧ HasCuts Z D ∧
        n*(∫ x in big f m, (histogram X D x-histogram X B x)^2) ≤ K*(1+Δ+R) := by
  classical
  obtain ⟨K₁,hK₁,h1⟩ := insert_one hf ha hp hm hU hmU
  induction Z using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,?_⟩
    intro n X B w Δ ε R L hw hR hs hΔ hε hX hsl hl hB
    refine ⟨B,⟨⟨hB.max.valid,fun A hA => (hB.max.bound A hA).trans (by linarith)⟩,hB.osc⟩,
      by simp [HasCuts],?_⟩
    simp; linarith
  | insert z Z hzZ ih =>
    obtain ⟨K₂,hK₂,h2⟩ := ih fun y hy => hZ y (Finset.mem_insert_of_mem hy)
    refine ⟨K₁+K₂+2*(K₁*(1+K₂))+2*K₂,by positivity,?_⟩
    intro n X B w Δ ε R L hw hR hs hΔ hε hX hsl hl hB
    obtain ⟨D,hD,hDc,hDi⟩ := h2 hw hR ⟨fun y hy => hs.1 y (Finset.mem_insert_of_mem hy),
      fun y hy t ht => hs.2 y (Finset.mem_insert_of_mem hy) t (Finset.mem_insert_of_mem ht)⟩ hΔ hε
      hX hsl (fun y hy => hl y (Finset.mem_insert_of_mem hy)) hB
    have hz := Finset.mem_insert_self z Z
    obtain ⟨E,hE,hEz,hEc,hEi⟩ := h1 hw hR (hs.1 z hz).1 (hs.1 z hz).2 (by positivity : 0 ≤ Δ+K₂*(1+R)) hε hX
      hsl (hZ z hz) (hl z hz).1 (hl z hz).2 hD
    refine ⟨E,⟨⟨hE.max.valid,fun A hA => (hE.max.bound A hA).trans ?_⟩,hE.osc⟩,?_,?_⟩
    · have : 0 ≤ (2*(K₁*(1+K₂))+2*K₂)*(1+R) := by positivity
      linarith
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact hEz y (by simp)
      · exact hEc y (hs.2 z hz y hy (fun he => hzZ (he ▸ h)))
          (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hDc y h) y (by simp)
    · have hSs : big f m ⊆ Ico 0 1 := inter_subset_left
      have hi {A A' : Bins} (hA : Valid w A) (hA' : Valid w A') :
          IntegrableOn (fun x => (histogram X A x-histogram X A' x)^2) (big f m) :=
        ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
          (boundary_dist_int hA.1 hA'.1 X)).mono_set hSs
      have i1 := hi hE.max.valid hD.max.valid
      have i2 := hi hD.max.valid hB.max.valid
      have h3 := setIntegral_mono_on (hi hE.max.valid hB.max.valid)
        ((i1.const_mul 2).add (i2.const_mul 2)) (big_meas hf m) (fun x _ => by
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg ((histogram X E x-histogram X D x)-
            (histogram X D x-histogram X B x))])
      rw [integral_add' (i1.const_mul 2) (i2.const_mul 2),integral_const_mul,
        integral_const_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      have h5 : 0 ≤ K₁*K₂*Δ := by positivity
      have h6 : 0 ≤ (K₁+K₂)*(1+Δ+R) := by positivity
      linarith

end OracleCount.WidthPower
