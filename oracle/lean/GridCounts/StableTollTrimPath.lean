module
public import GridCounts.StableTollPeakLocal
import Mathlib.Tactic

/-! # A uniform bound after trimming a fixed number of knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At the actual origin the local gain is the full prefix gain. At the
terminal endpoint take that endpoint itself as the maximizer.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}

theorem Route.toll_trim {C H : ℝ} (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite)
    (hP : 0 < P) (hv : v ≤ P/2) (hH : 16*H^2 ≤ P*d)
    (hC : 0 < C) (hg : tollGain S 0 x (fee W id v) j ≤ C*m)
    (hw : ∀ a, a+m ≤ j → ∃ f, a ≤ f ∧ f < a+m ∧ d < x (f+1)-x f)
    (hclose : ∀ ⦃i b : ℕ⦄, tollPeak (tollGain S 0 x (fee W id v)) j C i b →
      ∀ ⦃y : ℕ → ℝ⦄ ⦃n : ℕ⦄, Route S 0 (x b) y n →
      BestPath S (fee W id v) y n → ∀ z ∈ Icc 0 (x b),
        |rampHeight W x j z-rampHeight W y n z| ≤ H) (N : ℕ) :
    tollTrim j N m (tollData S W x v) (tollGain S 0 x (fee W id v)) P := by
  let U := tollGain S 0 x (fee W id v)
  let p := tollPad j N
  have hm (a b) (hab : a ≤ b) (hb : b ≤ j) : U a ≤ U b := hx.toll_gain_mono hs hab hb _
  have hn (a) (ha : a ≤ j) : 0 ≤ U a := hx.toll_gain_nonneg hs ha _
  have hp (a) : p a ≤ j := min_le_right ..
  intro a K _
  let l := p a
  let r' := p (a+K)
  let t := p (a+(K-m))
  let z := p (a+m)
  have hl : l ≤ r' := tollPad.mono j N (Nat.le_add_right ..)
  have ht : t ≤ r' := tollPad.mono j N (by omega)
  change U t - U z ≤ tollData S W x v l r' + P
  by_cases hz : t ≤ z
  · exact (sub_nonpos.mpr (hm _ _ hz (hp _))).trans
      (add_nonneg (hx.toll_data_nonneg hs hl (hp _) W v) hP.le)
  by_cases hl₀ : l = 0
  · have he : tollData S W x v l r' = U r' := by
      unfold U tollGain
      rw [hl₀,tollData,tollLocal,hx.left]
    rw [he]
    exact ((sub_le_self _ (hn _ (hp _))).trans (hm _ _ ht (hp _))).trans (le_add_of_nonneg_right hP.le)
  have hzl : z = l+m := by
    simp only [z,l,t,p,tollPad] at hz hl₀ ⊢
    omega
  obtain ⟨i,b,hb,hb',hpk⟩ : ∃ i b, t ≤ i ∧ b ≤ r' ∧ tollPeak U j C i b := by
    by_cases hr : r' = j
    · obtain ⟨b,hb⟩ := tollPeak.exists U C (le_refl j)
      exact ⟨j,b,ht.trans hr.le,hb.2.1.trans hr.ge,hb⟩
    have he : t = r'-m := by
      simp only [t,r',z,l,p,tollPad] at hz hr hl₀ ⊢
      omega
    rw [he]
    exact tollPeak.before hn (fun a ha => (hm a j ha le_rfl).trans hg) hC (hp _)
      (by omega : m ≤ r')
  have hb₁ := hb.trans hpk.1
  have hb₂ : l+m < b := by omega
  have hb₃ := hpk.2.1
  have hh := hx.toll_peak_local ox hs hP hv hH hpk hb₂
    (hw l (hb₂.le.trans hb₃)) (hclose hpk)
  rw [hzl]
  exact (sub_le_sub (hm _ _ hb₁ hb₃) le_rfl).trans (hh.trans (add_le_add
    (hx.toll_local_mono hs le_rfl (by omega : l ≤ b) hb' (hp _) W v) le_rfl))

end OracleCount.GridCone
