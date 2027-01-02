module
public import Penalised.GlueExpected
import Mathlib.Tactic

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised
variable {a b c p δ ε η : ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}

def EdgeOK {n : ℕ} (X : Fin n → ℝ) (a b w p δ ε : ℝ) :=
  ∀ B, NearMax w δ (lsScore X p) B → ∃ D, NearMax w (ε/w) (lsScore X p) D ∧
    HasCuts {a,b} D ∧ n*w*fitDistSq X D B ≤ ε

theorem edge_repair (hf : H1Density f) (_ha : 0≤a) (hab : a<b) (_hb : b≤1)
    (hc : 0<c) (hp : 0≤p) (δ : ℝ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (he : 0<ε) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | ¬EdgeOK X a b (w n) p δ ε} ≤ η := by
  have hw₀ : Tendsto w atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [width_window hc (half_pos hr) hw] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos hn.2.1]
    exact hn.2.2.1.trans_lt (half_lt_self hr)
  obtain ⟨J,hJ⟩ := (boundary_insertion_limit (δ := fun _ => δ) hf hc hp hw
    (by simpa using hw₀.mul_const δ) he hη).exists
  let Z : Finset ℝ := ({a,b} : Finset ℝ).filter (fun z => 0<z ∧ z<1)
  have hi : ∀ᶠ n in atTop, ∀ z ∈ Z, w n ≤ z ∧ z ≤ 1-w n := by
    rw [Filter.eventually_all_finset]
    intro z hz
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hz
    filter_upwards [hw₀.eventually_lt_const h1,hw₀.eventually_lt_const (sub_pos.mpr h2)]
      with n hn hn'
    exact ⟨hn.le,by linarith⟩
  have hlen : Tendsto (fun n => (J:ℝ)*w n) atTop (𝓝 (0:ℝ)) := by
    simpa using hw₀.const_mul (J:ℝ)
  filter_upwards [hi,hJ,hlen.eventually_lt_const (sub_pos.mpr hab),
    width_window hc zero_lt_one hw] with n hn h hn' hwidth
  have hz : BlockCuts (w n) J Z := by
    refine ⟨hn,?_⟩
    intro z hz y hy hne
    have hx := (Finset.mem_filter.mp hz).1
    have hy' := (Finset.mem_filter.mp hy).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy'
    have h1 := le_abs_self (z-y)
    have h2 := neg_le_abs (z-y)
    rcases hx with h'|h' <;> rcases hy' with g|g <;> rw [h',g] at hne h1 h2 ⊢ <;>
      first | contradiction | linarith
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine (measureReal_mono ?_).trans (h Z hz)
  intro X hbad hok
  apply hbad
  intro B hB
  obtain ⟨D,hD,hZ,hA⟩ := hok B hB
  have h0 : 0 ≤ fitDistSq X D B :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hw' := hwidth.2.1
  refine ⟨D,⟨hD,?_⟩,?_,by simpa using hA D hD⟩
  · intro A ha'
    rw [← sub_le_iff_le_add',le_div_iff₀ hw',mul_comm]
    linarith [hA A ha',mul_nonneg (by positivity : 0 ≤ (n:ℝ)*w n) h0]
  · intro z hz' e he'
    by_cases hz₀ : 0<z
    · by_cases hz₁ : z<1
      · exact hZ z (Finset.mem_filter.mpr ⟨hz',hz₀,hz₁⟩) e he'
      · exact Or.inl ((hD.1.proper e he').2.2.trans (le_of_not_gt hz₁))
    · exact Or.inr ((le_of_not_gt hz₀).trans (hD.1.proper e he').1)

end OracleCount.Penalised
