module
public import Penalised.Cone
import Mathlib.Tactic

/-! Pass from the two-sided survival bound to a sharp peak. The total
mass of the disjoint events stays positive uniformly in the mesh. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def WinEstimate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ t : ℝ, 5 ≤ t → t ≤ 7 → MeasurableSet (wins δ t) ∧ c * δ ≤ wiener.real (wins δ t)

theorem grid_mass {r ε η c A M d : ℝ} (hr : r ≤ 1/4)
    (he : 2*η ≤ ε/2) (he' : 2*η ≤ r) (hη : 0 < η)
    (hw : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : ℝ, 5 ≤ t → t ≤ 7 →
      MeasurableSet (wins δ t) ∧ c*δ ≤ wiener.real (wins δ t))
    (ha : wiener.real (band A)ᶜ < c*η/2)
    (hm : 0 < M) (hm' : 2*A ≤ M*(ε/2))
    (hd : 0 < d)
    (htr : ∀ t : ℝ, |t-6| ≤ 1/4 → ∀ E : Set Path, MeasurableSet E →
      E ⊆ band A → d * wiener.real E ≤ wiener.real (raiseTent t M '' E))
    (n : ℕ) (g : Fin (n+1) → Clock)
    (hg : ∀ i, |(g i:ℝ)-6| ≤ 2*η)
    (hsep : Pairwise (fun i j => mesh η n < |(g i:ℝ)-g j|)) :
    d * (c*η/2) ≤ ∑ i, wiener.real {W | Punctured M ε r (mesh η n) (block 0 W) (g i)} := by
  let E := fun i => wins (mesh η n) (g i)
  have hδ : 0 < mesh η n := by unfold mesh; positivity
  have hδ' : mesh η n ≤ 1 := by
    unfold mesh
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi (i) : MeasurableSet (E i) ∧ c*mesh η n ≤ wiener.real (E i) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hg i)
    exact hw _ hδ hδ' _ (by linarith) (by linarith)
  have hs : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply wins_disjoint (hsep hij).le
    have h₁ := abs_le.mp (hg i)
    have h₂ := abs_le.mp (hg j)
    exact abs_le.mpr (by constructor <;> linarith)
  have hsum : c*η ≤ ∑ i, wiener.real (E i) := by
    apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hi i).2)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mesh]
    exact le_of_eq (by field_simp)
  have hb := bounded_sum (fun i => (hi i).1) hs hsum ha
  apply (mul_le_mul_of_nonneg_left hb hd.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ht := (hg i).trans he'
  exact (htr _ (ht.trans hr) _ ((hi i).1.inter (band_meas A)) inter_subset_right).trans
    (measureReal_mono (raised_peak ht ((hg i).trans he) hr hm hm'))

theorem peak_mass_of_wins (hw : WinEstimate) {ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hr' : r ≤ 1/4) :
    ∀ᶠ M : ℝ in atTop, 0 < wiener.real (block 0 ⁻¹' peakEvent M ε r) := by
  obtain ⟨c,hc,hwin⟩ := hw
  let η := min ε r / 4
  have hη : 0 < η := by unfold η; positivity
  have he₁ : 2*η ≤ ε/2 := by unfold η; linarith [min_le_left ε r]
  have hr₁ : 2*η ≤ r := by unfold η; linarith [min_le_right ε r]
  obtain ⟨g,hg,hsep⟩ := grid_exists hη (by linarith)
  obtain ⟨A,hA,hb⟩ := band_tail (show 0 < c*η/2 by positivity)
  have hanti : Antitone (mesh η) := by
    intro i j hij
    exact div_le_div_of_nonneg_left hη.le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) _)
  have hz : Tendsto (mesh η) atTop (𝓝 0) := by
    unfold mesh
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul η
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*A/(ε/2))] with M hm hM
  have hM' := (div_le_iff₀ (by positivity : 0 < ε/2)).mp hM
  obtain ⟨d,hd,htr⟩ := tent_estimate hA hm
  apply lt_of_lt_of_le (by positivity : 0 < d*(c*η/2))
  exact peak_grid_sum hanti hz g hsep (fun n => by unfold mesh; positivity)
    (fun n => grid_mass hr' he₁ hr₁ hη hwin hb hm hM' hd htr n (g n) (hg n) (hsep n))

end OracleCount.Penalised.Local
