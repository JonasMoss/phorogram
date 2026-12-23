module

public import PhiFinite.SumsNeg
public import PhiFinite.LevelMeans
public import PhiFinite.ShortCount
public import PhiFinite.KinkSum
public import PhiFinite.ClusterCount
public import PhiFinite.LawBeta
import Mathlib.Tactic

/-! # Tools for the sums over the windows

9.10 of `oracle/notes/phi-law-finite.md`.

* `levelKink_lintegral`: J_c is the mean size of the set of the u that the window passes.
* `kinks_le_three`: all kinks of a chain are at most 3 per unit length.
* `kinks_pos_half`: the positive kinks are half of all kinks in the mean, since -g has the same
  chain and the same law. -/

open MeasureTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- J_c as the mean of the size of the set of the u that the window passes. -/
theorem levelKink_lintegral {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y : ℝ) {s U : ℝ}
    (hsU : s ≤ U) (N m c : ℕ) (T : Finset ℕ) :
    ENNReal.ofReal (levelKink δ e ρ Y s U N m c T) = ∫⁻ g, volume {u | u ∈ Ioo s U ∧
      lev δ e ρ Y (odds N T) (c*N) N (N*m) u g < high (c*N) N g} ∂gaussLaw := by
  set l := fun u g => lev δ e ρ Y (odds N T) (c*N) N (N*m) u g with hl
  have ml : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2 := lev_measurable hδ he ρ Y _ _ _ _
  set A : Set (ℝ × (ℕ → ℝ)) := {p | l p.1 p.2 < high (c*N) N p.2} with hAdef
  have hA : MeasurableSet A := measurableSet_lt ml ((high_measurable _ _).comp measurable_snd)
  have key := level_swap hA (D := fun _ => 1) measurable_const s U
  have hB (u : ℝ) : MeasurableSet {g | (u, g) ∈ A} := hA.preimage measurable_prodMk_left
  have hC (g : ℕ → ℝ) : MeasurableSet {u | (u, g) ∈ A} := hA.preimage measurable_prodMk_right
  have e1 (g : ℕ → ℝ) : ∫⁻ u in Ioo s U, ENNReal.ofReal ({u | (u, g) ∈ A}.indicator
      (fun _ => (1:ℝ)) u) = volume {u | u ∈ Ioo s U ∧ l u g < high (c*N) N g} := by
    have : (fun u => ENNReal.ofReal ({u | (u, g) ∈ A}.indicator (fun _ => (1:ℝ)) u)) =
        {u | (u, g) ∈ A}.indicator 1 := by
      funext u; by_cases h : (u, g) ∈ A <;> simp [h]
    rw [this, lintegral_indicator_one (hC g), Measure.restrict_apply (hC g)]
    congr 1; ext u; simp only [mem_inter_iff, mem_ofPred_eq, hAdef]; tauto
  have e2 (u : ℝ) : ∫⁻ g, ENNReal.ofReal ({g | (u, g) ∈ A}.indicator (fun _ => (1:ℝ)) g)
      ∂gaussLaw = ENNReal.ofReal (gaussLaw.real {g | l u g < high (c*N) N g}) := by
    have : (fun g => ENNReal.ofReal ({g | (u, g) ∈ A}.indicator (fun _ => (1:ℝ)) g)) =
        {g | (u, g) ∈ A}.indicator 1 := by
      funext g; by_cases h : (u, g) ∈ A <;> simp [h]
    rw [this, lintegral_indicator_one (hB u), ofReal_measureReal]
    rfl
  simp only [e1, e2] at key
  rw [key]
  have mf : Measurable fun u => gaussLaw.real {g | l u g < high (c*N) N g} :=
    (measurable_measure_prodMk_left hA).ennreal_toReal
  have hi : IntegrableOn (fun u => gaussLaw.real {g | l u g < high (c*N) N g}) (Ioo s U) := by
    refine Measure.integrableOn_of_bounded (M := 1) (by simp [Real.volume_Ioo])
      mf.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => measureReal_nonneg),
    levelKink, intervalIntegral.integral_of_le hsU, integral_Ioc_eq_integral_Ioo]

variable {δ e : ℝ} {S : Set ℕ}

/-- All kinks together are at most 3 per unit length, on every path. -/
theorem kinks_le_three (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hS : ∀ k ∈ S, Odd k) (M : ℕ)
    (g : ℕ → ℝ) : kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) ≤ 3 * (δ * M) := by
  classical
  have hb : Site (wall δ e S M g) := wall_site hδ he hS M g
  have h := kinkSum_le (δ := δ) (g := g) (P := chain δ e S M g) (C := 3/2)
    (f := fun i j => δ * ((j:ℝ) - i)) (Q := fun _ _ _ => True) (R := fun _ _ => True)
    (by norm_num) (fun i j hij => mul_nonneg hδ.le (by
      have : (i:ℝ) < j := by exact_mod_cast hij.2.2.1
      linarith)) (fun _ _ _ _ => ⟨trivial, trivial⟩) fun i p j h1 h2 _ => by
        have := kink_real hδ he he1 hb g h1 h2
        rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.2 hδ)] at this
        linarith
  refine h.trans ?_
  have h2 := bins_le (δ := δ) (P := chain δ e S M g) (M := M) hδ.le
    ((chain δ e S M g ×ˢ chain δ e S M g).filter fun x =>
      Next (chain δ e S M g) x.1 x.2 ∧ True)
    (fun x hx => (Finset.mem_filter.1 hx).2.1) fun k hk => pts_le hk
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ h2) (by norm_num))
    (by ring)
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem kinkPos_measurable (δ e : ℝ) (S : Set ℕ) (M : ℕ) : Measurable fun g =>
    kinkSum δ g (chain δ e S M g) fun i p j => 0 < kink δ g i p j := by
  classical
  refine of_pts_measurable (F := fun g P => kinkSum δ g P fun i p j => 0 < kink δ g i p j)
    (finCost_measurable δ e (wall_measurable δ e S M)) M fun P => ?_
  have e1 : (fun g => kinkSum δ g P fun i p j => 0 < kink δ g i p j) = fun g =>
      ∑ x ∈ (P ×ˢ P ×ˢ P).filter (fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2),
        if 0 < kink δ g x.1 x.2.1 x.2.2 then
          |MeshExcess.slope g x.2.1 x.2.2 - MeshExcess.slope g x.1 x.2.1| / √δ else 0 := by
    funext g
    rw [kinkSum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2
    · simp only [h1, true_and, ite_true]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩]
  rw [e1]
  refine Finset.measurable_fun_sum _ fun x _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const
      (((slope_measurable _ _).sub (slope_measurable _ _)).div_const _)
  · exact (((slope_measurable _ _).sub (slope_measurable _ _)).norm).div_const _

/-- All kinks are the positive ones of g and of -g. -/
theorem kinks_split (δ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) :
    kinkSum δ g P (fun _ _ _ => True) = (kinkSum δ g P fun i p j => 0 < kink δ g i p j) +
      kinkSum δ (-g) P fun i p j => 0 < kink δ (-g) i p j := by
  classical
  rw [kinkSum_neg]
  simp only [kinkSum, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kink_neg]
  by_cases h1 : Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2
  · simp only [h1, and_true, true_and, ite_true]
    rcases lt_trichotomy (kink δ g x.1 x.2.1 x.2.2) 0 with h | h | h
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left (by linarith), zero_add]
    · have h2 : |MeshExcess.slope g x.2.1 x.2.2 - MeshExcess.slope g x.1 x.2.1| / √δ =
          |kink δ g x.1 x.2.1 x.2.2| := by rw [kink, abs_div, abs_of_nonneg (Real.sqrt_nonneg δ)]
      rw [h2, h]; simp
    · rw [ite_eq_left h, ite_eq_right (by linarith), add_zero]
  · have : ¬ (Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧ True) := fun h => h1 ⟨h.1, h.2.1⟩
    rw [ite_eq_right this, ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩, ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩,
      add_zero]

/-- **The positive kinks are half of all kinks**, in the mean. -/
theorem kinks_pos_half (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hS : ∀ k ∈ S, Odd k) {M : ℕ}
    (hM : 0 < M) :
    beta δ e S M * (δ * M) = 2 * ∫ g, kinkSum δ g (chain δ e S M g)
      (fun i p j => 0 < kink δ g i p j) ∂gaussLaw ∧
    Integrable (fun g => kinkSum δ g (chain δ e S M g) (fun i p j => 0 < kink δ g i p j))
      gaussLaw ∧ 0 ≤ beta δ e S M ∧ beta δ e S M ≤ 3 := by
  set Kp := fun g => kinkSum δ g (chain δ e S M g) (fun i p j => 0 < kink δ g i p j) with hKp
  set Ka := fun g => kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) with hKa
  have hl : 0 < δ * M := mul_pos hδ (Nat.cast_pos.2 hM)
  have mp : Measurable Kp := kinkPos_measurable δ e S M
  have b1 (g : ℕ → ℝ) : Kp g ≤ 3 * (δ * M) :=
    (kinkSum_mono fun _ _ _ _ => trivial).trans (kinks_le_three hδ he he1 hS M g)
  have b0 (g : ℕ → ℝ) : 0 ≤ Kp g := kinks_nonneg _ _ _ _
  have ip : Integrable Kp gaussLaw := (integrable_const (3 * (δ * M))).mono'
    mp.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (b0 g)]; exact b1 g)
  have hneg : MeasurePreserving (MeasurableEquiv.neg (ℕ → ℝ)) gaussLaw gaussLaw :=
    PriceLimit.neg_law
  have ip' : Integrable (fun g => Kp (-g)) gaussLaw :=
    (integrable_const (3 * (δ * M))).mono' (mp.comp measurable_neg).aestronglyMeasurable
      (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (b0 _)]; exact b1 _)
  have e1 (g : ℕ → ℝ) : Ka g = Kp g + Kp (-g) := by
    rw [hKa, hKp]; dsimp only
    rw [kinks_split, chain_neg]
  have e2 : ∫ g, Kp (-g) ∂gaussLaw = ∫ g, Kp g ∂gaussLaw := hneg.integral_comp' Kp
  have e3 : ∫ g, Ka g ∂gaussLaw = 2 * ∫ g, Kp g ∂gaussLaw := by
    simp only [e1]
    rw [integral_add ip ip', e2]; ring
  have e4 : beta δ e S M * (δ * M) = ∫ g, Ka g ∂gaussLaw := by
    rw [beta, div_mul_cancel₀ _ hl.ne']
  have i1 : 0 ≤ ∫ g, Kp g ∂gaussLaw := integral_nonneg b0
  have iKa : Integrable Ka gaussLaw :=
    (ip.add ip').congr (ae_of_all _ fun g => (e1 g).symm)
  have i2 : ∫ g, Ka g ∂gaussLaw ≤ 3 * (δ * M) := by
    have := integral_mono iKa (integrable_const (3 * (δ * M)))
      fun g => kinks_le_three hδ he he1 hS M g
    simpa using this
  refine ⟨e4.trans e3, ip, ?_, ?_⟩
  · have : 0 ≤ beta δ e S M * (δ * M) := by rw [e4, e3]; positivity
    exact nonneg_of_mul_nonneg_left this hl
  · have : beta δ e S M * (δ * M) ≤ 3 * (δ * M) := by rw [e4]; exact i2
    exact le_of_mul_le_mul_right this hl

end OracleCount.PhiFinite
