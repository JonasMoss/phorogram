module

public import RegularSecond.Aggregate.LineComparison

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

namespace Anchored
open LineSpline
open Spline (menu_ord ord_small)
variable {v : ℝ → ℝ} {C c η : ℝ} {U Ω : Set ℝ} {k : ℕ → ℝ → ℝ → ℝ}


variable {ι : Type} {s : Finset ι} {K : Kernels ι} {n : ℕ}

/-- The selector is evaluated with the original kernels. The measurable
versions cut to the open domain agree on samples from that domain. -/
def Wins (Q : Score) (X : Fin n → ℝ) (m : ℕ) : Prop :=
  m ∈ menu n ∧ ∀ j ∈ menu n, Q n m X ≤ Q n j X

open Classical in
def chooseCount (Q : Score) (X : Fin n → ℝ) :=
  if h : ∃ m, Wins Q X m then Nat.find h else 1

abbrev linePick (s : Finset ι) (K : Kernels ι) (X : Fin n → ℝ) :=
  chooseCount (empiricalLine s K) X

theorem count_spec (Q : Score) (ha : 0 < slopeEnergy v) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Wins Q X (chooseCount Q X) ∧
      ∀ m, Wins Q X m → chooseCount Q X ≤ m := by
  classical
  filter_upwards [ceil_facts ha, near_menu ha, Noise.menu_facts] with n hc hm hp X
  have mem (m : ℕ) : m ∈ Noise.menuF n ↔ m ∈ menu n :=
    Noise.mem_menuF.trans ⟨fun h => h.2, fun h => ⟨hp.2 m h, h⟩⟩
  have hne : (Noise.menuF n).Nonempty := ⟨_, (mem _).mpr (hm _ hc.1)⟩
  have hex : ∃ m, Wins Q X m := by
    obtain ⟨m, h1, h2⟩ := Finset.exists_min_image _ (fun m => Q n m X) hne
    exact ⟨m, (mem m).mp h1, fun k hk => h2 k ((mem _).mpr hk)⟩
  rw [chooseCount, dite_eq_left hex]
  exact ⟨Nat.find_spec hex,fun _ h => Nat.find_min' hex h⟩

theorem count_meas (Q : Score) (ha : 0 < slopeEnergy v)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ m, Measurable (Q n m)) :
    ∀ᶠ n : ℕ in atTop, Measurable (chooseCount Q (n := n)) := by
  classical
  filter_upwards [count_spec Q ha, hQ] with n hn h
  have hex (X : Fin n → ℝ) : ∃ m, Wins Q X m := ⟨_,(hn X).1⟩
  have eq : chooseCount Q (n := n) = fun X => Nat.find (hex X) := by
    funext X
    rw [chooseCount,dite_eq_left (hex X)]
  rw [eq]
  apply measurable_find hex
  intro m
  by_cases hm : m ∈ menu n
  · simp only [Wins, hm, true_and, ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (h m) (h j)
  · simp [Wins, hm]

theorem shifted_score_meas (b : ℝ) (s : Finset ι) (K : Kernels ι)
    (hk : ∀ i ∈ s, Measurable (Function.uncurry (K i n))) (m : ℕ) :
    Measurable (fun X : Fin n → ℝ => ∑ i ∈ s, cvWeight (K i n) X *
      ∫ x, (hist (1 / m) b X x - linePilot (K i n) X x) ^ 2) := by
  apply Finset.measurable_sum
  intro i hi
  have hu := hk i hi
  let g := linePilot (K i n) (n := n)
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry linePilot
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro j _
    exact hu.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  apply Measurable.mul
  · have h1 (j : Fin n) : Measurable fun X : Fin n → ℝ => K i n (X j) (X j) :=
      hu.comp (f := fun X : Fin n → ℝ => (X j,X j)) ((measurable_pi_apply j).prodMk (measurable_pi_apply j))
    have h2 (j : Fin n) : Measurable fun X : Fin n → ℝ => linePilot (K i n) X (X j) :=
      hg.comp (measurable_id.prodMk (measurable_pi_apply j))
    unfold cvWeight
    dsimp only
    fun_prop
  · have hcount : Measurable (Function.uncurry (count (n := n) (1 / m) b)) :=
      measurable_from_prod_countable_left fun j => measurable_count _ _ _ j
    have hhist : Measurable (fun z : (Fin n → ℝ) × ℝ => hist (1 / m) b z.1 z.2) :=
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hcount.comp
        (measurable_fst.prodMk ((measurable_bin (1 / m) b).comp measurable_snd)))).div_const _
    exact (((hhist.sub hg).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable

def Valid (Ω : Set ℝ) (s : Finset ι) (K : Kernels ι) :=
  ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ n, 0 < n → SplineKernel Ω (gap4 c n) (K i n)

theorem selection (D : LineSpline.Dens U f v C) (P : Pair Ω U) (hn : s.Nonempty)
    (hk : Valid Ω s K) :
    (∀ᶠ n : ℕ in atTop, AEMeasurable (linePick s K (n := n)) (sampleLaw f n)) ∧
    ∀ η, 0 < η → Controls f v (empiricalLine s K) η := by
  let J : Kernels ι := fun i n => cut U (K i n)
  have hJ (i) (hi : i ∈ s) : ∃ c, 0 < c ∧ ∀ n, 0 < n → Ker U (gap4 c n) (J i n) := by
    obtain ⟨c,hc,h⟩ := hk i hi
    exact ⟨c,hc,fun n h1 => ker_cut P (by unfold gap4; positivity) (h n h1)⟩
  have eq (n : ℕ) (h1 : 0 < n) (X : Fin n → ℝ) (hx : ∀ j, X j ∈ U) (m) :
      empiricalLine s K n m X = empiricalLine s J n m X := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨c,_,h⟩ := hk i hi
    dsimp only
    rw [crit_cut P (h n h1) hx]
    simp only [J,cvWeight,linePilot,cut_in (hx _) (hx _)]
  constructor
  · have hm : ∀ᶠ n : ℕ in atTop, ∀ m, Measurable (empiricalLine s J n m) := by
      filter_upwards [eventually_gt_atTop 0] with n h1
      apply shifted_score_meas 0
      intro i hi
      obtain ⟨c,hc,h⟩ := hJ i hi
      exact (h n h1).meas P.dom (by unfold gap4; positivity)
    filter_upwards [count_meas _ D.energy_pos hm,eventually_gt_atTop 0,
      count_spec (empiricalLine s K) D.energy_pos, count_spec (empiricalLine s J) D.energy_pos]
      with n h h1 hK hJ'
    apply h.aemeasurable.congr
    filter_upwards [D.ae_mem n] with X hx
    have hw (m) : Wins (empiricalLine s K) X m ↔ Wins (empiricalLine s J) X m := by
      simp only [Wins,eq n h1 X hx]
    exact le_antisymm ((hJ' X).2 _ ((hw _).mp (hK X).1)) ((hK X).2 _ ((hw _).mpr (hJ' X).1))
  · intro η he
    have ht := controls_mix (f := f) (v := v) (η := η) hn
      (fun i n => lineCrit (J i n)) (fun n X i => cvWeight (J i n) X)
      (fun _ _ _ => exp_pos _) (fun i hi => by
        obtain ⟨c,hc,h⟩ := hJ i hi
        exact spline_control D P hc h he)
    obtain ⟨Y,hy,h⟩ := ht
    refine ⟨Y,hy,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with n h2 h1
    filter_upwards [h2,D.ae_mem n] with X hX hx m hm j hj hle
    rw [eq n h1 X hx,eq n h1 X hx] at hle
    exact hX m hm j hj hle

end Anchored
end OracleCount.RegularSecond.Aggregate
