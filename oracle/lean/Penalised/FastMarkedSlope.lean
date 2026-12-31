module
public import Penalised.FastMarkedWindow
import Mathlib.Tactic

/-! Weighting the short-bin count on an entire slope, including its boundary strips. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedSlope
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate RawLattice EndpointGrid MarkedTransfer MarkedMean
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ s α p q ε : ℝ} {J : Set ℝ}
  {N : ℕ → ℕ} {V Y W Z : ℕ → ℝ}

theorem covers_slope (reg : Regime atTop N V Y W) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (ha : 0 ≤ α) (hz : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (hs : 0 < s) (hp : 0 ≤ p) (hq : q ≤ 1) (hf : ShapeSeparation.Steep f p q s)
    (hj : Ioo p q ⊆ J) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ m : ℕ → ℝ, Tendsto (fun i => Y i*V i*m i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, Cover f (fun x => (f x)^γ) (N i) (Icc p q) J (W i) (Y i)
        (V i) α (Z i) T γ (ε*(3+U^γ)) (m i) := by
  obtain ⟨B,hB,C,hC,hsites⟩ := MarkedWindow.uniform reg P hg ha hz hs hp hq hf hj he
  refine ⟨fun i => 2*(B/1+3)+(1/(Y i*1)+3)*(C/V i^6),?_,?_⟩
  · have ht := ((RawRate.hL_zero reg).mul_const (2*(B/1+3))).add
      (RawRate.tile_zero reg zero_lt_one C 1)
    simp only [zero_mul,zero_add,mul_one] at ht
    simpa only [mul_add,mul_one] using ht
  have := P.dens.prob
  filter_upwards [hsites,reg.pos,reg.level.eventually (eventually_ge_atTop 1)] with i hi hh hl
  let S := active (Y i) 1 p q
  let G := eligible (Y i) 1 0 p q B
  let a := RawClip.a (Y i) 1 0 p
  let c := RawClip.b (Y i) 1 0 q
  choose! E hE hgood using hi
  let F := fun k => if k ∈ G then E k else univ
  refine ⟨S,a,c,F,?_,?_,?_⟩
  · simpa only [mul_one] using RawClip.tiles_on hh zero_lt_one hp hq
      (one_le_pow₀ hl (n := 3)) P.nn (fun x hx y hy =>
        P.lip x (Icc_subset_Icc hp hq hx) y (Icc_subset_Icc hp hq hy)) 0 S
  · rw [← Finset.sum_sdiff (eligible_subset hh zero_lt_one hB.le p q)]
    apply add_le_add
    · refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ))
        (fun _ _ => measureReal_le_one)) ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact boundary_bound hh zero_lt_one hB.le p q
    refine le_trans (Finset.sum_le_sum (g := fun _ => C/V i^6) (fun k hk => ?_)) ?_
    · unfold F
      rw [ite_eq_left (show k ∈ G from hk)]
      exact hE k hk
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (eligible_card hh zero_lt_one 0 p q B) (by positivity)
  intro X D hd e he' hn
  obtain ⟨hd',hs',hx⟩ := MarkedBase.mem_bins.mp he'
  obtain ⟨k,hk,ht⟩ := covers hh zero_lt_one hp hq hx
  have hX : X ∉ F k := fun h => hn (Finset.mem_filter.mpr ⟨hd',k,
    RawSparse.mem_failed.mpr ⟨hk,h⟩,ht.2,ht.1.trans (hd.valid.1.proper _ hd').2.1.le⟩)
  by_cases h : k ∈ G
  · rw [show F k = E k from ite_eq_left h] at hX
    exact hgood k h X hX D hd e hd' hs' ht
  simp [F,h] at hX

theorem approximation (reg : Regime atTop N V Y W) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (ha : 0 ≤ α) (hz : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (hs : 0 < s) (hp : 0 ≤ p) (hq : q ≤ 1) (hf : ShapeSeparation.Steep f p q s)
    (hJ : MeasurableSet J) (hj : Ioo p q ⊆ J) (hj' : J ⊆ Icc p q)
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (Z i) X) (fit i X)) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ r : ℕ → ℝ, Tendsto (fun i => V i*r i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, |expected γ f (data f (N i)) (fit i) (Y i) (V i) J -
        Y i*countMean (data f (N i)) (fit i) (Y i) (V i) (Icc p q) (fun x => (f x)^γ)| ≤
          spread γ f (data f (N i)) (fit i) (Y i) (V i) (Icc p q) J (fun x => (f x)^γ) ∧
        spread γ f (data f (N i)) (fit i) (Y i) (V i) (Icc p q) J (fun x => (f x)^γ) ≤
        ε*(3+U^γ)*(Y i*countMean (data f (N i)) (fit i) (Y i) (V i) (Icc p q)
          (fun _ => 1)) + r i := by
  obtain ⟨m,hm,hc⟩ := covers_slope reg P hg ha hz hs hp hq hf hj he
  have hU := P.pos.trans_le P.ordered
  have hε := he.1
  refine transfer reg P hg ha hz measurableSet_Icc hJ hj' (P.dens.cont.measurable.pow_const γ)
    ?_ (by positivity) hm hc obs hfit
  intro x hx
  have hi := Icc_subset_Icc hp hq hx
  have hn := (P.positive x hi).le
  rw [abs_of_nonneg (rpow_nonneg hn γ)]
  exact rpow_le_rpow hn (P.upper x hi) hg

end OracleCount.Penalised.Extreme.Fast.MarkedSlope
