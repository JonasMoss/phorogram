module
public import GridCounts.StableBlockEvent
public import GridCounts.StableBlockCount
import Mathlib.Tactic

/-! # Expected contact counts in the two strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Almost surely all witnessing routes agree up to their final knot.
Count distinct active sites on that route and integrate the resulting
bound for the wider strip.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.BlockSpec
open OracleCount.Penalised.Local

variable {P : BlockSpec} {k j : ℕ} {x : ℕ → ℝ} {p : Path × Path}

theorem sites_subset_active (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j)
    (hb : BestPath (latticeSites 0 P.u) (fee (linePath p) id 0) x j) (s : ℕ) (h : ℝ) :
    P.sites (linePath p) x j s h ⊆ activeSites k P.hu (P.event k s h) p := by
  intro z hz
  refine mem_filter.mpr ⟨?_,x,j,hx,hb,hz⟩
  obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
  obtain ⟨v,_,hv,hs,h₁,h₂,_⟩ := points_mem hzi
  have hvj := hv.trans_le (mem_filter.mp hi).2.1
  exact (sampleSites_finite 0 0 (P.u*k) P.hu).mem_toFinset.mpr
    ⟨hs,(hx.site hvj.le).2.1.trans h₁.le,h₂.le.trans (hx.site hvj).2.2⟩

theorem active_eq (hf : uniqueFirst (latticeSites 0 P.u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j)
    (hb : BestPath (latticeSites 0 P.u) (fee (linePath p) id 0) x j) (s : ℕ) (h : ℝ) :
    activeSites k P.hu (P.event k s h) p = P.sites (linePath p) x j s h := by
  refine Subset.antisymm ?_ (P.sites_subset_active hx hb s h)
  intro z hz
  obtain ⟨_,y,m,hy,hby,hzy⟩ := mem_filter.mp hz
  obtain ⟨rfl,he⟩ := hf.route_eq hx hy hb hby
  rwa [P.sites_congr s h he]

theorem mass_zero (P : BlockSpec) (k : ℕ) : P.mass k 0 P.H = 0 := by
  refine sum_eq_zero fun z _ => ?_
  have he : P.event k 0 P.H z = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨x,j,_,_,hz⟩
    obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
    obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hi
    exact (card_pos.mpr ⟨z,hzi⟩).ne' hc
  simp [he]

theorem mass_integral (P : BlockSpec) (k s : ℕ) (h : ℝ) :
    let N := fun p => ((activeSites k P.hu (P.event k s h) p).card:ℝ)
    Integrable N lineLaw ∧ (∫ p, N p ∂lineLaw) = P.mass k s h := by
  let f z := (P.event k s h z).indicator (fun _ => (1:ℝ))
  have hi (z : ℝ) (_ : z ∈ stableGrid k P.hu) : Integrable (f z) lineLaw :=
    (integrable_const _).indicator (P.measurableSet_event k s h z)
  have he : (fun p => ((activeSites k P.hu (P.event k s h) p).card:ℝ)) =
      fun p => ∑ z ∈ stableGrid k P.hu, f z p := by
    funext p
    simp [activeSites,f,Set.indicator]
  dsimp only
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun z _ => integral_indicator_one (P.measurableSet_event k s h z)

private theorem sites_wide_le (hd : 0 < P.d) (hJ : 0 < P.J) (hc : 0 ≤ P.cap)
    (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j) (W : ℝ → ℝ) (s : ℕ) :
    ((P.sites W x j s P.wide).card:ℝ) ≤
      (P.cap / P.J + P.d + P.d * ((P.sites W x j s P.H).card:ℝ)) * ((3*(P.n:ℝ)+1)*P.B) := by
  have hw := (Nat.cast_le (α := ℝ)).mpr (P.wide_le W x j s)
  push_cast at hw
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  cases s with
  | zero => exact (level_zero_le hd hJ hc W x j).trans (le_add_of_nonneg_right (by positivity))
  | succ s =>
    have hs := (Nat.cast_le (α := ℝ)).mpr (level_le hx W s)
    rw [Nat.cast_mul] at hs
    exact hs.trans (le_add_of_nonneg_left (by positivity))

theorem mass_wide_le (hk : 0 < k) (hd : 0 < P.d) (hJ : 0 < P.J) (hc : 0 ≤ P.cap) (s : ℕ) :
    P.mass k s P.wide ≤ (P.cap / P.J + P.d + P.d * P.mass k s P.H) * ((3*(P.n:ℝ)+1)*P.B) := by
  obtain ⟨hi,he⟩ := P.mass_integral k s P.wide
  obtain ⟨hi',he'⟩ := P.mass_integral k s P.H
  rw [← he,← he']
  have hmul := hi'.const_mul (P.d:ℝ)
  have hconst := integrable_const (μ := lineLaw) (P.cap / P.J + P.d)
  refine (integral_mono_ae hi ((hconst.add hmul).mul_const ((3*(P.n:ℝ)+1)*P.B)) ?_).trans_eq ?_
  · have hcount : (latticeSites 0 P.u).Countable := Set.countable_range _
    filter_upwards [uniqueFirst_ae hcount 0] with p hf
    obtain ⟨x,h₀,hr,hb⟩ := lineBins_attained hk P.hu 0 p
    rw [show linePrice P.u 0 = 0 by simp [linePrice]] at hb
    have hx := hb.route h₀ hr
    simp only [Pi.add_apply,active_eq (P := P) hf hx hb]
    exact sites_wide_le hd hJ hc hx (linePath p) s
  · simp only [Pi.add_apply,integral_mul_const,integral_add hconst hmul,integral_const_mul]
    simp

end OracleCount.GridCone.BlockSpec
