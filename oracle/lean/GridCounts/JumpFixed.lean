module
public import GridCounts.PriceBins
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Continuity of the finite Gaussian mean in the price

For oracle/notes/ratio-one-general.md §§1 and 3, hypothesis (J).
Fix the price before taking the full-measure event of uniqueness.
The finite set of path costs preserves strict comparisons near this
price. The resulting neighbourhood can depend on the path and mesh.
-/

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem nearby_optima {S : Set ℝ} {l r : ℝ} (hs : (S ∩ Icc l r).Finite)
    {F : ℝ → ℝ → ℝ → ℝ} (hc : ∀ a b, Continuous (fun t => F t a b)) (β : ℝ) :
    ∀ᶠ t in 𝓝 β, ∀ {x : ℕ → ℝ} {j : ℕ}, x 0 = l → x j = r →
      BestPath S (F t) x j → BestPath S (F β) x j := by
  let A := edgeFamily S l r (fun _ _ => True)
  let C := fun (E : Finset (ℝ × ℝ)) t => ∑ e ∈ E, F t e.1 e.2
  have hfin : A.Finite := edgeFamily_finite hs _
  have hcont (E) : Continuous (C E) := continuous_finsetSum _ fun e _ => hc e.1 e.2
  have h : ∀ᶠ t in 𝓝 β, ∀ E ∈ A, ∀ D ∈ A, C E t ≤ C D t → C E β ≤ C D β := by
    refine (eventually_all_finite hfin).mpr fun E _ =>
      (eventually_all_finite hfin).mpr fun D _ => ?_
    rcases le_or_gt (C E β) (C D β) with h|h
    · exact .of_forall fun _ _ => h
    exact ((hcont D).continuousAt.eventually_lt (hcont E).continuousAt h).mono
      fun _ ht he => (ht.not_ge he).elim
  filter_upwards [h] with t ht x j hl hr hx
  refine ⟨hx.mem,hx.inc,?_⟩
  intro y k hy₀ hyk hm hi
  have h₁ := hx.route hl hr
  have h₂ : Route S l r y k := ⟨hy₀.trans hl,hyk.trans hr,hm,hi⟩
  have he := ht _ ⟨x,j,h₁,trivial,rfl⟩ _ ⟨y,k,h₂,trivial,rfl⟩
  simp only [C,h₁.sum_edges,h₂.sum_edges] at he
  exact he (hx.best y k hy₀ hyk hm hi)

variable {k : ℕ} {u : ℝ}

/-- Almost surely the count is locally constant at any prescribed price. -/
theorem lineBins_locally_constant (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    ∀ᵐ p ∂lineLaw, ∀ᶠ t in 𝓝 β, lineBins k u t p = lineBins k u β p := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hcount : (latticeSites 0 u).Countable := countable_range _
  filter_upwards [uniqueFirst_ae hcount (linePrice u β)] with p hp
  obtain ⟨y,hy₀,hyk,hy⟩ := lineBins_attained hk hu β p
  have h := nearby_optima (F := fun t => fee (linePath p) id (linePrice u t))
    hs (by intro a b; unfold fee linePrice; fun_prop) β
  filter_upwards [h] with t ht
  obtain ⟨x,hx₀,hxj,hx⟩ := lineBins_attained hk hu t p
  have he := congrArg Set.ncard (hp.knots (ht hx₀ hxj hx) hy
    (hx₀.trans hy₀.symm) (hxj.trans hyk.symm))
  rw [(hx.route hx₀ hxj).mono.injOn.ncard_image,(hy.route hy₀ hyk).mono.injOn.ncard_image,
    ncard_Iic_nat,ncard_Iic_nat] at he
  exact Nat.add_right_cancel he

theorem lineBins_mean_continuous (hk : 0 < k) (hu : 0 < u) :
    Continuous (fun β => ∫ p, (lineBins k u β p:ℝ) ∂lineLaw) := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  refine continuous_iff_continuousAt.mpr fun β => continuousAt_of_dominated
    (F := fun t p => (lineBins k u t p : ℝ))
    (.of_forall fun t => (integrable_lineBins hk hu t).aestronglyMeasurable) ?_
    (integrable_const (hs.toFinset.card : ℝ)) ?_
  · refine .of_forall fun t => .of_forall fun p => ?_
    obtain ⟨x,hx₀,hxj,hx⟩ := lineBins_attained hk hu t p
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((hx.route hx₀ hxj).length_le_card hs)
  · filter_upwards [lineBins_locally_constant hk hu β] with p hp
    exact (continuousAt_const (y := (lineBins k u β p:ℝ))).congr
      (hp.mono fun _ he => congrArg Nat.cast he.symm)

end OracleCount.GridCone
