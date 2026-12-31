module
import Mathlib.Order.Interval.Set.Nat
public import GridCounts.PriceScalePath
import Mathlib.Tactic

/-! # Joint continuity of finite Gaussian means in mesh and price

For oracle/notes/ratio-one-general.md §1, (J). Dilate the lattice at a
nearby mesh v back to the original mesh u, keeping all competitors on
one fixed grid. Brownian path continuity then applies to each finite
cost comparison.
-/

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem finite_nearby_optima {ι : Type*} [TopologicalSpace ι]
    {S : Set ℝ} {l r : ℝ} (hs : (S ∩ Icc l r).Finite)
    {F : ι → ℝ → ℝ → ℝ} (β : ι) (hc : ∀ a b, ContinuousAt (fun t => F t a b) β) :
    ∀ᶠ t in 𝓝 β, ∀ {x : ℕ → ℝ} {j : ℕ}, x 0 = l → x j = r →
      BestPath S (F t) x j → BestPath S (F β) x j := by
  let A := edgeFamily S l r (fun _ _ => True)
  let C := fun (E : Finset (ℝ × ℝ)) t => ∑ e ∈ E, F t e.1 e.2
  have hfin : A.Finite := edgeFamily_finite hs _
  have hcont (E) : ContinuousAt (C E) β :=
    tendsto_finsetSum (f := fun (e : ℝ × ℝ) t => F t e.1 e.2)
      (a := fun e => F β e.1 e.2) E fun e _ => hc e.1 e.2
  have h : ∀ᶠ t in 𝓝 β, ∀ E ∈ A, ∀ D ∈ A, C E t ≤ C D t → C E β ≤ C D β := by
    refine (eventually_all_finite hfin).mpr fun E _ =>
      (eventually_all_finite hfin).mpr fun D _ => ?_
    rcases le_or_gt (C E β) (C D β) with h|h
    · exact .of_forall fun _ _ => h
    exact ((hcont D).eventually_lt (hcont E) h).mono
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

private def fixedFee (u β : ℝ) (p : Path × Path) (t : ℝ × ℝ) (a b : ℝ) :=
  let d := t.1 / u
  if a < b then
    (linePath p (d*b) - linePath p (d*a))^2 / (d*b-d*a) + (d*b-d*a)^3/12 +
      linePrice t.1 t.2
  else fee (linePath p) id (linePrice u β) a b

private theorem fixedFee_center (hu : 0 < u) (β : ℝ) (p : Path × Path) :
    fixedFee u β p (u,β) = fee (linePath p) id (linePrice u β) := by
  funext a b
  by_cases h : a < b
  · simp [fixedFee,h,div_self hu.ne',fee,energy,targetBias_id h]
  · simp [fixedFee,h]

private theorem fixedFee_continuous (hu : 0 < u) (β : ℝ) (p : Path × Path) (a b : ℝ) :
    ContinuousAt (fun t => fixedFee u β p t a b) (u,β) := by
  by_cases h : a < b
  · have hd : u/u*b-u/u*a ≠ 0 := by simpa [div_self hu.ne'] using (sub_pos.mpr h).ne'
    simp only [fixedFee,ite_eq_left h,linePath,linePrice]
    fun_prop (disch := first | exact hd | positivity)
  · simpa only [fixedFee,ite_eq_right h] using
      (continuousAt_const (x := (u,β)) (y := fee (linePath p) id (linePrice u β) a b))

private theorem fixedFee_attained (hk : 0 < k) (hu : 0 < u) (β : ℝ)
    (p : Path × Path) {t : ℝ × ℝ} (ht : 0 < t.1) :
    ∃ x, x 0 = 0 ∧ x (lineBins k t.1 t.2 p) = u*k ∧
      BestPath (latticeSites 0 u) (fixedFee u β p t) x (lineBins k t.1 t.2 p) := by
  have hd := div_pos ht hu
  have he : leastBins (latticeSites 0 u) (fixedFee u β p t) 0 (u*k) =
      lineBins k t.1 t.2 p := by
    refine leastBins_dilation hd one_pos ?_ ?_ ?_
    · rw [← mul_assoc,div_mul_cancel₀ _ hu.ne']
    · intro a
      simp only [latticeSites,mem_range,zero_add]
      refine exists_congr fun i => ?_
      rw [← mul_right_inj' hd.ne',← mul_assoc,div_mul_cancel₀ _ hu.ne']
    intro a _ b _ hab
    simp only [fixedFee,ite_eq_left hab,one_mul,fee,energy,
      targetBias_id (mul_lt_mul_of_pos_left hab hd)]
  rw [← he]
  exact leastBins_attained _ ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity) (sampleSites_finite _ _ _ hu)

theorem lineBins_jointly_constant (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    ∀ᵐ p ∂lineLaw, ∀ᶠ t : ℝ × ℝ in 𝓝 (u,β), lineBins k t.1 t.2 p = lineBins k u β p := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hcount : (latticeSites 0 u).Countable := countable_range _
  filter_upwards [uniqueFirst_ae hcount (linePrice u β)] with p hp
  obtain ⟨y,hy₀,hyk,hy⟩ := lineBins_attained hk hu β p
  have hc := finite_nearby_optima hs (u,β) (fixedFee_continuous hu β p)
  have hpos : ∀ᶠ t : ℝ × ℝ in 𝓝 (u,β), 0 < t.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hu)
  filter_upwards [hc,hpos] with t ht ht'
  obtain ⟨x,hx₀,hxj,hx⟩ := fixedFee_attained hk hu β p ht'
  have hopt := ht hx₀ hxj hx
  rw [fixedFee_center hu] at hopt
  have he := congrArg Set.ncard (hp.knots hopt hy (hx₀.trans hy₀.symm) (hxj.trans hyk.symm))
  rw [(hx.route hx₀ hxj).mono.injOn.ncard_image,(hy.route hy₀ hyk).mono.injOn.ncard_image,
    ncard_Iic_nat,ncard_Iic_nat] at he
  exact Nat.add_right_cancel he

theorem lineBins_mean_joint (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    ContinuousAt (fun t : ℝ × ℝ => ∫ p, (lineBins k t.1 t.2 p:ℝ) ∂lineLaw) (u,β) := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hpos : ∀ᶠ t : ℝ × ℝ in 𝓝 (u,β), 0 < t.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hu)
  refine continuousAt_of_dominated (F := fun (t : ℝ × ℝ) (p : Path × Path) => (lineBins k t.1 t.2 p : ℝ))
    (hpos.mono fun t ht => (integrable_lineBins hk ht t.2).aestronglyMeasurable) ?_
    (integrable_const (hs.toFinset.card : ℝ)) ?_
  · filter_upwards [hpos] with t ht
    refine .of_forall fun p => ?_
    obtain ⟨x,hx₀,hxj,hx⟩ := fixedFee_attained hk hu β p ht
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((hx.route hx₀ hxj).length_le_card hs)
  · filter_upwards [lineBins_jointly_constant hk hu β] with p hp
    exact (continuousAt_const (y := (lineBins k u β p:ℝ))).congr
      (hp.mono fun _ he => congrArg Nat.cast he.symm)

theorem lineBins_locally_constant (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    ∀ᵐ p ∂lineLaw, ∀ᶠ t in 𝓝 β, lineBins k u t p = lineBins k u β p := by
  have hc : Continuous (fun b : ℝ => (u,b)) := by fun_prop
  filter_upwards [lineBins_jointly_constant hk hu β] with p hp
  exact hc.continuousAt.eventually hp

theorem lineBins_mean_continuous (hk : 0 < k) (hu : 0 < u) :
    Continuous (fun β => ∫ p, (lineBins k u β p:ℝ) ∂lineLaw) := by
  have hc : Continuous (fun b : ℝ => (u,b)) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun β =>
    (lineBins_mean_joint hk hu β).comp hc.continuousAt

end OracleCount.GridCone
