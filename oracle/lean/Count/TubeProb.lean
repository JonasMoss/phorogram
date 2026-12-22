module

public import Count.ZoneMax
public import Count.TubeMass
public import Count.TubeSteps

/-! A uniform positive lower bound for following a linear path in a fixed
window, proved using only finitely many Poisson increments. -/

open MeasureTheory Set ProbabilityTheory Real Filter
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n K : ℕ} {T a b y M δ c u x R : ℝ}

theorem zone_mean (hT : 0 < T) (hn : (n:ℝ) = T^3) (ha : 0 ≤ a)
    (hb : 0 < b) (hab : a+b ≤ T) :
    (((n:ℝ≥0) * (uniformTime (zone T a (a+b))).toNNReal : ℝ≥0):ℝ) = T^2*b := by
  have hs : zone T a (a+b) ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc (by positivity) ((div_le_one hT).mpr hab)
  rw [uniformTime, Measure.restrict_apply (show MeasurableSet (zone T a (a+b))
    from measurableSet_Ioc), inter_eq_self_of_subset_left hs, zone, Real.volume_Ioc,
    show (a+b)/T-a/T = b/T by ring]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ b/T),hn]
  field_simp

private theorem tube_step (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ T) (hx : 0 < x)
    (hw : √(2*b*x) ≤ δ/8) (ht : 2*(1/T)*x/3 ≤ δ/8)
    (hp : 2*exp (-x) ≤ c*u/2)
    (hm : ∀ r : ℝ≥0, (r:ℝ) = T^2*b → c*u ≤ (poissonMeasure r).real
      {k : ℕ | |((k:ℝ)-(r:ℝ))/√(r:ℝ) - y/√b| ≤ u}) :
    ∃ E : Set Batch, MeasurableSet[regionField (zone T a (a+b))] E ∧
      c*u/2 ≤ (batchLaw n).real E ∧ ∀ w ∈ E,
        |batchZ n T w (a+b) - batchZ n T w a - y| ≤ u*√b ∧
        ∀ t ∈ Icc a (a+b), |batchZ n T w t - batchZ n T w a| ≤ δ/4 := by
  obtain ⟨E,he,he',hE⟩ := zone_max hT hn ha (by linarith : a < a+b) hab hx
  let A := zone T a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  let r := (n:ℝ≥0) * (uniformTime A).toNNReal
  have hr : (r:ℝ) = T^2*b := zone_mean hT hn ha hb hab
  let B := {k : ℕ | |((k:ℝ)-(r:ℝ))/√(r:ℝ) - y/√b| ≤ u}
  have hB : MeasurableSet B := Set.to_countable B |>.measurableSet
  let F := countIn A ⁻¹' B
  have hf : MeasurableSet[regionField A] F := region_count hA hA Subset.rfl hB
  have hf' : c*u ≤ (batchLaw n).real F := by
    have h := hm r hr
    rw [← show (batchLaw n).map (countIn A) = poissonMeasure r from
      countIn_law uniformTime n hA,measureReal_def, Measure.map_apply (measurable_countIn hA) hB] at h
    exact h
  refine ⟨F ∩ E,hf.inter he,?_,?_⟩
  · have hs : F ⊆ (F ∩ E) ∪ Eᶜ := fun w h => by by_cases hh : w ∈ E <;> simp [hh,h]
    have h := (measureReal_mono (μ := batchLaw n) hs).trans (measureReal_union_le _ _)
    linarith only [h,he',hf',hp]
  · rintro w ⟨hwf,hwe⟩
    refine ⟨?_,fun t ht' => (hE w hwe t ht').trans (by rw [add_sub_cancel_left]; linarith only [hw,ht])⟩
    change |((countIn A w:ℝ)-(r:ℝ))/√(r:ℝ) - y/√b| ≤ u at hwf
    rw [hr,sqrt_mul (sq_nonneg T),sqrt_sq hT.le, ← div_div, ← sub_div,
      abs_div,abs_of_pos (sqrt_pos.mpr hb),div_le_iff₀ (sqrt_pos.mpr hb)] at hwf
    rw [batchZ_inc hT hn (by linarith),add_sub_cancel_left]
    exact hwf

/-- The lower bound and the time threshold work for all positions and
all target increments in a fixed bounded range. -/
theorem linear_tube (hb : 0 < b) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T a y : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 →
      0 ≤ a → a+b ≤ T → |y| ≤ M →
      ∃ E : Set Batch, MeasurableSet[regionField (zone T a (a+b))] E ∧
        q ≤ (batchLaw n).real E ∧ ∀ w ∈ E, LinearTube (batchZ n T w) a b y δ := by
  obtain ⟨c,hc,hprob⟩ := tube_mass (show 0 < M/√b by positivity)
  obtain ⟨K,u,x,hK,hu,hu1,hx,hm,he,hp,hw⟩ := tube_steps_params hb hδ hM hc
  obtain ⟨R,hR⟩ := hprob u hu hu1
  let d := b/K
  have hd : 0 < d := by unfold d; positivity
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk : 0 < (K:ℝ) := by positivity
  refine ⟨(c*u/2)^K,max (R/d) (16*x/δ),by positivity,?_⟩
  intro n T a y hT1 hN hn ha hab hy
  have hT : 0 < T := by linarith
  have hr : R ≤ T^2*d := ((div_le_iff₀ hd).mp (le_trans (le_max_left _ _) hN)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hT1]) hd.le)
  have ht : 2*(1/T)*x/3 ≤ δ/8 := by
    have hh := (div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hN)
    field_simp
    linarith only [hh,hx]
  have hsd : √b ≤ K*√d := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt hb.le,mul_pow,sq_sqrt hd.le]
    unfold d
    field_simp
    exact hK'
  have hy' : |y/K/√d| ≤ M/√b := by
    rw [div_div,abs_div,abs_of_pos (by positivity : 0 < (K:ℝ)*√d)]
    exact (div_le_div_of_nonneg_right hy (by positivity)).trans (div_le_div_of_nonneg_left hM.le (by positivity) hsd)
  let t (i : Fin K) := a+d*i.val
  have ht0 (i) : a ≤ t i := le_add_of_nonneg_right (by positivity)
  have ht1 (i : Fin K) : t i+d ≤ a+b := by
    have h : (i.val:ℝ)+1 ≤ K := by exact_mod_cast i.isLt
    have heq : d*(K:ℝ) = b := div_mul_cancel₀ _ hk.ne'
    unfold t
    linarith only [heq,mul_le_mul_of_nonneg_left h hd.le]
  choose E hE hmE hgood using fun i => tube_step hT hn (ha.trans (ht0 i)) hd
    ((ht1 i).trans hab) (by linarith only [hx] : 0 < x) hw ht hp
    (fun r hr' => hR r _ (by rw [hr']; exact hr) hy')
  let A (i) := zone T (t i) (t i+d)
  have hA (i) : MeasurableSet (A i) := measurableSet_Ioc
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    have aux {i j : Fin K} (hij : i < j) : Disjoint (A i) (A j) := by
      apply Ioc_disjoint_Ioc_of_le
      apply div_le_div_of_nonneg_right _ hT.le
      unfold t
      have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
      linarith only [mul_le_mul_of_nonneg_left h hd.le]
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h => aux h) (fun h => (aux h).symm)
  have hs (i) : A i ⊆ zone T a (a+b) := Ioc_subset_Ioc
    (div_le_div_of_nonneg_right (ht0 i) hT.le) (div_le_div_of_nonneg_right (ht1 i) hT.le)
  refine ⟨⋂ i, E i,region_iInter hA measurableSet_Ioc hs hE,?_,?_⟩
  · rw [batchLaw,region_prod n hA hdis hE]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity)
        (fun i _ => hmE i)
  · intro w h
    apply linearTube_steps hK hb hδ ((div_le_div_of_nonneg_right hy hk.le).trans hm)
    intro i
    obtain ⟨h₁,h₂⟩ := hgood i w (mem_iInter.mp h i)
    exact ⟨h₁.trans he,h₂⟩

end OracleCount
