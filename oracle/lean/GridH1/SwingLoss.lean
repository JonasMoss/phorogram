module

public import GridH1.SwingRun
public import GridH1.FitError

/-! The union of all runs pays for steep windows only once. -/
open Set Real MeasureTheory Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

variable {n G Q i l r k : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {a w H A B C lo hi : ℝ} {O : Set ℝ}

private theorem tracks_of_error {j : ℕ} {F : ℕ → ℝ}
    (hf : Dens f g) (part : PartitionOn (OnGrid G) P)
    (hx : Reg f X) (hc : Counted f G X) (hn : 0 < n)
    (hA : 0 < A) (hl : A ≤ (j:ℝ)/G) (hr : ((j+Q:ℕ):ℝ)/G ≤ B) (hB : B < 1)
    (err : ∀ t, j ≤ t → t ≤ j+Q →
      |lineResidual (spotClock f A B G) F (times f X) t - drift X P ((t:ℝ)/G)| ≤ H)
    (small : |fitErr f X P ((j:ℝ)/G) (((j+Q:ℕ):ℝ)/G)| ≤ 2*H) :
    Tracks (spotClock f A B G) F n Q H j := by
  have hj := grid_le G (Nat.le_add_right j Q)
  have h1 := drift_part part hf.cont X (hA.le.trans hl) hj (hr.trans hB.le)
  have h2 (t : ℕ) (ht : j ≤ t) (hu : t ≤ j+Q) :
      |n*leftCDF X ((t:ℝ)/G) - F t - drift X P ((t:ℝ)/G)| ≤ H := by
    have eq := hc 0 t (Nat.zero_le _)
    rw [gridCum_zero hx.mem,zero_add] at eq
    have e0 : spotClock f A B G 0 = gridTime f G 0 := by
      simp [spotClock,gridTime,spotTime,hA.le,prim_zero]
    have e := err t ht hu
    rw [lineResidual,e0,spotClock_eq hA ⟨hl.trans (grid_le G ht),(grid_le G hu).trans hr⟩,eq] at e
    rw [leftCDF_gridCum,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact e
  have u := abs_le.mp (h2 j le_rfl (Nat.le_add_right _ _))
  have v := abs_le.mp (h2 _ (Nat.le_add_right _ _) le_rfl)
  rw [Tracks,spotClock_eq hA ⟨hl.trans hj,hr⟩,spotClock_eq hA ⟨hl,hj.trans hr⟩,gridTime,gridTime]
  apply abs_le.mpr
  constructor <;> linarith only [h1,u.1,u.2,v.1,v.2,(abs_le.mp small).1,(abs_le.mp small).2]

theorem tracks_pair (hf : Dens f g) (part : PartitionOn (OnGrid G) P)
    (hx : Reg f X) (hc : Counted f G X) (hn : 0 < n) (hg : 0 < G) (hq : 0 < Q)
    (hh : 0 < H) (he : H^2 = (n:ℝ)/G*Q)
    (hA : 0 < A) (hl : A ≤ (l:ℝ)/G) (hr : (r:ℝ)/G ≤ B) (hB : B < 1)
    (hlr : (l:ℝ)/G < (r:ℝ)/G)
    (kl : IsKnot P ((l:ℝ)/G)) (kr : IsKnot P ((r:ℝ)/G))
    {δ : ℝ} (hd : 0 ≤ δ)
    (osc : ∀ y ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G), ∀ z ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G),
      |histogram X P y - histogram X P z| ≤ δ)
    (flat : n*δ*((r:ℝ)/G-(l:ℝ)/G) ≤ H)
    (hil : l ≤ i) (hir : i+2*Q ≤ r) (hrg : r ≤ G) (ok : i ∉ steepAt f X P G (2*Q)) :
    let τ := spotClock f A B G
    let F := chordLine G (runIndex X G l r)
    Tracks τ F n Q H i ∧ Tracks τ F n Q H (i+Q) := by
  intro τ F
  have endpt := hir.trans hrg
  have low : (n:ℝ)*(∑ j ∈ Finset.range (2*Q), cellErr f X P G (i+j)) ≤ 1 :=
    le_of_not_gt fun h => ok (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),endpt,h⟩)
  have one (j : ℕ) (h1 : i ≤ j) (h2 : j+Q ≤ i+2*Q) : Tracks τ F n Q H j := by
    refine tracks_of_error hf part hx hc hn hA (hl.trans (grid_le G (by omega)))
      ((grid_le G (by omega)).trans hr) hB (fun t ht hu =>
        chord_approx part hx hc hn hA hl hr hB hlr kl kr hd osc flat (by omega) (by omega)) ?_
    have h := fitErr_sq (X := X) part hf.cont hg endpt (grid_le G h1)
      (grid_le G (Nat.le_add_right j Q)) (grid_le G h2)
    have e : (n:ℝ)/G*((2*Q:ℕ):ℝ) = 2*H^2 := by rw [he]; push_cast; ring
    rw [e] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [h,mul_le_mul_of_nonneg_left low (sq_nonneg H),sq_nonneg H]
  exact ⟨one i le_rfl (by omega),one (i+Q) (by omega) (by omega)⟩

/-- A selected set inside one run. No condition on the future empirical
increments or the chord's agreement with the target is imposed. -/
def RunSelection (g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (P : Bins) (G : ℕ) (w H margin : ℝ) (S : Finset ℕ) : Prop :=
  S = ∅ ∨ ∃ l ≤ G, ∃ r ≤ G, ∃ a C δ : ℝ,
    a ≠ 0 ∧ OracleCount.Calm g a A B O ∧
    A ≤ (l:ℝ)/G ∧ (r:ℝ)/G ≤ B ∧ (l:ℝ)/G < (r:ℝ)/G ∧
    IsKnot P ((l:ℝ)/G) ∧ IsKnot P ((r:ℝ)/G) ∧
    (∀ y ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G), histogram X P y ≤ C) ∧
    C*((n:ℝ)/G) ≤ n*(|a| *w^2/32) ∧ n*(|a| *w^2/32) ≤ H ∧
    0 ≤ δ ∧ δ ≤ |a| *w/2048 ∧ n*δ*((r:ℝ)/G-(l:ℝ)/G) ≤ H ∧
    (∀ y ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G), ∀ z ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G),
      |histogram X P y - histogram X P z| ≤ δ) ∧
    ∀ i ∈ S, let x := (i:ℝ)/G
      margin ≤ min (x-(l:ℝ)/G) ((r:ℝ)/G-x) ∧ |drift X P x| ≤ H ∧
      ∃ y ∈ Icc A B, y ∉ O ∧ |y-x| ≤ w

theorem FewInterior.selection (event : FewInterior f g A B O X G Q k w H)
    (hf : Dens f g) (fit : GridFit f X G P)
    (hx : Reg f X) (hc : Counted f G X) (hn : 0 < n) (hg : 0 < G) (hq : 0 < Q)
    (hh : 0 < H) (he : H^2 = (n:ℝ)/G*Q)
    (hA : 0 < A) (hB : B < 1) (hw : 0 < w) (span : 2*(Q:ℝ)/G ≤ w)
    {S : Finset ℕ} (sel : RunSelection g A B O X P G w H (2*w) S) :
    (S \ steepAt f X P G (2*Q)).card ≤ k*(2*Q) := by
  rcases sel with hs|⟨l,hl,r,hr,a,C,δ,ha,calm,hL,hR,hlr,kl,kr,height,mesh,depth,hd,hδ,
    flat,osc,sites⟩
  · simp [hs]
  refine (Finset.card_le_card ?_).trans
    (event P fit l hl r hr a C δ ha calm hL hR hlr kl kr height mesh depth hd hδ flat osc)
  intro i hi
  obtain ⟨hi,ok⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨far,small,good⟩ := sites i hi
  obtain ⟨left,right⟩ := le_min_iff.mp far
  have hg' : (0:ℝ) < G := by positivity
  have hli : l ≤ i := by
    have e : (l:ℝ)/G ≤ (i:ℝ)/G := by linarith
    exact_mod_cast (div_le_div_iff_of_pos_right hg').mp e
  have hir : i+2*Q ≤ r := by
    have e : ((i+2*Q:ℕ):ℝ)/G ≤ (r:ℝ)/G := by
      push_cast
      rw [add_div]
      linarith
    exact_mod_cast (div_le_div_iff_of_pos_right hg').mp e
  have pair := tracks_pair hf fit.1 hx hc hn hg hq hh he hA hL hR hB hlr kl kr hd osc flat hli hir hr ok
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    hir.trans hr,hli,hir,far,good,pair⟩,small⟩

/-- The index set may depend on the sample and the fit. -/
def RunInteriors (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G Q k : ℕ) (w H : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ (I : Finset ℕ) (S : ℕ → Finset ℕ),
    (∀ j ∈ I, RunSelection g A B O X P G w H (2*w) (S j)) →
    ((I.biUnion S).card:ℝ) ≤ 2*Q*(I.card*(k:ℝ) + n*lossOf f X P)

theorem run_interiors_probability (hf : Dens f g) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ q T : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ T ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ G Q : ℕ, 0 < G → G ≤ n^2 → 0 < Q → ∀ w H : ℝ, 0 < w →
    2*(Q:ℝ)/G ≤ w → T ≤ H → H^2 = (n:ℝ)/G*Q → ∀ O : Set ℝ,
    (iidLaw (densLaw f) n).real {X | ¬ RunInteriors f g A B O X G Q (trialBudget q n) w H} ≤ ε := by
  have := hf.prob
  obtain ⟨q,T,hq,hq',hT,prob⟩ := interior_probability hf spot hA hB
  refine ⟨q,T,hq,hq',hT,fun ε hε => ?_⟩
  filter_upwards [prob ε hε,eventually_gt_atTop 0] with n ev hn G Q hg up hQ w H hw span hh he O
  refine le_trans ?_ (ev G Q hg up hQ w H hw span hh he O)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hf.reg n,offTimes_ae hf n G] with X hx off
  intro bad event
  apply bad
  intro P fit I S sel
  let E := steepAt f X P G (2*Q)
  let F (i : ℕ) := S i \ E
  have one (j) (hj : j ∈ I) : (F j).card ≤ trialBudget q n*(2*Q) :=
    FewInterior.selection event hf fit hx (off.counted hf) hn hg hQ (by linarith) he
      hA hB hw span (sel j hj)
  have sub : I.biUnion S ⊆ E ∪ I.biUnion F := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    by_cases h : i ∈ E
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_sdiff.mpr ⟨hij,h⟩⟩)
  have hc : (I.biUnion S).card ≤ E.card + I.card*(trialBudget q n*(2*Q)) := by
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans ((Finset.sum_le_sum one).trans_eq ?_)) _))
    simp
  have real := (Nat.cast_le (α := ℝ)).mpr hc
  have total : (E.card:ℝ) ≤ ((2*Q:ℕ):ℝ)*(n*lossOf f X P) := steepAt_card fit.1 hf.cont hg _
  push_cast at real total
  linarith only [real,total]

end OracleCount.GridH1
