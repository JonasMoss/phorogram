module

public import GridH1.SwingPath

/-! A simultaneous interior bound using the chord through the outer
empirical knots. The mask depends on the line, never on the selected fit. -/
open Set Real MeasureTheory Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

variable {n G Q i l r k : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {a w H A B C lo hi : ℝ} {O : Set ℝ}

def runIndex (X : Fin n → ℝ) (G l r : ℕ) : ChordIndex :=
  ((l,r),gridCum X G l,gridCum X G r)

def trialSites (f : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (n G Q : ℕ) (w H : ℝ)
    (z : ChordIndex) : Finset ℕ :=
  (Finset.range (G+1)).filter fun i : ℕ =>
    let x := (i:ℝ)/G
    let τ := spotClock f A B G
    let F := chordLine G z
    i+2*Q ≤ G ∧ z.1.1 ≤ i ∧ i+2*Q ≤ z.1.2 ∧
    2*w ≤ min (x-(z.1.1:ℝ)/G) ((z.1.2:ℝ)/G-x) ∧
    (∃ y ∈ Icc A B, y ∉ O ∧ |y-x| ≤ w) ∧
    Tracks τ F n Q H i ∧ Tracks τ F n Q H (i+Q)

theorem chord_approx (part : PartitionOn (OnGrid G) P)
    (hx : Reg f X) (hc : Counted f G X) (hn : 0 < n)
    (hA : 0 < A) (hl : A ≤ (l:ℝ)/G) (hr : (r:ℝ)/G ≤ B) (hB : B < 1)
    (hlr : (l:ℝ)/G < (r:ℝ)/G)
    (kl : IsKnot P ((l:ℝ)/G)) (kr : IsKnot P ((r:ℝ)/G))
    {δ : ℝ} (hd : 0 ≤ δ)
    (osc : ∀ y ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G), ∀ z ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G),
      |histogram X P y - histogram X P z| ≤ δ)
    (flat : n*δ*((r:ℝ)/G-(l:ℝ)/G) ≤ H)
    (hil : l ≤ i) (hir : i ≤ r) :
    |lineResidual (spotClock f A B G) (chordLine G (runIndex X G l r)) (times f X) i -
      drift X P ((i:ℝ)/G)| ≤ H := by
  have il := grid_le G hil
  have ir := grid_le G hir
  have e := hc 0 i (Nat.zero_le _)
  rw [gridCum_zero hx.mem,zero_add] at e
  have e0 : spotClock f A B G 0 = gridTime f G 0 := by
    simp [spotClock,gridTime,spotTime,hA.le,prim_zero]
  have eq : countIn (Ico (spotClock f A B G 0) (spotClock f A B G i)) (times f X) =
      gridCum X G i := by
    rw [e0,spotClock_eq hA ⟨hl.trans il,ir.trans hr⟩]
    exact e
  have line : (n:ℝ)*fittedCDF X ((l:ℝ)/G) ((r:ℝ)/G) ((i:ℝ)/G) =
      chordLine G (runIndex X G l r) i := by
    rw [fittedCDF,sampleHeight,leftCDF_gridCum,grid_mass X (hil.trans hir),chordLine,runIndex,edgeLine]
    dsimp only
    have := sub_pos.mpr hlr
    field_simp
  have err := run_chord_error part (fun j => (hx.mem j).1.le) (hA.le.trans hl)
    (hr.trans hB.le) hlr kl kr (fun y hy z hz => osc y ⟨hy.1.le,hy.2⟩ z ⟨hz.1.le,hz.2⟩) ⟨il,ir⟩
  rw [lineResidual,eq,← line,drift,mul_sub,leftCDF_gridCum,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),sub_sub_sub_cancel_left,abs_sub_comm,
    ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg n)).trans (le_trans ?_ flat)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (sub_le_sub ir le_rfl))
    (by positivity)

def interiorSites (f : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ) (P : Bins)
    (G Q l r : ℕ) (w H : ℝ) :=
  (trialSites f A B O n G Q w H (runIndex X G l r)).filter fun i : ℕ =>
    |drift X P ((i:ℝ)/G)| ≤ H

/-- One budget for a whole run. The endpoints, height bound, oscillation
and slope can be chosen after observing the sample. -/
def FewInterior (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G Q k : ℕ) (w H : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ l ≤ G, ∀ r ≤ G, ∀ a C δ : ℝ,
    a ≠ 0 → OracleCount.Calm g a A B O →
    A ≤ (l:ℝ)/G → (r:ℝ)/G ≤ B → (l:ℝ)/G < (r:ℝ)/G →
    IsKnot P ((l:ℝ)/G) → IsKnot P ((r:ℝ)/G) →
    (∀ y ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G), histogram X P y ≤ C) →
    C*((n:ℝ)/G) ≤ n*(|a| *w^2/32) → n*(|a| *w^2/32) ≤ H →
    0 ≤ δ → δ ≤ |a| *w/2048 → n*δ*((r:ℝ)/G-(l:ℝ)/G) ≤ H →
    (∀ y ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G), ∀ z ∈ Ico ((l:ℝ)/G) ((r:ℝ)/G),
      |histogram X P y - histogram X P z| ≤ δ) →
    (interiorSites f A B O X P G Q l r w H).card ≤ k*(2*Q)

theorem SwingTests.interior (hf : Dens f g) (hA : 0 < A) (hB : B < 1)
    (ht : Monotone (spotClock f A B G)) (hn : 0 < n) (hg : 0 < G)
    (hw : 0 < w) (hh : 0 < H) (span : 2*(Q:ℝ)/G ≤ w)
    (hx : Reg f X) (hc : Counted f G X)
    (tests : SwingTests (spotClock f A B G) n G Q k H (trialSites f A B O n G Q w H) (times f X)) :
    FewInterior f g A B O X G Q k w H := by
  intro P fit l hl r hr a C δ ha calm hL hR hlr kl kr height mesh depth hd hδ flat osc
  let z := runIndex X G l r
  let τ := spotClock f A B G
  let F := chordLine G z
  have err (i : ℕ) (h1 : l ≤ i) (h2 : i ≤ r) :
      |lineResidual τ F (times f X) i - drift X P ((i:ℝ)/G)| ≤ H :=
    chord_approx fit.1 hx hc hn hA hL hR hB hlr kl kr hd osc flat h1 h2
  have no (i) (hi : i ∈ trialSites f A B O n G Q w H z)
      (hit : times f X ∈ clockProbe τ (2*H) F i) (sw : times f X ∈ clockSwing τ n Q H i) :
      False := by
    obtain ⟨endpt,hli,hir,far,good,first,second⟩ := (Finset.mem_filter.mp hi).2
    change l ≤ i at hli
    change i+2*Q ≤ r at hir
    have swing := swing_path ht hh hit sw first second
      (fun j h1 h2 => err j (by omega) (by omega)) (by omega) span depth
    exact far.not_gt (swing.edge fit hf (fun j => (hx.mem j).1.le) hn hg ha hw calm good
      (hA.le.trans hL) (hR.trans hB.le) hL hR kl kr ⟨r,hr,rfl⟩
      (fun y hy t ht' => (osc y hy t ht').trans hδ) height mesh)
  refine (Finset.card_le_card ?_).trans
    (tests l hl r hr _ (gridCum_le X G l) _ (gridCum_le X G r) no)
  intro i hi
  obtain ⟨hi,hsmall⟩ := Finset.mem_filter.mp hi
  have h1 : l ≤ i := (Finset.mem_filter.mp hi).2.2.1
  have h2 : i+2*Q ≤ r := (Finset.mem_filter.mp hi).2.2.2.1
  have he := abs_le.mp (err i h1 (by omega))
  have hit : |lineResidual τ F (times f X) i| ≤ 2*H := by
    apply abs_le.mpr
    constructor <;> linarith only [he.1,he.2,(abs_le.mp hsmall).1,(abs_le.mp hsmall).2]
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  simpa only [clockProbe,mem_ofPred_eq,dirCell,ite_true,zero_add,lineResidual,τ,F,z,runIndex] using hit

theorem interior_probability (hf : Dens f g) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ q T : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ T ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ G Q : ℕ, 0 < G → G ≤ n^2 → 0 < Q → ∀ w H : ℝ, 0 < w →
    2*(Q:ℝ)/G ≤ w → T ≤ H → H^2 = (n:ℝ)/G*Q → ∀ O : Set ℝ,
    (iidLaw (densLaw f) n).real {X | ¬ FewInterior f g A B O X G Q (trialBudget q n) w H} ≤ ε := by
  have := hf.prob
  obtain ⟨c,d,hc,_,hd,clock⟩ := spotClock_good hf spot hA hB
  obtain ⟨q,T,hq,hq',hT,prob⟩ := swing_tests_probability hf hc (spot.hi_pos.trans_le hd)
  refine ⟨q,T,hq,hq',hT,fun ε hε => ?_⟩
  filter_upwards [prob ε hε,eventually_gt_atTop 0] with n ev hn G Q hg up hQ w H hw span hh he O
  have clk := clock n G hn hg
  refine le_trans ?_ (ev clk up hQ hh he (trialSites f A B O n G Q w H)
    (fun z i hi => (Finset.mem_filter.mp hi).2.1))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hf.reg n,offTimes_ae hf n G] with X hx off
  intro bad tests
  exact bad (SwingTests.interior hf hA hB clk.mono hn hg hw (by linarith) span hx (off.counted hf) tests)

end OracleCount.GridH1
