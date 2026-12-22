module

public import Count.Coding
public import Count.Compensated
public import Count.Windows

/-! A single measurable event for all dyadic tests. Rules are fixed
before seeing the data. The curve, resolution, active list and variance
budget can all be chosen after the event has been obtained. -/

open MeasureTheory Real Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

abbrev Rules := ℕ → ℝ → ℝ

def previous (g : Rules) : Rules
  | 0 => fun _ => 0
  | j+1 => g j

def codeRadius (C : ℝ) := 2 * (C+1) + 16

def listExponent (C : ℝ) := 32 * codeRadius C + 17

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C ε y A Q : ℝ} {g : Rules}

/-- The only catalogue probability input. Every word in this hypothesis
is deterministic. It makes no assertion for sample-dependent words. -/
def ListedTail (P : Measure Ω) (Z : Ω → ℝ → ℝ) (τ : Ω → Finset ℝ)
    (g : Rules) (C ε y : ℝ) : Prop :=
  ∀ j k (c : ListCode (codeRadius C) y j k), ∀ v x : ℝ, 0 < v → 0 < x →
    P.real {w | boundary ε v x <
      |realization ε (τ w) (listed (g j) (previous g j) c (Z w))| ∧
      timeVariance (listed (g j) (previous g j) c (Z w)) ≤ v} ≤ 2 * exp (-x)

structure SelectionEvent (z : ℝ → ℝ) (τ : Finset ℝ) (g : Rules) (C ε y : ℝ) : Prop where
  windows : WindowControl z ε y
  catalogue : ∀ j k (c : ListCode (codeRadius C) y j k),
    |realization ε τ (listed (g j) (previous g j) c z)| ≤
      boundary ε (2 * timeVariance (listed (g j) (previous g j) c z) + (1/2:ℝ)^j)
        (y + (listExponent C + 2) * ((k:ℝ) + 1) * (y+j+1))

theorem selection_event {Z : Ω → ℝ → ℝ} {τ : Ω → Finset ℝ}
    (hy : 1 ≤ y) (hC : 1 ≤ C)
    (hw : WindowTail P Z ε) (h : ListedTail P Z τ g C ε y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ ω ∈ G, SelectionEvent (Z ω) (τ ω) g C ε y := by
  have hr : 0 ≤ codeRadius C := by unfold codeRadius; linarith
  obtain ⟨W,hm,hb,hw'⟩ := window_event hw hy
  obtain ⟨F,hf,hp,hs⟩ := entropy_catalogue (P := P) (ε := ε)
    (I := ListCode (codeRadius C) y)
    (fun j _ c w => realization ε (τ w) (listed (g j) (previous g j) c (Z w)))
    (fun j _ c w => timeVariance (listed (g j) (previous g j) c (Z w)))
    hy (by positivity : 0 ≤ 32 * codeRadius C + 17) (listCode_card hr hy) h
  refine ⟨W ∩ F, hm.inter hf, ?_, fun w hω => ⟨hw' w hω.1, fun j k c =>
    hs w hω.2 j k c (timeVariance_mem (fun t _ => listed_abs _ _ _ _ t))⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans ((add_le_add hb hp).trans_eq (by ring))

variable {z u H : ℝ → ℝ} {τ : Finset ℝ} {j : ℕ}

def cellConstant (C A : ℝ) := 1000 * (C+1) * A
def incrementConstant (C A : ℝ) := 44 * cellConstant C A ^ 3

theorem SelectionEvent.apply_code (h : SelectionEvent z τ g C ε y)
    (hC : 1 ≤ C) (hy : 1 ≤ y) (hA : 1 ≤ A) (hQ : 1 ≤ Q)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (he : ε ≤ C * width j)
    (hc : Encodes (codeRadius C) y u z H (g j) (previous g j) j)
    (hcount : CellBudget (cellConstant C A) y Q j (liveList u H j).card)
    (hV : timeVariance H ≤ cellConstant C A * Q * width j) :
    |realization ε τ H| ≤ incrementConstant C A * y^2 * Q^(5/6:ℝ) *
      (1 + (j:ℝ))^3 * ((1/2:ℝ)^(1/6:ℝ))^j := by
  obtain ⟨c, hc⟩ := hc
  have h0 := h.catalogue _ _ c
  rw [realization_congr hτ hc, timeVariance_congr hc] at h0
  have hL : 1000 * (C+1) ≤ cellConstant C A :=
    le_mul_of_one_le_right (by linarith) hA
  apply h0.trans
  apply hcount.bernstein (by linarith) hy hQ _ _ _ hV
  · unfold listExponent codeRadius; linarith
  · unfold listExponent codeRadius; linarith
  · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (width_pos _).le)

/-- Enlarge the common constant to account for rounding the tube radius.
The peak Q itself stays unchanged in the target power. -/
theorem CellBudget.rescale {L : ℝ} {k : ℕ} (h : CellBudget L y (A*Q) j k)
    (hL : 0 ≤ L) (hA : 1 ≤ A) : CellBudget (L*A) y Q j k := by
  obtain ⟨c,hk,hh⟩ := h.byDepth
  refine ⟨c,hk,fun d hd => ?_⟩
  obtain ⟨w,hw,he,ht⟩ := hh d hd
  refine ⟨w,hw,he.trans ?_,ht.trans_eq (by ring)⟩
  have hLA := le_mul_of_one_le_right hL hA
  gcongr

def evaluated (g : Rules) (v : ℕ → ℝ → ℝ) (z : ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  g j (z t - v j t)

def chainValue (ε : ℝ) (τ : Finset ℝ) (g : Rules) (v : ℕ → ℝ → ℝ) (z : ℝ → ℝ) (j : ℕ) :=
  realization ε τ (evaluated g v z j)

variable {v : ℕ → ℝ → ℝ}

theorem SelectionEvent.base (h : SelectionEvent z τ g C ε y)
    (hC : 1 ≤ C) (hy : 1 ≤ y) (hA : 1 ≤ A)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (he : ε ≤ 1)
    (hu : HasEnergyOn u 0 1 1) (hv : Rounded u 0 (v 0))
    (hv0 : ∀ t ∈ Icc (0:ℝ) 1, |v 0 t| ≤ 16*y)
    (hg : RuleBand (g 0) (C * width 0)) :
    |chainValue ε τ g v z 0| ≤ incrementConstant C A * y^2 := by
  have hab (s : ℝ) : |g 0 s| ≤ 1 := by
    rw [abs_of_nonneg (hg.1 s).1]
    exact (hg.1 s).2
  have hL : 64 ≤ cellConstant C A :=
    le_trans (by linarith) (le_mul_of_one_le_right (by linarith : 0 ≤ 1000*(C+1)) hA)
  have hc : Encodes (codeRadius C) y u z (evaluated g v z 0) (g 0) (previous g 0) 0 :=
    encode_base hu hv hy (by unfold codeRadius; linarith) hv0 hab
  have hV := (timeVariance_mem (H := evaluated g v z 0) (fun t _ => hab _)).2
  have hh := h.apply_code hC hy hA le_rfl hτ (by simpa [width] using he.trans hC :
    ε ≤ C * width 0) hc (live_base_budget hu hL hy _) (by
      simp only [width, pow_zero, mul_one]
      exact hV.trans (by linarith))
  simpa [chainValue] using hh

/-- Simultaneous dyadic increment inequality. The curve, approximants,
peak and resolution are universally quantified on the same event. -/
theorem SelectionEvent.increment (h : SelectionEvent z τ g C ε y)
    (hC : 1 ≤ C) (hy : 1 ≤ y) (hA : 1 ≤ A) (hQ : 1 ≤ Q)
    (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (he : ε ≤ 1) (hz : z 0 = 0)
    (hε : ε ≤ C * width (j+1))
    (hu : HasEnergyOn u 0 1 1) (hv : Rounded u (j+1) (v (j+1))) (hv' : Rounded u j (v j))
    (hg : RuleBand (g (j+1)) (C * width (j+1))) (hg' : RuleBand (g j) (C * width j))
    (ht : TimeTube z u (width (j+1)) (A * Q))
    (hi : IntervalIntegrable (evaluated g v z (j+1)) volume 0 1)
    (hi' : IntervalIntegrable (evaluated g v z j) volume 0 1) :
    |chainValue ε τ g v z (j+1) - chainValue ε τ g v z j| ≤
      incrementConstant C A * y^2 * Q^(5/6:ℝ) * (1 + ((j+1:ℕ):ℝ))^3 *
        ((1/2:ℝ)^(1/6:ℝ))^(j+1) := by
  let H := fun t => evaluated g v z (j+1) t - evaluated g v z j t
  have hC0 : 0 ≤ C := by linarith
  have hB : 1 ≤ 2*(C+1) := by linarith
  have hH : SupportedDiff z u (width (j+1)) (2*(C+1)) H := by
    apply SupportedDiff.of_rules (width_pos _).le hC0 hg
    · rw [← width_succ]; exact hg'
    · intro x hx; rw [abs_sub_comm]; exact hv.approx x hx
    · intro x hx; rw [abs_sub_comm, ← width_succ]; exact hv'.approx x hx
  have hc : Encodes (codeRadius C) y u z H (g (j+1)) (previous g (j+1)) (j+1) :=
    encode_increment hu hv hv' hy hB le_rfl (fun _ ht => h.windows.global hy he hz ht)
      (fun t => rfl) hH
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hb := live_budget (D := 240*C) (L := 1000*(C+1)) hu hH ht
    (by linarith) hB (by positivity) (by positivity) hy (by linarith)
    (fun _ hd _ hk _ hx _ ht => h.windows.at_scale hy hC hε hd hk ht hx)
  have hV : timeVariance H ≤ cellConstant C A * Q * width (j+1) := by
    refine (ht.variance (width_pos _).le hB hH).trans ?_
    unfold cellConstant
    have hwidth := width_pos (j+1)
    linarith only [mul_le_mul_of_nonneg_right
      (show 2*(C+1) ≤ 1000*(C+1) by linarith) (by positivity : 0 ≤ A*Q*width (j+1))]
  unfold chainValue
  rw [← realization_sub hi hi']
  exact h.apply_code hC hy hA hQ hτ hε hc (hb.rescale (by linarith) hA) hV

end OracleCount
