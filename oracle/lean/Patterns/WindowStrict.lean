module
public import Patterns.WindowCharge
import Mathlib.Tactic

/-! # The visibility criterion for finite recursive menus

See oracle/notes/split-patterns.md, Theorem 10. A single invisible
partition gives a uniform saving on activating its graft. The same
positive gap works at every phase of the Brownian profile.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

/-- It suffices to separate the target at windows reachable by old splits.
The competitor can use any old tree on the same root. See §8. -/
theorem forces_at [Nonempty ι] {σ : ℝ} (hσ : 0 < σ)
    (miss : ∀ L a s, 0 ≤ a → a+s ≤ L → 0 < s → Reach S 0 L a (a+s) →
      ∀ t : PTree S, ¬ Match (u.marks 0 1) (clipMarks (t.marks ((0-a)/s) ((L-a)/s))) σ)
    (hf : Fine S η) (hη : η ≤ 1) :
    ∃ A > (0:ℝ), ∃ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ g > (0:ℝ), Forces S u η A 12 ε δ g := by
  obtain ⟨A,hA,δ,hδ,g,hg,hgap⟩ := capped_of_mismatch S u hσ hf.pos
  let k := min (1/24) (g/640)
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have hk' : k ≤ 1/24 := min_le_left _ _
  obtain ⟨ε,he,hcheap⟩ := cheap hf hη u hk
  refine ⟨A,hA,ε,he,δ,hδ,g/2,half_pos hg,?_⟩
  intro L n hL w hflat
  have hc := hcheap n w hflat
  obtain ⟨a,s,ha,hb,hs,hs',addr,upper⟩ := place_at hf hη hc hk' hL (by positivity : 0 < g/4)
  refine ⟨a,s,ha,hb,hs,hs',?_⟩
  intro v hv
  have h₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ a := by unfold center at hb; linarith
  have hr : a+s ≤ L := by unfold center at ha; linarith
  have low := hgap a s (center n) L w v hl hr ha hb hs hs' hv
  have high := upper v hv.1
  change g/2 ≤ stage S u n v 0 L - stage S u (n+1) v 0 L
  rw [le_sub_iff_add_le]
  apply le_ciInf
  intro t
  have saved := recover hf hc hk hk' (by linarith : η ≤ L) ha hb hs' hv.1 t
  have lower := low t (miss L a s hl hr (hf.pos.trans_le hs) addr t)
  linarith only [saved,high,lower,show k ≤ g/640 from min_le_right _ _]

theorem forces [Nonempty ι] (hinv : ¬ Visible S (u.marks 0 1))
    (hf : Fine S η) (hη : η ≤ 1) :
    ∃ A > (0:ℝ), ∃ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ g > (0:ℝ), Forces S u η A 12 ε δ g := by
  unfold Visible at hinv
  push Not at hinv
  obtain ⟨σ,hσ,fail⟩ := hinv
  apply forces_at hσ _ hf hη
  intro L a s ha hL hp _ t
  exact fail _ _ t (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
    ((one_le_div hp).mpr (by linarith))

variable [Finite ι] [Nonempty ι]

theorem invisible_trials (hinv : ¬ Visible S (u.marks 0 1)) :
    ∃ g > (0:ℝ), ∃ q > (0:ℝ), Trials S u g q := by
  obtain ⟨η,hη,hf⟩ := exists_fine S
  obtain ⟨A,_,ε,he,δ,hd,g,hg,h⟩ := forces hinv hf hη
  exact ⟨g,hg,trials_of_forces hf.pos hη he hd h⟩

variable [Finite κ] {P Q : ℝ → ℝ}

/-- The same constant works before taking the limit. The length
threshold comes from fitting the blocks and is independent of both menus. -/
theorem risk_and_profile_gain (sub : range S ⊆ range T) (h : ¬ Sees S T)
    (hp : Profile S P) (hr : Profile T Q) :
    ∃ k > (0:ℝ), (∀ L ≥ (24:ℝ), risk T (log L) ≤ risk S (log L) - k) ∧
      ∀ x, Q x ≤ P x - k := by
  unfold Sees at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  obtain ⟨g,hg,q,hq,h⟩ := invisible_trials hu
  refine ⟨q*g/24,by positivity,?_,profile_gain sub hp hr hg hq h⟩
  intro L hl
  have hL : 0 < L := by linarith
  have hi := mean_gain sub hg hq h hl
  rw [mean_eq_risk S hL,mean_eq_risk T hL] at hi
  exact le_sub_comm.mp hi

/-- A single failure of visibility strictly improves every phase by
at least the same positive amount. -/
theorem strict_gain (sub : range S ⊆ range T) (h : ¬ Sees S T)
    (hp : Profile S P) (hr : Profile T Q) :
    ∃ k > (0:ℝ), ∀ x, Q x ≤ P x - k := by
  obtain ⟨k,hk,_,hgap⟩ := risk_and_profile_gain sub h hp hr
  exact ⟨k,hk,hgap⟩

variable [Nonempty κ]

/-- Theorem 10 for finite menus. Both profiles exist, and visibility
decides between equality and uniform strict gain. -/
theorem dichotomy (sub : range S ⊆ range T) :
    ∃ P Q, Profile S P ∧ Profile T Q ∧
      (Sees S T ↔ P = Q) ∧
      (¬ Sees S T → ∃ k > (0:ℝ), ∀ x, Q x ≤ P x - k) := by
  obtain ⟨P,hp,_⟩ := exists_profile S
  obtain ⟨Q,hq,_⟩ := exists_profile T
  refine ⟨P,Q,hp,hq,⟨fun h => profile_eq sub h hp hq,?_⟩,fun h => strict_gain sub h hp hq⟩
  intro he
  by_contra h
  obtain ⟨k,hk,hb⟩ := strict_gain sub h hp hq
  subst Q
  linarith [hb 0]

/-- Adding the one-third cut to halving improves every phase. -/
theorem third_gain :
    ∃ P Q, Profile Third.half P ∧ Profile Third.menu Q ∧
      ∃ k > (0:ℝ), ∀ x, Q x ≤ P x - k := by
  have sub : range Third.half ⊆ range Third.menu := by
    rintro _ ⟨⟨⟩,rfl⟩
    exact ⟨false,rfl⟩
  obtain ⟨P,Q,hp,hq,_,gain⟩ := dichotomy sub
  exact ⟨P,Q,hp,hq,gain Third.iterates_fail⟩

#print axioms forces
#print axioms invisible_trials
#print axioms risk_and_profile_gain
#print axioms strict_gain
#print axioms dichotomy
#print axioms third_gain

end OracleCount.Patterns.Window
