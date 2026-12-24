module
public import HaarRisk.BridgeShift
import Mathlib.Tactic

/-! Uniform integrable majorants for adaptive disjoint subfamilies.
The finite pool may contain overlapping bins from many competing trees. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    {s V : ℝ}

def noiseSum (B : ℝ → ℝ) (J : Bins) :=
  ∑ e ∈ J, (B e.2-B e.1)^2/(e.2-e.1)

def Separated (J : Bins) : Prop :=
  ∀ e ∈ J, ∀ f ∈ J, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1

def NoiseBound (μ : Measure Ω) (X : ℝ → Ω → ℝ) (P : Bins) (s b K : ℝ) : Prop :=
  ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧ (∫ ω, Z ω ∂μ) ≤ K ∧
    ∀ ω, ∀ J ⊆ P, Separated J →
      (∀ e ∈ J, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) →
      noiseSum (fun x => X x ω) J ≤ Z ω

theorem NoiseBound.scales (P : Bins) (hV : 0 ≤ V)
    (h : ∀ a : ℝ, 0 < a → NoiseBound μ X P a (2*a) (48/a*V)) (hs : 0 < s) :
    NoiseBound μ X P s 1 (96/s*V) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/s) (by norm_num : (1:ℝ) < 2)
  have htop := (div_lt_iff₀ hs).mp hk
  clear hk
  induction k generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at htop
    refine ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,by simp; positivity,?_⟩
    intro ω J _ _ hw
    have hj : J = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
      htop.not_ge ((hw e he).2.2.1.trans (hw e he).2.2.2)
    simp [noiseSum,hj]
  | succ k ih =>
    obtain ⟨U,hu,hu0,huI,huB⟩ := h s hs
    obtain ⟨W,hw,hw0,hwI,hwB⟩ := ih (s := 2*s) (by positivity)
      (by rw [pow_succ,mul_assoc] at htop; exact htop)
    refine ⟨fun ω => U ω + W ω,hu.add hw,fun ω => add_nonneg (hu0 ω) (hw0 ω),?_,?_⟩
    · rw [integral_add hu hw]
      exact (add_le_add huI hwI).trans_eq (by field_simp; ring)
    intro ω J hj hsep hwidth
    let p := fun e : ℝ × ℝ => e.2-e.1 ≤ 2*s
    have sub (L : Bins) (hl : L ⊆ J) : Separated L :=
      fun e he f hf => hsep e (hl he) f (hl hf)
    unfold noiseSum
    rw [← Finset.sum_filter_add_sum_filter_not J p]
    refine add_le_add (huB ω _ ((Finset.filter_subset p J).trans hj)
      (sub _ (Finset.filter_subset p J)) ?_) (hwB ω _
      ((Finset.filter_subset (fun e => ¬ p e) J).trans hj) (sub _ (Finset.filter_subset _ J)) ?_)
    · intro e he
      obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
      obtain ⟨hl,hr,ha,_⟩ := hwidth e he
      exact ⟨hl,hr,ha,hp⟩
    · intro e he
      obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
      obtain ⟨hl,hr,_,hb⟩ := hwidth e he
      exact ⟨hl,hr,(lt_of_not_ge hp).le,hb⟩

end OracleCount.HaarRisk
