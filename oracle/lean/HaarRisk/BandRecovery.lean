module
public import HaarRisk.GaussianMax
import Mathlib.Tactic

/-! A random charge controls the cost of simultaneously imposing both
width bounds. The recovery tree can depend on the sample. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

structure BandData (D : ℝ → ℝ → Finset ℝ) (η d b : ℝ) : Prop where
  pos : 0 < η
  small : 0 < d
  root : η*d ≤ 1
  order : d ≤ b
  balance : ∀ T : Tree, T.Allowed D 0 1 → T.Valid η 0 1
  split : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ D x y,
      x < t ∧ t < y ∧ η*(y-x) ≤ t-x ∧ η*(y-x) ≤ y-t

variable {D : ℝ → ℝ → Finset ℝ} {η d b : ℝ} {f g : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ}

theorem fraction_band (S : Finset ℝ) (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ d b : ℝ, 0 < d → η*d ≤ 1 → d ≤ b →
      BandData (fractionCuts S) η d b := by
  obtain ⟨η,hη,hv⟩ := fraction_balance S hs
  refine ⟨η,hη,fun d b hd hw hb =>
    ⟨hη,hd,hw,hb,fun T => hv T 0 1 zero_lt_one,?_⟩⟩
  intro x y _ h _
  obtain ⟨p,hp⟩ := hne
  let t := x+p*(y-x)
  have ht : t ∈ fractionCuts S x y := Finset.mem_image_of_mem _ hp
  have h' := hv (.split t .leaf .leaf) x y h ⟨ht,trivial,trivial⟩
  rw [Tree.Valid] at h'
  exact ⟨t,ht,h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1⟩

theorem BandData.pool (h : BandData D η d b) :
    ∃ P : Bins, ∀ T ∈ floorTrees D η (η*d) 0 1, T.bins 0 1 ⊆ P := by
  classical
  have hf := floorTrees_finite D η (mul_pos h.pos h.small) 0 1
  exact ⟨hf.toFinset.biUnion (fun T => T.bins 0 1),fun T ht _ he =>
    Finset.mem_biUnion.mpr ⟨T,hf.mem_toFinset.mpr ht,he⟩⟩

theorem band_recovery (h : BandData D η d b) (hf : SobolevSignal f g) (m : ℝ)
    (hx : WindowControl μ X A) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧
      (∫ ω, Z ω ∂μ) ≤ 96/(η*b)*(A 1-A 0) ∧
      ∀ ω, ∃ T ∈ floorTrees D η (η*d) 0 1, (∀ e ∈ T.bins 0 1, e.2-e.1 ≤ b) ∧
        objective f (fun x => X x ω) m T ≤ oracleValue D f (fun x => X x ω) m +
          (treeEnergy g m d 0 1 + Z ω) := by
  obtain ⟨P,hp⟩ := h.pool
  obtain ⟨Z,hi,hz,he,hbound⟩ := hx.above P (mul_pos h.pos (h.small.trans_le h.order))
  refine ⟨Z,hi,hz,he,?_⟩
  intro ω
  obtain ⟨T,ht,hw,J,hj,hj',hc⟩ := band_competes hf (fun x => X x ω) m
    h.pos h.small h.root h.order h.split
  have hq := ht.1.bins_free
  have hz' := hbound ω J (hj.trans (hp T ht))
    (fun e he i hi => hq.sep e (hj he) i (hj hi)) (by
      intro e he
      obtain ⟨hl,hw,hr⟩ := hq.proper e (hj he)
      exact ⟨hl,hr,(hj' e he).1,by linarith⟩)
  have : Nonempty {T : Tree // T.Valid 0 0 1 ∧ T.Allowed D 0 1} :=
    ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
  refine ⟨T,ht,hw,sub_le_iff_le_add.mp (le_ciInf ?_)⟩
  rintro ⟨V,_,ha⟩
  apply sub_le_iff_le_add.mpr
  rw [← add_assoc]
  exact (hc V (h.balance V ha) ha).trans (add_le_add le_rfl hz')

end OracleCount.HaarRisk
